import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 7674539170375017906196) (lf 57349)) (node (lf 15235063971) (lf 85770363011100) (lf 15235063971) (lf 15235063971)) (node (lf 12953567408) (lf 1080989262411497524) (lf 12953567408) (lf 12953567408)) (node (lf 15369789635) (lf 1103483073842315286) (lf 15369789635) (lf 15369789635))) (node (node (lf 79174032212100) (lf 3539301) (lf 891795194289324054) (lf 79174032212100)) (node (lf 102816082665643) (lf 1080949680932519964) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 1026922976333332538) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906660523) (lf 8190984947447971807240) (lf 15906660523) (lf 15906660523))) (node (node (lf 5436219409) (lf 9329164328) (lf 828752495148040224) (lf 5436219409)) (node (lf 91882494649641645491159056) (lf 112158642372648) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14966972619) (lf 112158642372680) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 7453223270889304653832) (lf 2007219) (lf 2007219))) (node (node (lf 10330573028833030733832) (lf 125353386082376) (lf 7969822193439333613606) (lf 10330573028833030733832)) (node (lf 4362543159) (lf 981879285223211052) (lf 4362543159) (lf 4362543159)) (node (lf 48934106603593) (lf 136347898544212) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597573) (lf 3260743) (lf 6789140490831622602772) (lf 1597573)) (node (lf 125905692565667) (lf 6863008536317934354460) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 864791189650931766) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260036) (lf 1103489671851704356) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 6789149499130388987926) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 5637570600) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120410282221763) (lf 1080966173606936634) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177933) (lf 8191020976244990836744) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161207443) (lf 117653515960331) (lf 1071957873766367264) (lf 14161207443)) (node (lf 3959857203) (lf 119855223881768) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 1117018059967332424) (lf 14027432081) (lf 14027432081)) (node (lf 8523800663) (lf 7231889363602151653384) (lf 8523800663) (lf 8523800663))) (node (node (lf 6862900449933387776138) (lf 1117004865827602443) (lf 855780693203468336) (lf 6862900449933387776138)) (node (lf 12886417590) (lf 1080963973643681844) (lf 12886417590) (lf 12886417590)) (node (lf 1558295504352788506) (lf 1026940570264436826) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 7969669056758351577100) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 792714905257377812) (lf 1409392645)) (node (lf 1035923583015338118) (lf 8412580074508629049372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 8855355989767643299894) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 1103489673596534846) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980775231620) (lf 819740897712504843) (lf 8191210135125922136086) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 1035927976698888232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 963875879145603136) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194343) (lf 8191029983444245594120) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 864793392365174842) (lf 6789167521225479897124) (lf 1237015)) (node (lf 34638441930791) (lf 1080958476085526572) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544182333624451366932) (lf 9150548943038434689100) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905775325369) (lf 8191183105831576469512) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506572181645) (lf 119855223881739) (lf 8191327247407931654200) (lf 121506572181645)) (node (lf 102816283967642) (lf 112155286896692) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810637) (lf 1103458883646619656) (lf 1810637) (lf 1810637)) (node (lf 3260711) (lf 6272631652368769122316) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3473755) (lf 7674755343157132083220) (lf 1105927)) (node (lf 57727649128485) (lf 1080949679992766492) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466157489704943750) (lf 8855464076158700388406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 134704133898320) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433735) (lf 85770362912779) (lf 6125057707475405668378) (lf 1433735)) (node (lf 16040468655) (lf 1116998268757737512) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 981890280339488832) (lf 1695823) (lf 1695823)) (node (lf 132507057660081) (lf 792708304429383688) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825475607) (lf 981890277923356683) (lf 891802893152731172) (lf 3825475607)) (node (lf 100617327796375) (lf 94563637723180) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 1035945568885194836) (lf 119311441649815) (lf 119311441649815)) (node (lf 991297) (lf 7674737322161552801800) (lf 991297) (lf 991297))) (node (node (lf 6375858207) (lf 131949851967499) (lf 909834883848290372) (lf 6375858207)) (node (lf 106115691372703) (lf 125351037141044) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245099727) (lf 1103490769752735756) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211569) (lf 6051207677487115059220) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548869) (lf 3244351) (lf 747678904554356756) (lf 548869)) (node (lf 12013887651) (lf 8412490002516081475612) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1117019159478976564) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 134700241584150) (lf 15504007331) (lf 15504007331))) (node (node (lf 1138699) (lf 3309929) (lf 82470351667222) (lf 1138699)) (node (lf 12550774955) (lf 94562832187432) (lf 12550774955) (lf 12550774955)) (node (lf 57730333745161) (lf 918836587021303866) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040681643) (lf 5682263782215928414216) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456905) (lf 1080958476085461003) (lf 90166933094432) (lf 11879456905)) (node (lf 106114751766673) (lf 126450682986536) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 131948912214088) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 738665112659066888) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 126450682888203) (lf 7969849215037097885734) (lf 85231410240267290920763402)) (node (lf 8120639543) (lf 1026915281496997932) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 981902374967394390) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3457353) (lf 7674584206371291693076) (lf 1597575)) (node (lf 1026915284114751620) (lf 8043600157037493141532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 8855301946572114755638) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008066820014244) (lf 1103503965503078436) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 86321394720901) (lf 3506553) (lf 7969759134248457289750) (lf 86321394720901)) (node (lf 97318390292645) (lf 126450682724392) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 981890277923422272) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 675614713043927048) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 131948911951883) (lf 107759119400992) (lf 1220629)) (node (lf 12550856883) (lf 125352782102568) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 1117024657037197384) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 8191120055436793167880) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539877081226) (lf 136347495596043) (lf 7305766438277950718008) (lf 8043618172539877081226)) (node (lf 1531963) (lf 1080966172666970164) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 1080983765792981082) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 7010456379322219577356) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 7674674278363839266836) (lf 4630814725)) (node (lf 26940786663461) (lf 918820090991411228) (lf 26940786663461) (lf 26940786663461)) (node (lf 56630687899719) (lf 981884780365381686) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 1103490773510832196) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 85770967253020) (lf 7969876227838769135638) (lf 647199)) (node (lf 3288719399) (lf 864793387331960872) (lf 3288719399) (lf 3288719399)) (node (lf 130306155323589) (lf 1080969471202066496) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911055) (lf 6125012661583527231496) (lf 16040911055) (lf 16040911055))) (node (node (lf 118209782145171) (lf 981886982677020730) (lf 6789194542823244169252) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 7896026213243641315372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 8486529206778466173004) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905573990584) (lf 7305766411889671651336) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 990878240020267148) (lf 1117018059967332363) (lf 7674728344649111994430) (lf 990878240020267148)) (node (lf 69823350956091) (lf 126450682888244) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909938767) (lf 1103472077786349576) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457321) (lf 738667311682322444) (lf 3457321) (lf 3457321)))) (node (node (node (lf 581639) (lf 3244383) (lf 8781587009179482718228) (lf 581639)) (node (lf 31339370061833) (lf 8486466129995403804700) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 1035927978309894198) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227497) (lf 134706147213416) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1695919) (lf 100064886702120) (lf 738675008263716890) (lf 1695919)) (node (lf 12819226791) (lf 117653516124200) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 1026926276613275712) (lf 7449747535) (lf 7449747535)) (node (lf 132507124760752) (lf 891787497707929608) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5973155863) (lf 1035933476740448320) (lf 6789167522324991524902) (lf 5973155863)) (node (lf 135801968320663) (lf 8412634126500250615852) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1026940568519524436) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 8191264170624869285896) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 136348771008632) (lf 999906876395864132) (lf 12819095703)) (node (lf 864796144299327662) (lf 8456405044) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14967087313) (lf 1103483073708097556) (lf 14967087313) (lf 14967087313)) (node (lf 3326257) (lf 6789077440436839301140) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 855765297221861396) (lf 548875)) (node (lf 29139809902627) (lf 864776894657495068) (lf 29139809902627) (lf 29139809902627)) (node (lf 13356277955) (lf 136347898544180) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 134702522892320) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 614411) (lf 3309935) (lf 6789140491931134230550) (lf 614411)) (node (lf 6862972516324592599178) (lf 1026915279751708712) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135754527527676485861384) (lf 963872583295090746) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130857723052202) (lf 6493920521460625080328) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1204243) (lf 94567329153068) (lf 882798990016725024) (lf 1204243)) (node (lf 864788446912544912) (lf 981902372551442472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553901283135817486237712) (lf 1035945568885194824) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2040053) (lf 6789149491433807593480) (lf 2040053) (lf 2040053))) (node (node (lf 87421711769747) (lf 136347495497739) (lf 7969885243834116915238) (lf 87421711769747)) (node (lf 3825639465) (lf 1116987274044571692) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 8855473100950141190230) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 8191020978444014092300) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3260747) (lf 8781388850795878055956) (lf 1335443)) (node (lf 56628540153895) (lf 7084387479601361141788) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926090784102505085681668) (lf 963870381587365942) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1103490772168654896) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112710479126669) (lf 3416479) (lf 7231952421693516349462) (lf 112710479126669)) (node (lf 130303739125901) (lf 837769590141796392) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 1116998268757803072) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897071) (lf 6493929528659879837704) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5704687637) (lf 837769595577647158) (lf 6272640672762163413028) (lf 5704687637)) (node (lf 12550824083) (lf 1117024657037197352) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 1035940071327039564) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 7674638242969750470664) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 1026938369496236043) (lf 7674728341350577111096) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 105558753935412) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253867210) (lf 1035953267077333092) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522845) (lf 738667307118886924) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3473749) (lf 7453367392674450538516) (lf 13221568645)) (node (lf 31339370061863) (lf 1035913683047874588) (lf 31339370061863) (lf 31339370061863)) (node (lf 98531217821735768226848774) (lf 8043744286519220420662) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 1103503967650562116) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187975) (lf 85771235786780) (lf 972859989864153110) (lf 1187975)) (node (lf 4228243499) (lf 105557948629032) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 8412679173491640680512) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 7231817306008113594376) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870385950048390) (lf 1116994971498381370) (lf 7969786163542802956324) (lf 963870385950048390)) (node (lf 105015777091751) (lf 819749698637578284) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 8855473095452583051340) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16376496348) (lf 8191210127429340741640) (lf 16376496348) (lf 16376496348))) (node (node (lf 2214846487) (lf 125353654730852) (lf 891817186803892286) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 112155823800372) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357382577569822) (lf 1103490769484300296) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309867) (lf 6789167508031340363788) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3342687) (lf 6051225692985136201750) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 9150566931048665137180) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57730333745223) (lf 864793387868880954) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642313) (lf 630578716770140168) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731789) (lf 125353654517800) (lf 765696606027989018) (lf 2214731789)) (node (lf 35737416622125) (lf 131948912115752) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989319) (lf 1080969472141819968) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 74773770272776) (lf 974899) (lf 974899))) (node (node (lf 3825377289) (lf 112159246352456) (lf 7305703377987562766374) (lf 3825377289)) (node (lf 9076626847213796245654) (lf 963864884029325356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1035953265466703956) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 972852293282758664) (lf 3514795) (lf 3514795))) (node (node (lf 10625612834976808796176) (lf 837755296490520604) (lf 972886378143219782) (lf 10625612834976808796176)) (node (lf 860289795624386718) (lf 1080981565829988404) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14899970256) (lf 1103492969312894996) (lf 14899970256) (lf 14899970256)) (node (lf 3473717) (lf 7969669061156398088212) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 972858889278324756) (lf 1106053)) (node (lf 55528894308389) (lf 1035913683047710748) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 8486340043499488362550) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 16442523680) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1663115) (lf 3391859) (lf 8191093041535610290198) (lf 1663115)) (node (lf 24741897609229) (lf 100059182432296) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500821782538) (lf 1026922978078392378) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1941733) (lf 7305577260705321746440) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 9060286516) (lf 891813885987192864) (lf 12013707411)) (node (lf 1080969475564880016) (lf 117656200593448) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14027448525) (lf 1117012562409111624) (lf 14027448525) (lf 14027448525)) (node (lf 8121147495) (lf 8191102041038283653128) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407060603027) (lf 1026932874287022156) (lf 7969786166841337839658) (lf 120407060603027)) (node (lf 66524816023593) (lf 963870381587218484) (lf 66524816023593) (lf 66524816023593)) (node (lf 1794139) (lf 1080981566769725526) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 6051207673089068548108) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3457357) (lf 7010510426915794632724) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 7527136358968959959068) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125358017388738) (lf 1116992771199664182) (lf 125358017388738) (lf 125358017388738)) (node (lf 131407143526567) (lf 1103489673193881656) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 6346382602072256233604) (lf 774704900767711243) (lf 8191183113528157863958) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 100061195714600) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920104516) (lf 8412634137495366893632) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503521126143398363182) (lf 7305586267904576503816) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10470203538) (lf 963870385144250422) (lf 7969741127546529169444) (lf 10470203538)) (node (lf 11363446580124630417428) (lf 864785690750517292) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 981902380672499858) (lf 8043744298613848326220) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 7231952413996934955016) (lf 2039929) (lf 2039929))) (node (node (lf 1279038238836817932) (lf 1035947767908483083) (lf 891813888269008952) (lf 1279038238836817932)) (node (lf 102816351084699) (lf 1035933474257109044) (lf 102816351084699) (lf 102816351084699)) (node (lf 999919527894007962) (lf 9150666050922397696102) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 882782497342226444) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 57728185999399) (lf 918820094346887196) (lf 57728185999399) (lf 57728185999399)) (node (lf 963883583311200390) (lf 8412697182392592056374) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642343) (lf 1103496271203270726) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1302667) (lf 1035913683047514123) (lf 792718200034033690) (lf 1302667)) (node (lf 7449600047) (lf 981890277923356712) (lf 7449600047) (lf 7449600047)) (node (lf 8707800064226900869260) (lf 8412697187890150195264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 8191047997842755108872) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675913) (lf 105557948629003) (lf 7674728330355460833316) (lf 1543675913)) (node (lf 135802102669479) (lf 8412580083304722071596) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 1080976069211586636) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040505) (lf 7674728314962298044424) (lf 1040505) (lf 1040505))) (node (node (lf 4228112411) (lf 126452293746699) (lf 7674737355146901635140) (lf 4228112411)) (node (lf 106115691405495) (lf 1117004865827602484) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070927) (lf 1103463281961631756) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 792710507210866700) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899282953) (lf 3391845) (lf 747680004065984534) (lf 4899282953)) (node (lf 90067113590792198824411146) (lf 1026906485403975708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 8855301948771138011194) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 7010393326728413020168) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473609) (lf 136347495235595) (lf 882790196339834906) (lf 3288473609)) (node (lf 62126769446957) (lf 963882476215304232) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448519) (lf 1026932871938015304) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 6789140484234552836104) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5973155873) (lf 117653516124167) (lf 7231952430489609371686) (lf 5973155873)) (node (lf 35737953558581) (lf 94566456393772) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 1117019159478976596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 666609712812425228) (lf 3293449) (lf 3293449))) (node (node (lf 2886000675) (lf 963856087935942684) (lf 2886000675) (lf 2886000675)) (node (lf 35737953509409) (lf 1080983764853276724) (lf 35737953509409) (lf 35737953509409)) (node (lf 6913040483) (lf 134700107366420) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 6272586620770541846548) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90117) (lf 3473723) (lf 7969687075554907602964) (lf 90117)) (node (lf 11476983971) (lf 774704901304713244) (lf 11476983971) (lf 11476983971)) (node (lf 106115624272048) (lf 1117018059967332404) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789603) (lf 1103489670912180246) (lf 15369789603) (lf 15369789603))) (node (node (lf 9195012228) (lf 3359079) (lf 936831191234117654) (lf 9195012228)) (node (lf 11745468587) (lf 1116978477951549468) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 1116994970222919738) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906463915) (lf 630578721601978376) (lf 15906463915) (lf 15906463915))) (node (node (lf 9731940489) (lf 918828887084204043) (lf 855774093314916384) (lf 9731940489)) (node (lf 106114751783085) (lf 117653516222504) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 117653516222536) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 7674584199774221926408) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 125351037042699) (lf 8191183122324250886182) (lf 1269787)) (node (lf 66524816023607) (lf 8486529189186280128556) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 8412697199984778100822) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 6789068428839538032652) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138823) (lf 3293511) (lf 7010501419716539875348) (lf 1138823)) (node (lf 125905692565637) (lf 7084369465202851627036) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 1103490771363348516) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 7969741119849947774998) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 117653515960360) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13758980291) (lf 1116994970625966138) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 666607518621007880) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 117657073008692) (lf 104460584468512) (lf 12013756563)) (node (lf 3557187619) (lf 1035953265466703912) (lf 3557187619) (lf 3557187619)) (node (lf 132505178579089) (lf 125352782102600) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800631) (lf 7305676339897124077576) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043492070650799079562) (lf 117657073008724) (lf 891809490222497840) (lf 8043492070650799079562)) (node (lf 136352328261814) (lf 1116992771199516724) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765570287405265141786) (lf 9150621008329054142554) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 6051225687487578062860) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 7010591491709087449108) (lf 2483134469)) (node (lf 1035927981061849222) (lf 8486367050803601473564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125358017388676) (lf 9150503894947532996662) (lf 125358017388676) (lf 125358017388676)) (node (lf 135805189808295) (lf 1103490773108179006) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647185) (lf 819740903416971292) (lf 855766399552307222) (lf 647185)) (node (lf 1062946280693858444) (lf 1080963973643681832) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301387) (lf 981890277923520576) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194319) (lf 675614717875765256) (lf 16175194319) (lf 16175194319))) (node (node (lf 5838725143) (lf 102263910105146) (lf 7010528450110397169700) (lf 5838725143)) (node (lf 31339772698647) (lf 1116987273641361452) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531270608053633044) (lf 963882478899740748) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437720) (lf 828737105206640648) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 86321998758028) (lf 119856096591962) (lf 972878681561825336) (lf 86321998758028)) (node (lf 855786745484361882) (lf 5637734452) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810589) (lf 1103463281693196296) (lf 1810589) (lf 1810589)) (node (lf 3309863) (lf 6493992581253686394892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3490139) (lf 909808495569223700) (lf 73735)) (node (lf 31338833158153) (lf 1116978477548601372) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 9150611981338590085174) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 134704670769240) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695879) (lf 85771236130844) (lf 6272631660065350516762) (lf 1695879)) (node (lf 11745452199) (lf 105561572507688) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 8486529200181396406336) (lf 5436465227) (lf 5436465227)) (node (lf 132507124990160) (lf 828737101985218568) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5972959255) (lf 1026926274868150283) (lf 8191291207615796346916) (lf 5972959255)) (node (lf 105015642742935) (lf 963864884029227052) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 1080981565829988436) (lf 135804250415255) (lf 135804250415255)) (node (lf 925761) (lf 7969885227341442498568) (lf 925761) (lf 925761))) (node (node (lf 10671579287) (lf 131950724497520) (lf 7969930296323065118788) (lf 10671579287)) (node (lf 105015911309487) (lf 126450682986548) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245099679) (lf 134699570495500) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244337) (lf 6124994653782087483412) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548871) (lf 3277119) (lf 765693303332274196) (lf 548871)) (node (lf 15235113123) (lf 8855211860285916020764) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 126452293746740) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 1103472078994309146) (lf 1859779) (lf 1859779))) (node (node (lf 106507) (lf 3162479) (lf 6125057705276382412822) (lf 106507)) (node (lf 11745452195) (lf 94563637493800) (lf 11745452195) (lf 11745452195)) (node (lf 99135754527527676485877828) (lf 963872580610719802) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15235375275) (lf 666607513789169672) (lf 15235375275) (lf 15235375275))) (node (node (lf 14026940553) (lf 1116987273641295883) (lf 792724797103849504) (lf 14026940553)) (node (lf 132504104607917) (lf 131948912214056) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 136347495596104) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 8781388844198808289288) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 131950455947336) (lf 855775195645329446) (lf 85232590831888008332066826)) (node (lf 35737953542185) (lf 9150620983040286703660) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901719) (lf 8486529212276024311894) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3490121) (lf 7969732111551181389844) (lf 1204363)) (node (lf 125355399856260) (lf 8855256896282189807644) (lf 125355399856260) (lf 125355399856260)) (node (lf 55530505183301) (lf 9150449851752004452406) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 134701181108260) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3539321) (lf 7969786155846221561878) (lf 95117487743109)) (node (lf 97318390292621) (lf 131948911951912) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 1026926274868215872) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 6051207670890045292552) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 136347495333899) (lf 936857579513495584) (lf 46732801122323)) (node (lf 12282388643) (lf 1080990361923141672) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 131949851967560) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 6789194527430081380360) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 136348770959444) (lf 7674701319752812838968) (lf 1286173)) (node (lf 34638576050203) (lf 102263037575220) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 1117012562812010586) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 7305604284502109274124) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 7969822183543728963604) (lf 9463472261)) (node (lf 31338833174565) (lf 85767544700956) (lf 31338833174565) (lf 31338833174565)) (node (lf 98530627489893313900199942) (lf 1080963973643927606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108012517094375590) (lf 1103492972534120516) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647215) (lf 918820090991050763) (lf 882787997316579350) (lf 647215)) (node (lf 4228259887) (lf 981886979388424232) (lf 4228259887) (lf 4228259887)) (node (lf 114912724033677) (lf 1116998268757901376) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 6272586614173472079880) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 1026922978950807610) (lf 7010555471708161441828) (lf 118209782210711)) (node (lf 105015777091763) (lf 8043600165833586163756) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 8855464088253328293964) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 7453340364479616499720) (lf 2007277) (lf 2007277))) (node (node (lf 120956816359564) (lf 1117018061242564708) (lf 882809987549134910) (lf 120956816359564)) (node (lf 69823350956087) (lf 131948912115764) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 1103478674856214536) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522857) (lf 6494001588452941152268) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122439) (lf 3277151) (lf 972858890352525332) (lf 1122439)) (node (lf 57728186064937) (lf 8412697168098940895260) (lf 57728186064937) (lf 57728186064937)) (node (lf 48933703852103) (lf 9150666024534118629430) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 5460866824533992112136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600842271574581133446) (lf 102263909990440) (lf 6272640667264605274138) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 119852807815208) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 9150620994035402981440) (lf 5302214727) (lf 5302214727)) (node (lf 132506990543024) (lf 936823494652723208) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 2214764553) (lf 1080969471201902603) (lf 765703203097755686) (lf 2214764553)) (node (lf 7010591510958326464662) (lf 8855355984270085161004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1080983764853276756) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 7969930263337716285448) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 774704900767809564) (lf 7969930297422576746566) (lf 14966579351)) (node (lf 864796144299327646) (lf 981902372551442484) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14967054545) (lf 1103486372243030036) (lf 14967054545) (lf 14967054545)) (node (lf 3375413) (lf 7010438369321756573716) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 882786895388737556) (lf 286739)) (node (lf 29140078370853) (lf 85766739230748) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624713411) (lf 837769591081353270) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 134703328296992) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1155211) (lf 3342703) (lf 7010501420816051503126) (lf 1155211)) (node (lf 1417261) (lf 1080958476085461032) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 129757540335786) (lf 6789068426640514777096) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1812127763) (lf 100064886702132) (lf 96764002959392) (lf 1812127763)) (node (lf 1080969475564880044) (lf 1026938369496236072) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12396716465226540220432) (lf 1080981565829988424) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007269) (lf 7010510420318724866056) (lf 2007269) (lf 2007269))) (node (node (lf 102815008792731) (lf 136348770959432) (lf 7969930279830390702118) (lf 102815008792731)) (node (lf 66524279119913) (lf 864791188308672564) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 9150621006130030886998) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 666609717644263436) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3293515) (lf 6272640663966070390804) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 8855274910680699322396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 1026920777310076982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 1103500667773452336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 3359103) (lf 7305739397988488773654) (lf 112711552868493)) (node (lf 97318390243469) (lf 864791188308672552) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 105561572573248) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574767) (lf 6789077433839769534472) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 100064618414134) (lf 6494001601647080685604) (lf 46732801187861)) (node (lf 837769598262853778) (lf 131949851967528) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430134467) (lf 1080976068271833164) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 7969786148149640167432) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 1035945568885194763) (lf 882806689014251576) (lf 18143888187405)) (node (lf 105015911276715) (lf 963875879145439284) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867162) (lf 9150666049822886068324) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178785) (lf 747674506507845644) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 3490133) (lf 7674728321559367811092) (lf 10000375941)) (node (lf 26940786663433) (lf 1116978477548503068) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821735768159698950) (lf 8486466144289054965814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 134703328591940) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 963856087935844363) (lf 738675003700281370) (lf 1302673)) (node (lf 7449468971) (lf 918839882200645672) (lf 7449468971) (lf 7449468971)) (node (lf 130305886822541) (lf 8855401031261475225664) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 7305604282303086018568) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 963870386419851398) (lf 102263037575179) (lf 792723701350400036) (lf 963870386419851398)) (node (lf 105015777091735) (lf 837764097147093036) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110882003) (lf 9150621000632472748108) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523604031) (lf 855758702970912776) (lf 8523604031) (lf 8523604031))) (node (node (lf 4228128799) (lf 1080990361923141643) (lf 936853183077679166) (lf 4228128799)) (node (lf 96114251527134608856891438) (lf 981896874993221684) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 12913288357382309134366) (lf 1103496267042521096) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3375405) (lf 7969759128750899150860) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3514795) (lf 7010456384819777716246) (lf 1122313)) (node (lf 89464347826474012186542088) (lf 981870489130188828) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 48933166964745) (lf 864793388674187322) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642281) (lf 6124949611188743929864) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 126453166161960) (lf 7305766421785276301338) (lf 3288473613)) (node (lf 62126769446959) (lf 136347495497768) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 1116998269160849472) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 6125057697579801018376) (lf 811091) (lf 811091))) (node (node (lf 5972860937) (lf 112159514787912) (lf 7969786164642314584102) (lf 5972860937)) (node (lf 9076653869361651826838) (lf 1026915279752036396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1080989262411497556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 999873891047030792) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 864776894657396764) (lf 999907975907491910) (lf 1335331)) (node (lf 1581121) (lf 117656200593460) (lf 1581121) (lf 1581121)) (node (lf 14899937488) (lf 1103496267847827476) (lf 14899937488) (lf 14899937488)) (node (lf 3506485) (lf 675621314945531924) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 81370840039444) (lf 1138821)) (node (lf 55528894341157) (lf 1080949679992504348) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 8855274924974350483510) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727093284) (lf 1103475378200330276) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1155085) (lf 3424627) (lf 738672809240461334) (lf 1155085)) (node (lf 26941055082509) (lf 105557411659816) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 9150620990736868098106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941709) (lf 7453151213295266594824) (lf 1941709) (lf 1941709))) (node (node (lf 14161191059) (lf 9060384820) (lf 936849882931986464) (lf 14161191059)) (node (lf 1080969475564863632) (lf 1026940568519524392) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178595533) (lf 119855223881800) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147479) (lf 747672311913824264) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073885339) (lf 1026932871938015243) (lf 7969822198936891752496) (lf 120409073885339)) (node (lf 8120705081) (lf 981884780365135924) (lf 8120705081) (lf 8120705081)) (node (lf 52232909840411) (lf 1117010363788755030) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 6124994649384040972300) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3490125) (lf 7674593213570546450452) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 864776895999770652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112163408068740) (lf 100064014434358) (lf 112163408068740) (lf 112163408068740)) (node (lf 127008828350631) (lf 1103490772705525816) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7526974222789667537028) (lf 85770967089180) (lf 828744801788035094) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 963870381587218472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495239061920104460) (lf 8855355995265201438784) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503584177088541343790) (lf 7453160220494521352200) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10000416900) (lf 981884783653765174) (lf 8191102056431446442020) (lf 10000416900)) (node (lf 1387137825643986964) (lf 94563637559340) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972254741) (lf 8412679180088710447180) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147481) (lf 7305739390291907379208) (lf 8121147481) (lf 8121147481))) (node (node (lf 1279039888305586188) (lf 1117012562409111563) (lf 8781541992974418231352) (lf 1279039888305586188)) (node (lf 104466155454634) (lf 1080969471201902644) (lf 104466155454634) (lf 104466155454634)) (node (lf 1810651) (lf 1080990362862747750) (lf 1810651) (lf 1810651)) (node (lf 3162407) (lf 891789696731185164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 7969885233938512265236) (lf 13221666949)) (node (lf 57727112241161) (lf 981870486714220572) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035941177349128326) (lf 8855419040162426601526) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243913) (lf 1103500669249847366) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1433739) (lf 1080949681804935196) (lf 855768595756744730) (lf 1433739)) (node (lf 11879702699) (lf 1026926274868150312) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132620) (lf 8486484164185122619456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107217) (lf 738665108095631368) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825393685) (lf 918839882200645643) (lf 882795693897973796) (lf 3825393685)) (node (lf 135802102669463) (lf 8855301941074556616748) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653084887) (lf 1117004866230616140) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040497) (lf 7969876220142187741192) (lf 1040497) (lf 1040497))) (node (node (lf 6375596059) (lf 126453166358630) (lf 7969885260326791331908) (lf 6375596059)) (node (lf 106115691405487) (lf 112158642372660) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967070879) (lf 1103475376589717516) (lf 14967070879) (lf 14967070879)) (node (lf 3506477) (lf 855760901994168332) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79791760605864921497911300) (lf 3424613) (lf 828744798566613014) (lf 79791760605864921497911300)) (node (lf 10994466657705893576714) (lf 8855473069064303984668) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120437257) (lf 9150449853951027707962) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487591464) (lf 7305541231908302716936) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5435957257) (lf 136348770959400) (lf 747687700647411744) (lf 5435957257)) (node (lf 62126769446953) (lf 981896874993221672) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966989007) (lf 1035940071326974024) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 7010501413119470108680) (lf 2023669) (lf 2023669))) (node (node (lf 5973155849) (lf 117656804573256) (lf 7305739406784581795878) (lf 5973155849)) (node (lf 31339772813353) (lf 8043744281021662281772) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 126452293746772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 6051198665889813790732) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 981870486713860124) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 1117012562409111604) (lf 106115691389105) (lf 106115691389105)) (node (lf 13060754226330580041762) (lf 1103512760522489876) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3424567) (lf 7010456383720266088468) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 693635713455046676) (lf 155653)) (node (lf 12013854883) (lf 6715389547731715719196) (lf 12013854883) (lf 12013854883)) (node (lf 12953518256) (lf 125352782102580) (lf 12953518256) (lf 12953518256)) (node (lf 1892579) (lf 1103496267982045206) (lf 1892579) (lf 1892579))) (node (node (lf 9664798854) (lf 3457383) (lf 972859988789952534) (lf 9664798854)) (node (lf 102815948431523) (lf 819749693805658152) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852041) (lf 102263037689914) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040878283) (lf 8781280757807751200776) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456909) (lf 963864884028997643) (lf 882795691481792544) (lf 11879456909)) (node (lf 132503030849709) (lf 119852807913512) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972615) (lf 125351037141064) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 7969732104954111623176) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 125353654517832) (lf 828753597881057318) (lf 50031738724379)) (node (lf 3825655849) (lf 8855464070661142249516) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 8486484176279750525014) (lf 5973401685) (lf 5973401685)) (node (lf 3293453) (lf 7010429357724455305228) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3342663) (lf 7231862348601457147924) (lf 1204359)) (node (lf 94569074278532) (lf 819740899725983772) (lf 94569074278532) (lf 94569074278532)) (node (lf 46734143692867) (lf 8412580088802280210486) (lf 46734143692867) (lf 46734143692867)) (node (lf 1099004218327990436) (lf 1103496268921569316) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 747680008495218710) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 119852807651368) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698520779) (lf 105558754000960) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 8781316786604770230280) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 119852807651339) (lf 891820483057057824) (lf 14161240211)) (node (lf 3557187603) (lf 1080989262411497512) (lf 3557187603) (lf 3557187603)) (node (lf 16174948497) (lf 1117019159478976584) (lf 16174948497) (lf 16174948497)) (node (lf 7986798679) (lf 7453250292487068925960) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539944263818) (lf 126452897726548) (lf 936845486496284720) (lf 8043618172539944263818)) (node (lf 16644513974) (lf 100064014286900) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 1035947769519194202) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244315) (lf 6125012663782550487052) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3260753) (lf 7231952420594004721684) (lf 4630618117)) (node (lf 1035927981531652230) (lf 9150449837458353291292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 918834387998048310) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 1103500668712976446) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385035) (lf 837755301926486044) (lf 7305793441184017317910) (lf 385035)) (node (lf 1433647) (lf 1116992771199516712) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1026926274868314176) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194287) (lf 693629111553441800) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838921751) (lf 102263910203450) (lf 7969759141945038684196) (lf 5838921751)) (node (lf 34638307581975) (lf 94566456131628) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522401300) (lf 9150566957436944203852) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708437688) (lf 8781478916191355863048) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120956816408724) (lf 1035953267949748324) (lf 1071957873766760504) (lf 120956816408724)) (node (lf 1564735) (lf 117653516124212) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1103464381204840456) (lf 14832738461) (lf 14832738461)) (node (lf 3326247) (lf 6789140486433576091660) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3539291) (lf 7969930269934786052116) (lf 188423)) (node (lf 57728185999397) (lf 85770363371548) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 1026920779055136822) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642341) (lf 1103512765085892696) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433759) (lf 94567328481320) (lf 6493992588950267789338) (lf 1433759)) (node (lf 12819226795) (lf 112155286896680) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 8855464081656258527296) (lf 5436465223) (lf 5436465223)) (node (lf 132507124990128) (lf 855758700152094728) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3825393673) (lf 1026926277485690944) (lf 936838889426518052) (lf 3825393673)) (node (lf 135802505322663) (lf 1026915279751938092) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 1117010363385823316) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 8191246156226359771144) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 136348502573176) (lf 936856481612562500) (lf 12819095707)) (node (lf 105015911309471) (lf 131948912214068) (lf 105015911309471) (lf 105015911309471)) (node (lf 1004422578034032798) (lf 1103472078591655956) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260721) (lf 6272568606372032331796) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155659) (lf 3309887) (lf 792714901499150356) (lf 155659)) (node (lf 8338730055520019054755) (lf 774704906270769180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 1117024657037197364) (lf 5033746499) (lf 5033746499)) (node (lf 1859747) (lf 134700510019610) (lf 1859747) (lf 1859747))) (node (node (lf 221195) (lf 3260783) (lf 6272631657866327261206) (lf 221195)) (node (lf 12550791339) (lf 963864884028997672) (lf 12550791339) (lf 12550791339)) (node (lf 99135754527523827993837576) (lf 1080966172667183162) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 130857723248842) (lf 6051198663690790535176) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 828753594659684384) (lf 14027202705)) (node (lf 132503030833297) (lf 136347495596072) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418185) (lf 8456405064) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 6272640657369000624136) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 131948912115723) (lf 7969876236634862157862) (lf 85232590957989897477251082)) (node (lf 4362543157) (lf 9150666019036560490540) (lf 4362543157) (lf 4362543157)) (node (lf 66526426865737) (lf 8855464093750886432854) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 7674512144379207122956) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3162443) (lf 8191093040436098662420) (lf 1335435)) (node (lf 125355869642884) (lf 9150404801462079504412) (lf 125355869642884) (lf 125355869642884)) (node (lf 55531042054213) (lf 864791192469504054) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 1103483074916057126) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112709673787525) (lf 3187075) (lf 792716004769005590) (lf 112709673787525)) (node (lf 130304007577771) (lf 136347495333928) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043708269824413548682) (lf 1035933474257174592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574823) (lf 6124994647185017716744) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3557007381) (lf 8456142859) (lf 108858631045152) (lf 3557007381)) (node (lf 12282388627) (lf 1117019159478976552) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 136347898544200) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 7010555456314998652936) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 8456405003) (lf 855785091249979448) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 105557948629044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 8855473108646722584676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 7453178237092054122508) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 828743702276407316) (lf 10000343173)) (node (lf 22542605918217) (lf 963856087936204828) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 1116992771199762486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 1103496271069052996) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81605370723245044590002182) (lf 85770967351324) (lf 891795196571336726) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1026922976333217832) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301325) (lf 105561572671552) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080995317645164718) (lf 6493947543058389352456) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 819742003734659206) (lf 1035930178205564986) (lf 7305703376888051138596) (lf 819742003734659206)) (node (lf 101717107957927) (lf 8412535047308448284716) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 9150611993433217990732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007261) (lf 7674701293364533772296) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 125352782102535) (lf 7674737351848366751806) (lf 1302559)) (node (lf 69823350956063) (lf 136347495497780) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418639) (lf 1103483072902791176) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162411) (lf 6789149493632830849036) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3293535) (lf 999880488116797460) (lf 1237127)) (node (lf 57727649128457) (lf 8486484144393913319452) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 1080963974583681078) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738601) (lf 5534653800828964536328) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187857) (lf 105562444922920) (lf 6789149501329412243482) (lf 1187857)) (node (lf 16040583343) (lf 125351037042728) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 1035933475868033088) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 972852292208558088) (lf 974947) (lf 974947))) (node (node (lf 3825475605) (lf 1116998268757737483) (lf 6789194543922755797030) (lf 3825475605)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1117012562409111636) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326211) (lf 8191291192222633558024) (lf 3326211) (lf 3326211))) (node (node (lf 14966841503) (lf 85765396955164) (lf 8191291226307494019142) (lf 14966841503)) (node (lf 864796144299262110) (lf 1026938369496236084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832836817) (lf 1103489670777962516) (lf 14832836817) (lf 14832836817)) (node (lf 3391797) (lf 7231799298206673846292) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3359043) (lf 891794094777696276) (lf 548899)) (node (lf 55528357437477) (lf 981870486713958428) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 837769591886659638) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 134703462531104) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1269899) (lf 3482023) (lf 7231862349700968775702) (lf 1269899)) (node (lf 26941055131685) (lf 1116987273641295912) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 981886981804605498) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857051963562) (lf 7010429355525432049672) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10134659219) (lf 102263909990452) (lf 855785088431357984) (lf 10134659219)) (node (lf 1080961229026328720) (lf 1035945568885194792) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12396716465226540187664) (lf 1117010363385823304) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023543) (lf 7305658325498614562824) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 9060728904) (lf 972868785957175334) (lf 120407194837147)) (node (lf 8120639541) (lf 100060390408244) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 1035945570495938646) (lf 16711885015) (lf 16711885015)) (node (lf 3227927) (lf 8781316788803793485836) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3342667) (lf 6494001592850987663380) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 837755301054070812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 1035927976699035702) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 134701986414640) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552835717) (lf 3383707) (lf 7674674279463350894614) (lf 112711552835717)) (node (lf 130304007577765) (lf 100060390408232) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 918839882737614912) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 7010438362724686807048) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 85771907383428) (lf 100061195714571) (lf 6789149506826970382372) (lf 85771907383428)) (node (lf 1387139475112869924) (lf 136347898544168) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 1117004865827668044) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 792708308187611144) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279039888305635348) (lf 1117010364661170262) (lf 7674737348549831868472) (lf 1279039888305635348)) (node (lf 105015911276699) (lf 981890277923356724) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253801626) (lf 1080989263351119972) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277089) (lf 765688905285763084) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 7969876226739257507860) (lf 11074117765)) (node (lf 57727649128487) (lf 85770363273244) (lf 57727649128487) (lf 57727649128487)) (node (lf 127007486173379) (lf 8855401025763917086774) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498697) (lf 1103512763743715396) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433745) (lf 981870486713761803) (lf 747682203089240090) (lf 1433745)) (node (lf 4228243495) (lf 105558753935400) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132676) (lf 9150548936441364922432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 7453178234893030866952) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026205551422750854) (lf 102263910547514) (lf 828752498369429540) (lf 7896026205551422750854)) (node (lf 135802505339063) (lf 864785692092792876) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748167) (lf 1035940072937799756) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826438225983) (lf 7305793433487435923464) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375612447) (lf 1117019159478976523) (lf 8191327250706466537534) (lf 6375612447)) (node (lf 96114251527134608588390430) (lf 1026932871938015284) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658223678075989245982) (lf 1103500665089097736) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391789) (lf 6789194529629104635916) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4899020805) (lf 3342691) (lf 8191048005539336503318) (lf 4899020805)) (node (lf 89464347826477860678565896) (lf 8855464061865049227292) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729259986953) (lf 7896071256936496496698) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 6272523563778688778248) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5435957261) (lf 131948911853575) (lf 8191210137324945391642) (lf 5435957261)) (node (lf 35737416605737) (lf 8456306728) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449862223) (lf 112155823800392) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 6272631650169745866760) (lf 811059) (lf 811059))) (node (node (lf 3825475593) (lf 9060384840) (lf 792724800862027814) (lf 3825475593)) (node (lf 9076653868811560468630) (lf 1080958476085788716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 1117018059967332436) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 85766739132444) (lf 972891875701358672) (lf 2617548835)) (node (lf 35738356228145) (lf 1026940568519524404) (lf 35738356228145) (lf 35738356228145)) (node (lf 14765719760) (lf 1103500665894404116) (lf 14765719760) (lf 14765719760)) (node (lf 3522869) (lf 6051225691885624573972) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 6125057704176870785044) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1116978477548339228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235342531) (lf 9150422830154240180278) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681061) (lf 1103483074781839396) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 24740957921293) (lf 3506547) (lf 6272640665065582018582) (lf 24740957921293)) (node (lf 11068262641749675245580) (lf 4832264232) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120410416455883) (lf 1035930177333149754) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941677) (lf 7674512142180183867400) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 5637570571) (lf 972878680487821344) (lf 10403111059)) (node (lf 1466419) (lf 1035947767908483112) (lf 1466419) (lf 1466419)) (node (lf 16174948559) (lf 1035953265466703944) (lf 16174948559) (lf 16174948559)) (node (lf 8121147447) (lf 6494019600652427411464) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073901723) (lf 1035940071326973963) (lf 828759095439196208) (lf 120409073901723)) (node (lf 8120639529) (lf 1026920777309929524) (lf 8120639529) (lf 8120639529)) (node (lf 1558297154224275482) (lf 8855464095949909688410) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490073) (lf 6272568601973985820684) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 747678908983590932) (lf 2483101701)) (node (lf 127005875298467) (lf 7896071240443822080028) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026932878448541828) (lf 8043699250522946633782) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941383) (lf 1103500668310323256) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046280383705464964) (lf 85765396856843) (lf 8781478923887937257494) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 981884780365135912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1495237412451287052) (lf 9150503900445091135552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 7674521149379438624776) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85771907383428) (lf 1026920779927552054) (lf 747687705076613156) (lf 85771907383428)) (node (lf 1387139475112755220) (lf 963864884029063212) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522516036) (lf 8486466156383682871372) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121032761) (lf 7674674271766769500168) (lf 8121032761) (lf 8121032761))) (node (node (lf 86322065875085) (lf 1117012563684425818) (lf 7969930289725995352120) (lf 86322065875085)) (node (lf 104466155454618) (lf 1116998268757737524) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832853197) (lf 1117019159881777254) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 972854491231813644) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 8191246162823429537812) (lf 13221798021)) (node (lf 31339370061861) (lf 1026906483659014172) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575395639430) (lf 9150566945342316298294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243881) (lf 134703462809670) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1695883) (lf 1116978477548142603) (lf 891797393312579610) (lf 1695883)) (node (lf 11879702695) (lf 1035933474257109032) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 8855419045659984740416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107185) (lf 747672307484590088) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5972877333) (lf 105558753935371) (lf 7969885242734605287460) (lf 5972877333)) (node (lf 105015642841255) (lf 9150449846254446313516) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881943) (lf 981902372551442516) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040449) (lf 8191237149027105013768) (lf 1040449) (lf 1040449))) (node (node (lf 4228112407) (lf 1117024657037197323) (lf 8191246189211708604484) (lf 4228112407)) (node (lf 106115691405471) (lf 117653516222516) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967038159) (lf 1103483073171226636) (lf 14967038159) (lf 14967038159)) (node (lf 3522861) (lf 5682272796012252938260) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79174032212100) (lf 3457381) (lf 855766396733489174) (lf 79174032212100)) (node (lf 10994520700901422022666) (lf 9150620974244193681436) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57730333745221) (lf 102260219117626) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960203) (lf 7453115184498247565320) (lf 16040960203) (lf 16040960203))) (node (node (lf 3288604689) (lf 9060728872) (lf 765702099425329184) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 1026932871938015272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040730831) (lf 1080976068271767624) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 7231862342004387381256) (lf 2007267) (lf 2007267))) (node (node (lf 10330573028833030750228) (lf 117657073008712) (lf 7453313359374526644262) (lf 10330573028833030750228)) (node (lf 3825655861) (lf 8412679162496524402732) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 1117024657037197396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 1026906483658653724) (lf 11476967587) (lf 11476967587)) (node (lf 106115624272048) (lf 119855223881780) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504023779) (lf 134700240994326) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 7305604288900155785236) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3211583) (lf 738671705165398036) (lf 286725)) (node (lf 15235080355) (lf 774704903452196892) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 1080990361923141684) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1103500666028621846) (lf 15504007363) (lf 15504007363))) (node (node (lf 9664798852) (lf 3228009) (lf 999881586956828694) (lf 9664798852)) (node (lf 11611234467) (lf 864785690750451752) (lf 11611234467) (lf 11611234467)) (node (lf 57729796874249) (lf 8486421110491804434490) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040878251) (lf 5534689829625983565832) (lf 16040878251) (lf 16040878251))) (node (node (lf 14026940557) (lf 1035922479140667403) (lf 972867685371379744) (lf 14026940557)) (node (lf 132504104607919) (lf 125351037141032) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714439) (lf 126450682986568) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 8191093033839028895752) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 126452897726536) (lf 8781478932684030279718) (lf 50031738740763)) (node (lf 66524279136297) (lf 9150611975841031946284) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882121) (lf 8855419057754612645974) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 7231790286609372577804) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3408201) (lf 7305649324896429572116) (lf 1335431)) (node (lf 125355869642914) (lf 7896026204447548293148) (lf 125355869642914) (lf 125355869642914)) (node (lf 46734412128323) (lf 8486367065097252634678) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074083391570215076) (lf 1103500666968145956) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 3449251) (lf 6494019608349008805910) (lf 81000834017453136398098442)) (node (lf 1351106279510409228) (lf 125351036878888) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416439491) (lf 963875879145504832) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676909) (lf 5682272789415183171592) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 119856096297012) (lf 936856480001851424) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1117018059967332392) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823360118928) (lf 126452293746760) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986798647) (lf 7969759126551875895304) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618171440365453450) (lf 126450682986507) (lf 7231979461982978293816) (lf 8043618171440365453450)) (node (lf 16644571321) (lf 963872580610506804) (lf 16644571321) (lf 16644571321)) (node (lf 121510733373595) (lf 9150666044325327929434) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 6272586616372495335436) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 7305739396888977145876) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 864776898818342940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47833655337027) (lf 963870381587464246) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108016365720846502) (lf 134702925938750) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385055) (lf 864776894657298443) (lf 7674728322658879438870) (lf 385055)) (node (lf 3288719403) (lf 100064014286888) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 1035933474257272896) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058063) (lf 6051225685288554807304) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517546408279781031942) (lf 963872584167505978) (lf 765702103586127908) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855654) (lf 819749695819005996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 981896877409255500) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 7231979435594699227144) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120956816408716) (lf 1080989262411497483) (lf 7305793463174249873470) (lf 120956816408716)) (node (lf 35738356244535) (lf 125351037042740) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 134699301470216) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7969732107153134878732) (lf 3408169) (lf 3408169)))) (node (node (node (lf 319495) (lf 3162463) (lf 936830093333495828) (lf 319495)) (node (lf 57727112224777) (lf 8043744272225569259548) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 9150620988537844842550) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 134705073422430) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695903) (lf 100059182333963) (lf 7010501423015074758682) (lf 1695903)) (node (lf 16040452267) (lf 5637734440) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 9150611986836148224064) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919390896) (lf 882780298318970888) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972877321) (lf 1035933474257109003) (lf 1071946878650482724) (lf 5972877321)) (node (lf 135802505322647) (lf 1116987273641525292) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 117656200593492) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 891787499989942280) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 136347898544139) (lf 972885278631592004) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 136347495596084) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967087321) (lf 1103475377126588436) (lf 14967087321) (lf 14967087321)) (node (lf 3309873) (lf 6493929535256949604372) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3326271) (lf 828743699054985236) (lf 286731)) (node (lf 1351717) (lf 819740897712701468) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 131949851967540) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 134701180551200) (lf 1876069) (lf 1876069))) (node (node (lf 352267) (lf 3285391) (lf 6493992586751244533782) (lf 352267)) (node (lf 12550758563) (lf 981879282806915112) (lf 12550758563) (lf 12550758563)) (node (lf 99135754527527676485877768) (lf 102263037788218) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 130857723248810) (lf 6124985639985762959368) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 936845489248239752) (lf 94566456066059) (lf 91266444738592) (lf 936845489248239752)) (node (lf 132504104607889) (lf 8456405032) (lf 132504104607889) (lf 132504104607889)) (node (lf 12396576851988690042896) (lf 1026938369496236104) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1108019663920054450) (lf 6494001586253917896712) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957989897410068490) (lf 136348502523976) (lf 8191237165519779430438) (lf 85232590957989897410068490)) (node (lf 66524816023605) (lf 1080958477025542188) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973385289) (lf 1026938371241181270) (lf 5973385289) (lf 5973385289)) (node (lf 3260687) (lf 7969660049559096819724) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3195211) (lf 738671709728833556) (lf 1597579)) (node (lf 1368103) (lf 819740902544556060) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 100061195862070) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 134701315325990) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293082253) (lf 3219847) (lf 7010591492808599076886) (lf 95118293082253)) (node (lf 95119232770189) (lf 8456142888) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1080969471201968192) (lf 1679437) (lf 1679437)) (node (lf 62129856897103) (lf 6272568599774962565128) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5704491029) (lf 9329164340) (lf 114356189265952) (lf 5704491029)) (node (lf 12550824099) (lf 126452293746728) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 981896874993287244) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 7305703361494888349704) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 981902375839809622) (lf 7305793459875714990136) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 918839882200645684) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410684874907) (lf 9150621013826612281444) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 7969687071156861091852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 7305793440084505690132) (lf 11074084997)) (node (lf 57727112241189) (lf 1026906483658915868) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 100064014532662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1103500669115629636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 85767544340491) (lf 936831192845123606) (lf 1187979)) (node (lf 3154468903) (lf 102263037575208) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323533) (lf 8043744292016778559552) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 7010456377123196321800) (lf 1974385) (lf 1974385))) (node (node (lf 963857191810515078) (lf 1116994970222805003) (lf 7453277329477995986980) (lf 963857191810515078)) (node (lf 101717107957911) (lf 8855256905078282829868) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1026932873683042380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1941725) (lf 7969849198544423469064) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 125352782102539) (lf 7969885257028256448574) (lf 2214846491)) (node (lf 69823216705591) (lf 8456306740) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913148743045081579550) (lf 1103489669972656136) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195179) (lf 747674510937079820) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 3318163) (lf 1071938082557460500) (lf 1368199)) (node (lf 57728185999369) (lf 8855419025868775440412) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 1116992771602710582) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139051561) (lf 5682227753418909384712) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1140957193) (lf 9328721960) (lf 7010510430214329516058) (lf 1140957193)) (node (lf 1450033) (lf 126450682888232) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 9150666030031676768320) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 999873890375434248) (lf 974931) (lf 974931))) (node (node (lf 5972959253) (lf 105561572507659) (lf 7010555472807673069606) (lf 5972959253)) (node (lf 9076653869361651925142) (lf 918828890439909420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 119855223881812) (lf 135804653068439) (lf 135804653068439)) (node (lf 3350935) (lf 936823496263729160) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 819740897712603164) (lf 936857581124190278) (lf 4362346525)) (node (lf 864796144030826654) (lf 1035945568885194804) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14899970264) (lf 1103490770289606676) (lf 14899970264) (lf 14899970264)) (node (lf 3424565) (lf 7674521155976508391444) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 936830091722489876) (lf 77978150488493595035746308)) (node (lf 29139809902597) (lf 1026906483658752028) (lf 29139809902597) (lf 29139809902597)) (node (lf 15235326147) (lf 7896044233139708969014) (lf 15235326147) (lf 15235326147)) (node (lf 13134550210374361710628) (lf 134704133701664) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1400971) (lf 3359091) (lf 7969732112650693017622) (lf 1400971)) (node (lf 26941055131661) (lf 94566456066088) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 9150611983537613340730) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1974509) (lf 7231790284410349322248) (lf 1974509) (lf 1974509))) (node (node (lf 10403094675) (lf 105562444922932) (lf 882806686598234144) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 1080981565829988392) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396716465226405969936) (lf 117656200593480) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523817079) (lf 7969741112153366380552) (lf 8523817079) (lf 8523817079))) (node (node (lf 102814874558611) (lf 963882476215304203) (lf 6789194546121779052586) (lf 102814874558611)) (node (lf 4362543145) (lf 100061195714612) (lf 4362543145) (lf 4362543145)) (node (lf 16644776150) (lf 9150666042126304673878) (lf 16644776150) (lf 16644776150)) (node (lf 3277079) (lf 5682272791614206427148) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 6789149498030877360148) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 864776895194464284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311429) (lf 1080963973643829302) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 1103486374658949176) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 85771235426332) (lf 7969822184643240591382) (lf 112711552966797)) (node (lf 130304007577741) (lf 918834384642424872) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 8043699256020504772672) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291503) (lf 7231799291609604079624) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85771907383428) (lf 100064886947894) (lf 7305658340891777351716) (lf 85771907383428)) (node (lf 1387139475112869908) (lf 819749693805723692) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569875) (lf 112158642438220) (lf 14698569875) (lf 14698569875)) (node (lf 1117028512710705334) (lf 7010591485112017682440) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1279039888305635340) (lf 117657073336406) (lf 7969885253729721565240) (lf 1279039888305635340)) (node (lf 105015911211163) (lf 1026926274868150324) (lf 105015911211163) (lf 105015911211163)) (node (lf 990912328639266970) (lf 1117018060370149476) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326241) (lf 855760899175350284) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 882786897804951572) (lf 13221601413)) (node (lf 31338833174537) (lf 918820091528314908) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023044291) (lf 963870384271835190) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 1103492972668338246) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695889) (lf 1035913685262712860) (lf 765696601867157530) (lf 1695889)) (node (lf 7449468967) (lf 963875879145439272) (lf 7449468967) (lf 7449468967)) (node (lf 8117504253868195217548) (lf 963875881829974080) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161873) (lf 7674539163777948139528) (lf 7584161873) (lf 7584161873))) (node (node (lf 2214780949) (lf 105562176553024) (lf 855774096133701668) (lf 2214780949)) (node (lf 101717107859607) (lf 8043645201829859950636) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 9150666036628746534988) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884494345342271550) (lf 7453367386077380771848) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2080595991) (lf 1117019160754192486) (lf 972881980096708670) (lf 2080595991)) (node (lf 96114251522628260181950494) (lf 1035940071326974004) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14967070935) (lf 134699302060040) (lf 14967070935) (lf 14967070935)) (node (lf 3440941) (lf 7969786150348663422988) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2751602697) (lf 3375461) (lf 738672804677025814) (lf 2751602697)) (node (lf 1400875) (lf 9150611967044938924060) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 8486367067296275890234) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500509225) (lf 6493884492663606050824) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2214731785) (lf 131948911853579) (lf 855768598575562778) (lf 2214731785)) (node (lf 62125695672361) (lf 112155823800360) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448523) (lf 963882476215304264) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 6493992579054663139336) (lf 679987) (lf 679987))) (node (node (lf 5972959241) (lf 5637734411) (lf 7010591501604692099110) (lf 5972959241)) (node (lf 1515577) (lf 1116987273641623596) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 125352782102612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 5682263784414951669772) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 85767544438812) (lf 999913473465630800) (lf 2885984291)) (node (lf 35738356162593) (lf 1035947767908483124) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1103503964429336596) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 6125012668180596998164) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 6493992585651732906004) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 85770363109404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 864791188845625398) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 1103486373316771876) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42334217805837) (lf 3539315) (lf 6494001593950499291158) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 112155286732840) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893214411) (lf 9150666026733141884986) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 7969660047360073564168) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 9328820276) (lf 999900278654697504) (lf 12013723795)) (node (lf 3691421747) (lf 1117012562409111592) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 1080989262411497544) (lf 16174948557) (lf 16174948557)) (node (lf 8523800679) (lf 7010528434717234380808) (lf 8523800679) (lf 8523800679))) (node (node (lf 120409073868947) (lf 1080976068271767563) (lf 7969849220534656024624) (lf 120409073868947)) (node (lf 136902151184567) (lf 1035927976698888244) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224209946) (lf 9150612001129799385178) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522841) (lf 6493929530858903093260) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 7674638249566820237332) (lf 4630585349)) (node (lf 819750800901554310) (lf 8043645193033766928412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125357547602052) (lf 8412634131997808754742) (lf 125357547602052) (lf 125357547602052)) (node (lf 135805726941351) (lf 134702523285560) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980976582794) (lf 85771235524636) (lf 7969849206241004863510) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 1026920777309929512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1495239061920055308) (lf 918839885556187200) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13503584176538181550126) (lf 7969669054559328321544) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10470203524) (lf 1116992772475125814) (lf 6494019616045590200356) (lf 10470203524)) (node (lf 1499191) (lf 981879282806980652) (lf 1499191) (lf 1499191)) (node (lf 1531272257522515988) (lf 8855401037858544992332) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 13872496543862660726840) (lf 7969822176946659196936) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 121506572230797) (lf 119855828156506) (lf 936849884542795832) (lf 121506572230797)) (node (lf 104466155389082) (lf 105561572507700) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853149) (lf 1117024657439916144) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 6125057699778824273932) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 891794097059708948) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 1035913683047972892) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575865442438) (lf 981884782781349942) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500755017) (lf 134703731245130) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302663) (lf 1116978478823964700) (lf 972862187813208090) (lf 1302663)) (node (lf 12819243183) (lf 1080969471201902632) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898083468) (lf 9150566950839874437184) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 765686706262507528) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214780937) (lf 963875879145439243) (lf 8191246171619522560036) (lf 2214780937)) (node (lf 105015642841239) (lf 864785694911365164) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415303) (lf 1026938369496236116) (lf 135804250415303) (lf 135804250415303)) (node (lf 991345) (lf 882780300735184904) (lf 991345) (lf 991345))) (node (node (lf 6375596055) (lf 1117024658312331376) (lf 891820485338775620) (lf 6375596055)) (node (lf 106115691372719) (lf 119852807913524) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967038111) (lf 1103489670241091596) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 675621310113693716) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79174032212100) (lf 3506533) (lf 882787994900365334) (lf 79174032212100)) (node (lf 10994520702000933650442) (lf 9150666010240467468316) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933166948361) (lf 963872580610621498) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960171) (lf 7969624018563054534664) (lf 16040960171) (lf 16040960171))) (node (node (lf 5436088337) (lf 8456044555) (lf 792723697592205344) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 1117004865827602472) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893198023) (lf 1117004865827602504) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 7305649318299359805448) (lf 2007251) (lf 2007251))) (node (node (lf 10330573028832359645192) (lf 119855827861576) (lf 7674674288259443916838) (lf 10330573028832359645192)) (node (lf 66524279136309) (lf 9150566939844758159404) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 131949851967572) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 1116978477548240924) (lf 12013838499) (lf 12013838499)) (node (lf 12953567416) (lf 1035953265466703924) (lf 12953567416) (lf 12953567416)) (node (lf 1876195) (lf 1103472078725873686) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 7453178241490100633620) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p32278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188638986208c531c4c31446258e261892313c7130c4d1d1e3888746a3f702548fd41a3812a068a0d0c0950341069e04a81a688bb01c422e445f80e2117a22cc07108b14d263958742a45f106491751f980de47e29a3c2ed25a11f363e6827aa68b3a6c0d88e7ca54301b495053438c1600da9a0c69b0ea14bfe3f887d9912a1f6297ec6970dd54ae63528750a5330b2c07e83f705f91f3e95c87ce8b93172c2e492fd07ad11860388460901b21bc40647bf85aa019c0ec92ff0f7e4a6299fc2d503b20eac94c83d70f7f1efc4508808906b204441a47a1915a1e82539ca3f0eba29ca961c46d25854a9e953827e810301ac02780808f1f223c43585d0819b1e3c06652a3809601ac951533d809e487299dc10d09f203aa99cc75f1b514cde086933589f603aa03ec027003e01f2999c7c3014928c651083cb1461021e0288086a6631b54288532f90361dca996c7a310394cae206849a847308e40665329859e4a62993c10d26454c9640e882f915e20ba991c09705b603aa3c4c063019a1e24456877300f6001c1165321861a03aa98fc7550ba94c7603782dd01d54c6e23d850ea633147c3755317868a24c298ac4fb0bc94c4e2a38794a623035c18c530581f213ac982530f89c6018c206846f08994c3607c84f10c624c123c6c78d01994c2e08286ea8f1b1e343bb807a8f271e4c06653098a1617c2983c75507ad4c1613684750ed3018c3b453038f120332116c22d04694bf697e80cc913322c444c86f895630f24558530180b204d297fc3ab07a14ace1fb830087ab073406980e50eaa1af41ea86cf07e60c6211cd2b304714bf63c7880b911e202a3e8c86f0fa14bee20083a6a5f301b40f5855d029d20664508818a5ef07f415f52f5822a4a6a412c81110494a0694092d68f871f0c06652f383fa08923c5c78b0199485e0668515242e1e22978c2e10dc54bbe0828310a55f07ec95752ed8eb236d2946c11500da4a3213cc3ab04f14a3e037928ea5d7023c13c47ff91621ffa91fc06b247d4ba642488110f0d1e163e8886f0f091dae3b58848a5cf0b7411f52e58fe21f2644a87c8a5c7034c06f92b68ee31dc4429528f85ba4a3a970c3a507fd4b7e177840090bb22c442e48a5914e22923c8c79101992136458884ca5bb0c8419b52db86420eba91fc109256d1f363e6923f05f94b6628f86e6a5af0c8419a52d583ca0fc2969c327079e0eba968c4fd01d54a6e03681e925354b2e19092caa54f033495387cea59f22b43e652cd91421efa3bbc8a10eed1e5603280cd0f2a051a965c33524ea0eba3fec8b50ff94b263e792b905fd1dfe457877ea58f4a5c17f52bf811e019c0fc92bf04f61ef4962c8af0f9d4ace95987bea563019c95f47c38f1222b43be47bb81e60a6c17f476f904a1dae066876f0f251d963dd87c30eca1dac3b988232561207e3c680cc8ed303343c4878d0eca1da43b9881f25634ac403d52c3819a11343c692c19142207a95fc1f904694af6206854b08a54aee05082fd0efe4ae645787e0a56f013403e52b5813213dc07547958f2a4ace450878c8fcf1dac3f352b180121132957c2e900de0d4411f47a7911e1e9a94fd29f0f754ab645687ba8f4722bc3d1481b915a206a955c83f0a1d4aa606687a3254f22bc3c541a5812a0692952c0d306214a8e081807ca54304540a647978f2e223c3e0529f915a1dca94ec76b0f854a6e1a9814c845b1f0c066876b0f21089e113801f045906a604a81a8a53307e411941a9823a06a294bc0cd0fbe22b43c45295952a1d6454b529381a603541f8529180de0ba4947c1fb047d4a360f4814c810701ac041528b80de0ba40fd8240a513008401a822480ff014403f528797221d6c5c6528582120c521f5c09503510fa61f580e507d149d693a87fca5070814103870e8ee31dc4454528191461fb645887eca4ff1c94224854ca4fb1cbc388839f0e8d49ee9188036a4f30bec5c2527780aa08a23fbc8b50fed49d645a87eaa4e714b429f5271828a0d2244dc89b0df149be29186e6a4db1eb4427c8a7109d216e42d88b50f551d1638887448f3b1dc43ce526b8a3e1b8a934c59d075e218c4398804a4cf212c932c8b510b51d0e3888742a4c7170c0e352619096215e45a8856a4bf0cdc3d687ef914e1fba92ec40124b70c3c18380eaa4b314bc2ce5257828a153a92ac6fd2409494e1728290a4a31a6c2de84a509a9493e2c0924d8a5614f2925c01d006610ea0ffc1ff03fa0f02924c56d0aca049a923c1190269484e20c9212a48b49147b5846d1ec5491691e8f6f08e23d82921c135006208aa920c7bb247f22b43ef523d890611ac7b3523b80e2116c3988458a473208491bc88f0f2d48d604b83c1128948ce06e80e3006d48c60ff82010e1d15d6398857500e213fc22d522f80e213fc22c522d8dc61bac170922b8a1203aa914c5c109b5489e2718512a44b01ac03e4867915a219a911c115026d48862e084dea43f1aa43a847498e221d2290ec06b0212020290dc50f2433206c90bc8ad107d485617086cca427026427f84ac8af715ec3828574a42317a43a8520f89f24836038841108b5482e03584f908b501fe035810b00fd482627c8458a40f1aa437f92058b8a1d42901c203052121e64588878a4031bfc8ffc6a923fb17043a848b3916a22ca8fdc125034547e610182e3048d) (ReplayFast.packedGroup 6 0x274aa11c5c3284550c617283eea85f1d6c4ec542d8e2250ae34b8750a853106422d54278d4e1d42a12c711283d508e9f5935713a950863889340a83f1a743a8541d8c06088431144438d5210e621c802108854fe608380bca7cf104c21d49b98fea0cd2430d3eb13aa26244d393e70e221d444c489a727ce0244046886127c226e404593f9133a10a425e8837109e493c4d9941b8bae17ba9fcc9d90d421d6c4e94861934e21849f3d3f90b8216ec2e1885f133a26e446c884f085214b4097854290c321844ec875b27ce274aa0cc861107212f2a0bc4a52779505642688790c261bcc29e54138e6a15f2a08c73506dd105638486230c42017420a843aa81f49d496e540d85120f02a05c5ff0d1950262de84a50b61501e0cd85b2a80b180c01b5403811a02449f0852d10be213c29f540185ca0fb29ffc81710814ff63018601006d4c861829320920f0a8c48353e58122022c9f253fb826606e29fcc08d012216ec4dc93e1134d4fde1858400a7eb0a2434753f38bfe188a9f8c28907754fbe18586e6a7db0c841d853e7a7ce1c444ea93eb8eb227629f4c4fb0a4a03aa9f3c69727ce4f8c48353e7811e022c3ec82a305de20e404886eb27cb142c25d851f13394f8e3518750a7c314b42d052d585ca0edc96a53df80ce208c960929d103e003c11a53dd812213bc43953db803a08929ecc5bd0b6d4f5e2088458a7ab015c05d50f587560f5a860c059045541d683a81d7218141d683a907303be43d283ac1dd03b2078483a50c183b6076486053d38efe20729e8c40d08ea4cbe226932f00f548e6032854b113a48e40a353cf8e2608aa9e6c03f01f209b4240807aa797181434653c98b86072a2f0c5e10a6216c29e3c1e3023a06829e2c5ab23f54f0e06b860526a54f06368862d0d714efe0f1814ca77b14c42dd85d70b614eee208856d26c54c3616781f926194ee607a8045096e02929b4c69926d14ede0d081a5024a16c213dc29503ee09ea9dac31501d2149a9d7c56102a24ebc90453678dbe4d9c36653438c1a4d0a9d9c6370c7a1c3a9d8c5990bc94ebe1a7835b275b107420d870ea54f023c16883ab254d4a7e94f8234a7574c1421d53a989f2116a99fc2b7267d4e9e2828460a74b139c43953a3805605329d0c4110ac248229cfc06d03d203aa9cec77b2737212428a53998d361a4a9cbd29b272b00749125393803648929c8c5ff0c414e2e9c583eca6a30b3c0fc808f00ce207c3c892cd0fa24d429c7c6e10ea14e362fc8618a7170fbc9c4c32907814e1e35182c0a70b0f74075538385be07b499b538183da48aa9bfc6cd26fb1814349537b8812112a9bcc6c301d54dde2a3814ea6eb017421d534783d201b49a35373829e00cc22c5371846a0054226536f8a124d4a9b6c36706be1c3a9b5c2c90c5e1b4c35c522b85da48aa9b4c5ff0d254d9e302864aa6cb1a5c34953638a0a11629b0c32107594d7e25b80a2a6bb00d4115535b882210ea9acc03508794d5e3888750a6ab152c0a3535385da1b329a8c23304fe0cfc1d483e6a69f0ea41f8534d8eee01ea906c50724194d2e204844ca67f133c05e533b8d3a0af2999c2ed2593141c075427b858e4b2413d532b85da0fba98fc411087d4c6e34e82bea61b02843c2827a8f9b023c14a81f70f994c1620b84150e1d4c0e0ed8872a57f1fdc3f552bd809a489295dc7b503e14ade1648249256703cc021829b24850dce0a7873506d90dae1b5870706e50f5627a83d48f9b0b1c3e6524381164aea91ec08b266508b6033822c8473019c11c523581224c1245ac2c926191d9603487648aeb15d42bb48b180ce4cfa13cc08f04f122be07d931a915b139c28a48a785964aca450c0912655227e27a931e913b13b495e489b812a48d244bc05924852256038933a91270b3c95f489180b20892447c485247901ee031807a831302340c4423380ce08ca052c08b014909f6047827c84f7023c13d418b811a062a0c7c08d031d113e034844e889b01a422640a18116028224bc091092d112e034844a88a701a4229445180d211420c6c08d031908de03382368477019c11d423580ce08d20a3c065028d125604884948933024424c40a38116028a053c08b014d09fe047827e8937024424d488b80da4ada443c8a711351fee45387fa90f7229c43d47d591621f523b3c8a10ecd2216450888690e722b4981482d915a222a409c8ad10591fd640987f48fbb204c3ee47cb90261f2a3d8c8130f611e7e409879e90c721cc431485390e6214a41dc873107520ae439882a8f5f21cc3d74883912a221241cc895107120a644a882890fb225443e476d916a1db2207c8b5081d204645a88828bf720442fd48899022224a438c81110e12126408884890df21bc448487590de2222435c88f10d51ed644787b4902f22bc40b47b9915e1ee237cc89f0df1205644e86f88edb225c37c45fb90ea17ea207c815081d005e3b680168ecf1d9c00b532980ce4ca2973c06f25cd494e04b9252a48f0164923520980e24822256c0990959030604980c0817b024c05e46238e26188a11fc06f047d091e0378246848701bc121424180de0902122c06f04890a4604b8290a407025c901445b80e2116a0a6c06d0299054e036815282ab01b40aa408580d6021205dc093017502e604980b8817f024c05f415180da05420a7c06d029d)) (q (ReplayFast.packedGroup 6 0x22024d7d29f00f5268e06e80db0132025c381872b12192546097893e9293085430d49478e561d1249ec0db127700b411f47478b2a1d1a49bc72901b603641f883fe924f170449b49238132025c9b48093005e006c34d8926902b214c40a49118d3e1d42486c6930d2a1a5c36647fb8d821b92394c729121a1fec4918759122124de350893a924f10fc26e49238ebe234448fc75913c523a630a88e390fa1fc2468c093012e0c2ca3548c3863e04b419b48b7863e0cda3fdc729121a1fec3ac8954914b13bc35e886f0f21200e80381af1ef51fee394890d274641c447487fb116e51cc49b47fb805a0a4c1bb8923123e224449b88c311c60c9c38e83ad1002200c45287fb0fb20d1c14f825511a2164439f491f9246036c016823f012e44c448f913f04aa451a48fc095012e438c06d802d047e0fec48f492381b600b411f8097124624e44938f0d04ce45aa493c093012e09344938eaf1cea0fec78f8edf068a06bc4614939819e4e4a491c097012a43ac12790f091d3248c3a793a30e52243406d802d0526033c04c80930036025c49c83fb062a4da434882290d8223a41d5893d128b2514478865311e52516330866d138924f67ed829922ad23a6149802d003608a406d823f012602544a288e9127a19b410a90e8928b251414c90db21cd25167cb8fa5068a3ea249cc0db01b224e2493c24d04923c7248fc91f124e230a49dc0990126147c26d492392460a4c06d80d9019e1a5c18a893987e2100249bc0971f4e24dc0d781b1201524de7d38093012e3dfc0d68fb4924f024c04b8fc1035e43f2491c099012e1d4437e86928e5341c4394491fa28642341a29130922719a430a48c58e5a1d0a394c02b003604d4067922506ee4e8c0498095117e1ca449888c3122624dc19083370fe6214c4d789b7127e24e404c852d277a24ea45fc8bf025e04b448f48bf917e04c44684729918a00ac00d813506ee4e8c04c8097012a2514468891f064e0cdc3f587f712464ef44d18729028a249c1a448c58056006c09a80db005a08fc067922506ee4e8c06c8097012a251c46288bf116e0c9c19b87eb0fe61fdc429894912a23a3c743834507e23a524a8c32702be05dc49383490dde14fa4a4d0091d163f7c1a2825320220fec80649478056006c09a80cf244a0ddc9d18951122a0c7c19b87f310a602640498095135e05144a393bd129214b44dbc53f02c6059c74549518056006c09a8951124526be7ee8f75035e3f7a491d3a306ee036c016823f28860c9c04b809512460cdc3f589b7124e05141a289af030a3fda493cfe507563f72491c095124e248c0c281451fb926de19387f70ffa0ebc0c289af136b1ca493849518056006c09a80db019e48941bb93a301b2026404a85bb28e216d42db85c70a520fc4193854f124626dc19b83cf0fe63fac74a885302ce14fa49fc52b0b0a14fa486d3a312a2243483888df030a26f42dd893e93574024745825b203524fe4a893a3121a41c446f8185137a24fc04c809528e216d42db89b50b8e14a44d5854f8e5205142c2812f0a9e498429f54738056006c09b50e18a7e436619b90738fea2152838c0930056006c04a813b038527a63a781c6921b026400d8097005a243414989e926d208a24f4c9e9121a23ec06780930036025c04a922520e63e8c873907121c63b1c14b83fb02be4362839c099012e08549b489ca93d327a449f490d927e243483989e9879e27a286dd0e1068a41c2839c0cf0126006c04b809526360fec839922521b6057c76753a381b24e8aa36d3cf058151ae35182bea1af21f43094ff9842a21da7d3c093012e02547d390d703663fe29e8c4eb27a1238e47188c29f6f51b4a35901103623edaa36d46d21b5238e1e788e2a8e3026404a946f8a6216da3b8c7710a7d1d1e3968746a8db3fec0d98fa8a8d706b40d78f849f7b06c47de546985c6080c120546785ba5182a32cb0715ee10ac57342098412082c3875463811e0b1c3c8546183f60902992c4eb081a114c992849aa8bf18cc228545d812213b4439545b84da09a48c2545985aa078440f545786be0532a2ac1e5076e0682a29c50708bd514616d82a903fa0a42134c2691e6a095c8ba426984d609441348f1aa89f1d643af8dbaa89b1d7c3ac8d2aa8975124a25875b0eba33baa25cdbf0ec633caa24c75f0eb21d8467854078a62501a4ccd43b01d602541e04971a89225c42168998a89310bc2148980a88f12cc2588f86a88b3e3c0b38f74a8871cb42ca8742a88307dc845543f8b361252a1ec059027506260eb8113031150ee04b82e501d550e634d868ea86f017401b52eb83ee0a6497554358c0e50ce399870ea85f0c2435480b3057d1f3e16382fd0f9e4baaa14c4f30c5a1132a11c0e901ae4fae03e8240a7cb1b54180538383c604740aa49d98ab22756282845e93a713fca1449b3876e494a4d3c2b70637041405e431386360354189499d87b20ca41dd49898b8a02dc0e5496785be0fc2483c405270617d243bc5f90c29204631a881110ed2366397874490c314c42d9413f822e068209cc13f003a04e241bc8370f5e022ca1188d9011a06e4a1188d9025e269a41bc9d90fb650bc4d3875b0eba274c4b3890727d6275437593e50a3e26244308837133a16544278429249e26ca483c08b011e0bbc1858906a847508ca17d42f0d2e) (ReplayFast.packedGroup 6 0x53c426490c491af01b4035806111ae52a475e48d7a1020184036846f219d0186030815911ae0184840806b02ae3a6aa5ec6ff0df615f24d2c52d0a79235ea5e94f521020184a7b8159298600a400c843f087652fc46b85fd28f653043a0859691af01bc03594f911ae18c476e48d7934a04bc46b54f980d63bc2a7bc15700c151d60fa9474a9e716b40d154d1844a189aa63c46923c952f6030815929793ebe0d981ad1f5d52f684094d1297a4204a6394c329e552f60358dd5210252f403590811ed6118c7ad94cf0be952f6a7994bca9eb01840948796a9e71324a678750a9e317b43a854b9a97211ec24091eea9df120472450cd8b861d42840c06129de04a484090cca9df01840b590cca9db16f426d54eb849a4532a72c1b301e2028aa4ec73506e9416e82d8eb8a19b01ac038806d1d72018482dc1571dd13a6e773806b08ce3bc2030ce9b00c2416c038806b219a5274a728f551ece01ac03884791ec21d4434b80e301a21a6c29354e580c23a6c03590b11d2e119c75154c180e201bc398864aa93b009400c85ed0b8604dca4e54b588da52d2a4ec06b293a3a72866c06b004a006409d8dc2a18b01b40358eb708ce3b0a74dd0c509023a6c038806d2199029614d80a4a97353048ec50c580e2018474d806d2189417634f8f969d3711d423480611d3611a4030847502be44a2762c15f21953a6e03690ca80c300a400c843b216201823b5c84d0a81018682e94b929861dac2e094e500c211d4762906680c312bc278806f00d6018474e8e8f1d4613043188e9b113a103440e94e9905e125aa72c06b00da3a1c23a8ff28ed752e4035846f08da3a8a289c76b0a2552e6038806b29ca42c4a5c9058a9cf07d411954e5a0b617b4a618ec4a9c72154a6ec7f50679416ea6e8029004a00642e085c30876538c09b905aa9c7009400c813700e201aca718e9908fe413aa71c47308ca3a5a82dc07100d63a7c82d846920a95386238847d1ea95376a6e905ca9a301c403594d329a152eea5d91db0912477aa5dc47f2975537e234847508e6479aa6ec5c70bdd536e0fc822ca9b3086ca6bc33d29ab238c30d54d388e611d423791f4a5630b3c9584ec58ea2132607180d109923b1429354d1a48a3dc4038806b248a11ac7b754cf805200642e0843aa99b1ee43f054cb9ece11947af54c9a97a3d8aa63c06b08ca11c47af5475849251d2a62c8290921530e01480190e2610fa82ed0b120b9530624391dea97f00a400c843f0d4a10eaa59c713224f1a9490250c5a9664312863d0c702be449aa5ecf5b08ce3dc2a5dc48123e152aea558485090e47c2a55d1eb091247ba82ed4ab00e2417482c807100d652e674c848720bd4176a55806b00e23a6482e905f091217ac82d54aba95611bc23a847320d6419c2f5906ca95701ac750806b295611c475154ab80d63a7c2f594ab1d3952de3f887c904e552d62338f58a91f17f431151178e121c0c2bc50dda91e3c6a858c025003204ea454c82b115119363f6833c8c93193438186489f7742c40af91169f573eac86e81b11f753eae0d981ad1f5552ce0af9124a10301c4036908102b24052a58c4a50d1952be35480b709bd3b1601480190d421a7c21e4e89881a1252738ce711d1639ac0d78e889ce352bc73881b11d8952be0d981ad1cdd52b610d861aa95701c40358ea308da3a62997c015000e4cbaa54c07100da01ac761846d1d714336866815f2259529e2248f66a94b1a7c31054a38bf2184aa50c52b24fd527e1858404a93b01c4a4e846f08f6413aa4ec07100d63a642318e968f2f01b40358796a9374f4c05154998e5e0e7c3a2517182621512845c549211544de89b825f22e1525e124824d1e6552564db8876a01f425c782815f220d05a675481691dc51e5e0b88797201e524e74981611d0d403e036806b02da3fa60ab8eb28f2f01b40b8806b1d523a2c0ad8ee282e305c40ba815f02d63fa20b8c171201e05947ef417182b205c483d414784761e5c0a348d7a40a235aa48cebd02ae3a7288fc15f223d523e1248f34a91b16fc0cd81c4a9171fb419b5123868a448a7f7c15f02d63fba867c475219d3bde12a8ef6a9133b7412a8ee0a90f096c136910aa90b16fc3a849ab80de01ac4d5548382624b743f98853127d41068208e9104b640d2a40d07325b951fe1858224a8fb094c1269148a8f701c403794798bfa192aa3bc5a7095951d6164822c8ecb1d9411a54738e121c34106547183c615840a7546b8812119422553e783ea4ef616b8234a69b4d34421539380a2020a9bec50708b5444e8898253221d4c1e36486050c894a7e20984ac8b5716ac1f55271a50608fa8b5c59b031d455e0f082d9260d451e0eb8113028d450e03281df0f2144c6167823a827f06f409f50fd8b7a12742f050f1872e0e34556491b838e4f2408b83ea919b2334096813114b9233650b812f17c122ee48d88bb0262233248dc12f025a246a875c85b036d43a639a870ea1cf013404150e38e5e1d0a86dc42d0a8a214442a887d0fea186437a8338a01b1bbc37890e09fb7170c2f84fc18a6216c44e9857c9f6b1d3c7d4c1c7038a014c05e4fa7894a13727cbc5fd0c413c7e311862100ba4f9a78ec5ff05061a3a2b9c7350ae53b7e35480b7057d278e02b80c0938b026404b937c937b3c448bc846922f526e630a89b79372))) (q (q (ReplayFast.packedGroup 6 0x192c32395c78a0e11624dbc6f1136d57163a786e2ab8700cc0108134ab830dfc1c98abeab7f086c54755bd890611f423891d8ab771c2c1dd525f863e04b41be925f037153ae39994ea88431a7c21055b98e220ca4397870eab6f084c58353ef8d464fbaadac32907852a1e10d8219150d56ce098853eab630dec19a558dab1a287aad7c05d087d50562179414ab5b035c0748310ab571bec37e8644aa3f1704a8f55a98b1e436a86cd0d90a89569e098956faade21faad2c219152d568e5ed875917b1501618f87270ed910de3148623086e5012ad0c06112e9567e18f8334ab3b238c19e52f1a5e21baaacdc73306e156662d7870e87170e2c59a5597a1b25432acac8550f3e0602ac9c31f06f20cd2ac8c3770e89563e02a80c0ab1b1d6450e558b86f6545a210c03500421082ac4c75d1809561e0868310ab0b1d6460255838436027c15255818dfe16caabfc7f5067555f62dd9356a9a30ca41ec83bc8843108420994d0aaf70184464557980aa02eaabbc347257e22daab5d56b2a6f1d84a9b557190fe22043fa88532ae20ceaabac21915c555ce15e82bf00aa02ec08386eaaae31bdc2a1556f90a61512ab6c37b15c155ae541875d148955a60c18860aa6313dca985567843221daab2c42f2499558e398864490b7216c9f055618cee197c591555f81ce0fba66fd55f0eba1d6466f555f99c21d846d5555daaba1d6c3ac8d7caabb35fc3af8d80aa2b55743ae9514aabb33343b08d80aab35564aadc76129c95566608875d1779555e019802102755556010822aaaa70e9c70e55518b824d5aaa7c5432a9b214c43f554b884255262098620aa8f078c08e81a2aa8b228caa1c7ed109a0cdc37b853eaa8317f4a9e5267a4ce150aa9fc10d063154f63958644aa7700dc19892458a6a1c3a447d245111d54e6a718542aa6f1d6452355358fde217a42dc85b27f554ce37d8750aa63140c373552f86120b0aa96c75d0ec2328a93ad3ed24ea4b5a664d52d199a1d6c664552d8eba54ae3b18d7eaa5333043ae8d66aa4f1d8c6cc55258b7a1d42a91c379116d37ee21b82230c4d37de53f81331af937ae6fb8deb0eaa37eaa90d5210eb61d8c5df5521981e1d745dd551f8a3e17c2a8ec7590ebe303aa8dd5012a331d6c3af8c10aa2f538c2a255158eb2332aa89cbe90eb22f9aa85c75919d154066078759181953e608b813c974b1c5c38e8ba4a9cb1d645df54878b86246aa2dc07328b54a9e0ec92a6a48703cc92148118ca22042a36c74b28d9444ea439112a7cb04049f2545980ce5162a6fc4e70ba548e60ef9238a1eb0b4487a53c189e64f02a5fc50b29f148ae049922aa18b1a7486240a580860292a3ec25728f952d623a94b4a977537ca5d516b83b645aa878c39b21e13e9e2de8fa6a8bf13cca2f535f81ea4d7a2a7c52b0a9d09e61688278915b03fc45648a781fa229a44fc1e1113d2276034889ca95f16fca855471840a5402a05c4e3297d501e0f394f2a7e70104a7253c58b8a52ba78ec69d1e39248e2e08922a77f0474a38533f8ca221da995c1ed2655480e2df9406938f04749df498d8d3e4fca484c107267d239e34c940a824b079c092483b83ce4f1225ec2e3240512ee34b84bb0d32271c49488e701160244047869d1212086c15287db107612f4215898caa2318cc3b2550b833616d24d0c5b30e1a0f024cdc08d011e4fb2481c509107b0b9c07547dd8a0a15649eb44bb8d321a7449484bb107a1f743ad899a897724a447386990116024425e84bb0a1a240a4cfc75b0ec625ba4cdc08b011e243c4e7898384360a924bbc1fb047d240e4c1842f12ed239e34c88e70d36266a473c8e70d361a5c4cf48e791ce1a7448148e78116023c10d82a50fae1fbc47386f50bf20cd441b875f06ee251c4d048e7811e022c10d82a50fae21ec3f789130c2a1944332883713421cac3a28377066a0c7c3b1950b2932239a4d0c69b1341240e34d8902aa1f0ca41b6550d826224fa489c2191225542e34d895a92531a5c494875b12593fe632b8ff8aa130b7412255078cae085413988772a0b21e43e35503806200741155501869a090aa7fc1fb04854cbe9978236a9fb1c2c32554fb8bfe1a643115299820e02fa898c29525311d969978764a1bf07d412582329f7b07e48984faf9f5e3ef486f46718cce19c2a7cc46f297152ae39985fd0c894916a559244a9a7042418c488fa9563dbc4478f70a957534ca5554f78ce234843398aec8ce319d43388b2695cb10bc2168ae48b5735e42178d52824b04942d5522b80d6040c9155223809a488aa7ac1fd045153ae38793052987182401b54c188224822a5fc40b09621252a54c3c107e144de16a8341047110ce89b825329d5012602484790c2210ca9ffc11d253527f634d860b09461a324f5c9eb13fa280c10c8a0893fb084c10a8a1693d727ac4fe821b13d94ef618886a30631433e2e193e2a19707a41f750c585120af2408c5f910ee1ab440850818596040436c92169d7b015c05c4e9b88ee12dc07a84e508123a6c90d946a9d3711dc25b804501ea161421893ff0a1d235e042808301ae008422c44c98c664ef2030c06d2102018426488d708e611d486848d780da01ac75f84711d851326030908111ae3a6c23484751d7a17b403687510992432a75ec06d2986380a74dc8d700da01ac03090811b8a) (ReplayFast.packedGroup 6 0x5c47718fe91d255b0e1d39148a48b1fd4455873ea3332a8454e8429153d085e10b92d6a32f1b0434751458e6249128a0c095012e0f027e8d19722820a6c7e84fd781325b0a7e9c1ed07793f1e7e391991fae0a648a84fc79f8e0a5414d8fd29f8f3f1c14b9144adbb5a7c87456db819e036c18856d98c9259dc91756d78cee197c59749a183322682874c53121d1577eb3b95deadab0b6c170868eada717fc34f948f0d82514434756d185b60a42b67c1e3029d5a962ff86232d8a5a923fdc69f0ff55b3617a8274a54b0394952535f808a4d7ab5fc7592d7d5b2e1c28ba387222e8ab64c1e507d54f6e01893daad8f0f641d256c580ba1882b61c413006d5b06209953109595afe1ca839d155d5ae6b5c90191d3e057c7f856bd8d76222440756bb86160b0ab5cd6b71d7e05ac84256b782ae056477656b58876180431156b3883e12b2b58c37106da07a40a7563981a658e2b53c2e9048157a6282845a9947328c1e38c6eab2717fc34f88e70d2607f4b53437386e60daa95fd593257e57a20cac1950b655abe38990cc98571cccb4f870e983b30746154c138792304ab4ecd270cc22bd2b45cac7159e0f1c5714ab1ad3a2ac4559547dad163be4a3e913484e3084c13856ad86e25aae090870ead531cd492256a78d261b1414856a58bfe1a4c9798622ad3f0cacb4f56a3869e1c3ab50c5630aae1c3ab4bc53128f543c61c5875921e15a2eb4b968aad3f0cb401b51a1a3423d4c129918aad3b0f2c1e78ac8ad370bac12056998e261a7c86646ef8dde14f2615cc7b079e30aa0c8c19103895a5e12f82491e215a567a1919d04a64612b49c7350a6a0cb4387527f8a5e172c93f55d9991e4b5c5f4438bad2657641c58c10ad2733ccb48c395177d57661c795d8982f0f241e58c16abd30f2c1bc95e8ad1f0e3455750439e6e410c0b59114ad1745b4a3e8f2aac4f016c09d50f1ac4e43c41c88ae098e731cc1e78c20983b0f2c1e48c1cac53263c03096218eb22652134c26904de09ac12c8f0eaba3574454c8381153555262e193568237046408d870ea90b0cb41b64399873245b412d8f2aa8f716fc2d8538b8d3a4812953c1f9254d3b7e05781c6934314dc2d9439984aa09b478841bf837e58a2014c5ff0d3a0a2434780290732066c2df89a1077e0bb40f6938a873352cc2ff869d05121a3c34985032a9212b20dfc395073100a634e81bf00521c4c14485ff0d3a1a4c34785032d125a2c38380991bf63b7c25196212ba651ec90a41bf8e265212014c2890bfe1a74349868f0a06026438984ad00520a2434e9689270a0efc0c980eb06060afc0df8750a70b0f6c9c2568d8d3a4332b45c09907820eec0c9819b07b603ac01494b309595a260578309057d5a1e2c78d1aad075a1c2c79682ad0f359c2c48d0cad0b5a1c2c79684ad0f33042c48ca4ad0b161465356838b0a345ab40d2670b3935966b2858f0b0a3452b3fcd7d0b0a365ab3ec51f0be959ee2c8859316c1072601581c8acf332942c38cc0acef1cc432356759a261d6c68b4d659aca162468554d5a9aa0cd2b39c7170e3a31b2b38c5c30be959be0cd85b6acdb035406983eeacd72e2c10d8c08acd3086c10c8a94accf170c2f74b6d96da086c5ec566588221172b31c51d0a4a2662b30c66b0cda1994578498f80c2263a92bc5cb24ad597e451873eacbb14ac588565b8e725452b2cc5c71fb5595e16f83eeacab19b456f56538a5a14ac66752578a5e495ab1ac42f2c6959461d08744ac9f086454541c9803604ec0e450db8262436ab26c75b179d592e3ad8be8ac9334ac3ae8caea407175c9015647971a086c606564590fa186ab21cd2d0eb634a2b20d63d1b5558fe6968cb18eba32c2b1ec75b1b4d58eeb0d8bceac73035c2f256378eba1d8c6d45635885a33fab19c42d0cde25224abccc30ec635aa290c06112ad1466290851901d55706ae08389173949de0fe9276ac63496c20252c78db24b1ab17c3a507f926de4db8614ac5b1cc438794c38c0e530ab15c19b07790e2e1c58cf2ac5355b4b13d0f117790a7e177829eac4b1a8426f54358a6650d2974d2e90a1d588e409877cac431a84902561fa0e6150aaf8d5f10fd5569610d95a4ac3b10bc2168cfcac370c7cb0cc37d2b2d205640a8542ac2f033443585ceab5304c4ad45615863e0df40988336ab7f0864adf561383060712ad2d5a51689583e2e2960eac2310b469b55d1871a5742b07c6a126ad0a9610d82a52c1b4bfc19e4b95870a2e52a83c2312a0d582e00f803102754b2603892c8ac1300d429c56078caa21dab02c21b2b3d580e43f882b092158060a2817ea1c30c7c29690e0abff07140e395fd80a604eaafdc1312a2d57e61759270abef04c486c55f582420542af9c5330e1d57c6932859cab630c7c10995b0abdf0d441dd5431878250c41de55ed8e3e3442acbc1312b2d493e214924eabd717f431255e9863e0d22af3c69f291d579600f8035087550ce38985fd28652e4e13b809b05490e661c48a9907322e4aaf1c2f7053d24660308918abc3574c1dd55df88b21922ab6c395071a55b2aeec2db2bb7041418a55d9977e0e6455755d7877a0efc04b95d2abab025404b83beaba70cbc19880368393025404981c8aba30df41c88ab2ab9f03a406b8314aadb55b461549118e262442ae6c69f26ad572e1098334ab93)) (q (ReplayFast.packedGroup 6 0x6c83888df036204dc74c43e78e561d1404980db019e006c04b802d07ce52641158eff0e520aec472d3bd05811ca60498e7b012e3c8c14c96db11ca098479743e78e56036c04b802d012a08fc325870b07ce0f0439443e781b600b411f8f15012a3b4c04b8f2301b200ac1e0814d07ce3ae47a483ab262d23bebe388f10cae195447748f181b6006c01697c511e15f264d18744af8f23cc06d801b005a5f161208f15049e08ac77f44378d4a10daa5bd4b706715f0e01a803306655f063528620af7f0aac16f83c103ca03aaaebc037033e575abdec49d0bb216c2bddc6a906065c0c28c849d24515ee604b809926d15ede14490c505825ed608280baaf5f375cbd78e60a6a7140c9a957a18902121c23a8e4d2f423962711c46f1c455ece24f868caf631d6460757af88de3972b37c1fb2cdd08de0fa824d046d5eb653c821914014d7602e935d087d5eae37a8334886310c40b78e18af53066ca6857a7874e38fabd2d70308011316262810709ee149abd1c28913395e8602e9798898f131c220579f8bf25012bcec7111a162f34bcdc13314a54c7e028931eaf331c4c98f579781ce1d2c27d922caf271d6c6db4d9b94c604c450e4b0d8eba366a218c4310b222c34218871102622ab2586c431161a19b43379792af2b04c460457938e225e460988bcc961b10c43898711161a04c46014b0d8b2210c6389871108622c346ba86771a092c36388866d0cde342a218c7130e222c1c586866b15cd011e0238430a52f040494b578f8e660dd2bc6c69d0c0a1a3a114c289051e08a2bc5d7312a121b9285dd18521760d148d64271a5ca09c2bc4c0af05855e1e2ac922ea6b3007c9ac578586ba08fabc1c05301815bb6174835124e15336b768036a95f1294a5751758a1214049e54fd383ce3f4a86ec5312d650bf617e90dd1e110bf617e8253049a454a17ed13d04be45d210ec0f9058e07dc01e829504be0bf4a66821caf030fdc16592b2aeff155c938577d806a00b4013801f2bc15dee2dd85c303455de602a93f8aeef0ab41895599ab320f028cbc605232d5dd63528628aee71b049e54fa5836606b47d24ceda35218c48bb4c778b0a35e2613cced18ee0f3c613577185d208faa88c4f32a214676077807a84bb13e422f425184ba5dc4128919d04924612bb8d77104c2093c8b65771a292095489a425d84ba09ac132825922650976128824b04ba45d2a3ec26928f909468a9913d04a24552bb7c42b0c255daebb58f88aecf5d9c7be576d80424892801cf8f200606bc80c576ba02a06bc7fe57679fee06bc80446598cb25d9c5938b310ca22cb2bb4cb27155a086c54a4b4d842608546014659aed25dac592865916452cde59b8b9d04262d3259bc219042a2cdabb5c6530cca2caabb4c6610cda19cc6d65767aece36cc32e8daeaecf195c3348db8a16f19bc6d9493b927603aa7e7c2531f9d05e685b817902c6058479f4179a16e3acc0bc8ebea16f05dc0ba815f216d3cce799817702be42aa799ceb102c63cca1acc24504820d6494157658eb21d7c54057638d321d42145c6cb05161a3a104c20905215d860f283b7276d5d7e280929e9fe7057c7f9575d82c63a1abadc59903455d6606980e70a4d5ba6991899d0749524e0f5815282db05b4a494fe79fce5ba4748549382e2524a94bc2cd252e4f923e7c1f7052a1f3ababc15702c23e0abaac10b01095d4e027822b044a5d463538620ae9f1a74aa4574d84060b8c11f574b848a03940a9574982120b7418c56cf823a5b3aba3c04d02755d160a9815101a64e52ba1c4ff08321182ba0d3df089a5cfe008801504595cf61338e8eae7711ac28757158d325c52b9cc4f50d7d5cde35182bcae6b12949ec5733822a0542b98c2eb04895cbe0f48152a91704c4a45572d826622da4dbc6ed136d5cae18f837f2b2d5ca627185108ed72164211876aae4f04bc2a246078c0e115c3255595ab2a1512b92c50109595c8e30286468b9b17340665721aa621b0c346571f80ba3f5a95fc723257d5c76319862f2371481634d9204ae371a843548312a66304049985719837a068a3c6c0630f1901262588048a8d713942a4946aa66b042c03581ed26695c5e04b82e301d54d56275840d089514ee0ef935488631024232853b08613f9e0b5815f1fcd5c562ff868eae272134413511f81f201ea85cc60527e921b685c911f1e812036406886cae2314ac2a6570f8ca621dab86c1592e17055c778476d86421db2b84c6a306161b92b83d3f5051256ea9fac69d27e959be320969a90231c7c40853e5859a4f9287ac1d921e9465e34b9196a83b16fcb374dfb8d5237ea915c1ed2455029607980a49f4f1a6c7d34fe98b763fa24d0c5bf13412296353941c87ab0b641ea44d98122229226bc4d90e9e135ab82c04f24f55c0e184830301d55c0602d924b026d5bfe3038458adfb21e430d56fb82664b72b7cc05b087554be057952eadef1a3c25e864eadeb024c04c84dcade7025404c85b6a99352eca6456f1829215e4af48576addf05241b856edad3e5aa2b75cd9b1a5a16046c0547b8b7e51eab5ad6b50c515ba60b581571d615b9e31f870eadcb14b42a1547ba8f616dc2f081e701d55b8e0e581c7022e50f2651cca319e55b8601b81972bad57ce39a95f2adbf1b14b6a86e6acf359e42c1858d194d3fa62eb88609dc7) (q (ReplayFast.packedGroup 6 0x2f3c3ae8bac82e31a5cb6a86c50dc9038e07186970dc61b0c375892f0e86268c396872f0e0e1d2448f85c70e221d440b8925b06160fec18781eb03ce3f4c04285c12a9204e405f81891286292c4988a4c928724047db8943079e30c42c28c2e928731fc2c28c7c8313343468b8c3b0a9e29520b8c7110d2e1d4497886e30d8224bc3a487430e0a0d64396872f0e0e247c4a186c30b8e4cac2dd95490bca079c7e981710eba349c61d8c8514aa346c1e38185031243da0b8ccb3183e32946388a3719520f3c1939653030a49a20b6c7212bd9056e0b88ee302da3a2c0ad8ea8923f1a5c37186c11286247a4a2c46f08c63d7a4a1c9d913aa15ac3a1494192721baa48fc6970dd624e448f493d8212021a49dc47923d524e60848084923f1a5c48f888e926f3c7c21c492f8d2e247e38885e70ea1245e00f8035087d038e0308697125e1b8c36089172886038c06f807100de261c9ab94cf0b7617049c885e5123e25d2497c6970e22484449749318b0a5ae2497c061285a147c48b807100de1a5ca6785ed27224d244ba8987123f25c48f4918f0c62477248bd443122e01844ca897b0b9625fa48bc6972af9245604c809726c92436296812f0a7d24067d7900280475ee44808023012e465c4a2490180461d7c48f802291f7024c04b938691e7006c016822a91db121c240905291d7096c1369034917f1cacac840238046037401788ed2886116244ec23f0c8d226e383870b0c8912fe04f84be912f4dfc3484833a22a057c857476f8076490a0c4d0f30c6243ba04ec4752971008e04e80db019e024c015801b012e00b4476802310661cbc479825b04ce09bc4188189113a4ef416087450e8608ac83881350ede51e44758897117e40cc80483ab2072057c1a98fe2912f025486a816b1fed1dbe00d802b20e204d42bf80cf01b60c64418809901260224016809504820d341ab83510c5652ac82e86df084622fc3b788fb11363ddc7ff8ffb20023ff47ee84eb081a07741688896913723ec1d5889a91f7025c805815f1fc9226e808815f1fd51dbe44d95171229062647988330046033c06d831104de099c13680630132024c044801b012e00b404a8225031245248a790e5229a3f0c89f824106ae0d44275840d08ea03bc315908f229611340eb82d10edd200e4018ff483633ec486981b1200d23ce0118ec691e353c4375483380460e84be4418981b6033c00d802d062208944774023a93224dc01180d901ba033c06d94991276025c04a95d529521c2c419818891df096c136826722652276049801b012e00b415d889d045523b647d80972f72272c32b866913ae465c4ef48eb929a23ac331894291cb06c47d948df9f565daa44ec093012e227204ed7b90139227635382be90671c1ca7e45d59ef618447c343e78b7616da04ec9390baa027406d80d910660f9c4eb89db129a52641f689690792036c00d802d048223cc1158f13049e3bea1f3c8330baa02741f38631113a195c32a899301b60364016949907da090448088eb11da3c4a44ec0db01b200b44e589d1129652641f689650792090478948338baa20c604b809527111ca677b8ef28bab02741f385d50c62276c06d80d9012e02540c4870b295239ec3ae89688bab036c016824701b2025c04a8f0d1d92062438594a91e2639ec1e183ab128224c41e589548313037406d8099012e243204ec0db01b2025c04a809d03121c1c39994a88313181404e80db005a192cbc2864b013a1ca43a288ee813b0f9c03480990126022404b809511de23949d1892f0baa41d40c48ea71cda3abc7608ebb0b3613c4206849b05a2166c1d58833106220d43e887a70f2645ac0c6809d002609e244bc06901ea4b0a410d2c10899175647293a3125e175444b809701323c940498e750e5600bc00d8743087e17ac4108f20912f1cac04c8093005e006c04a83ab1cde3b543a1843f0bd63b44410c4d7296a245a2eac5d50e560264017801b012e02542dd8743087e16dc2f5870d296a0f0c4a145d581ba0364a2185e4831323949d1892f0c56024c0158097012a17547408ed91e520eac1688821103a4b143d192eb03123c1c0d581b126023a82410c0991ed21034275802f00361134233843f1eb91756395862b013200bc00d8097012a13c42a585d51daa3c941d582d11042114c204843f1ead208604a80991daa025c79280931cfa207496287a325d6062478081ab112e4d122eac62b0126025444e881d0f4617544788e6f0756044c8b545d5913a208443592370a9613c40ee8097012a3b2c089859b228e237c1e785d491e318ac44e92c109e2077403480dd01b6022404a82d111e2207c07980f51d9a3b5c49e93670c9124be3158099012a3d2c767892f1d6a23c47a8492f81323d2c0498e790e5600bc00d8743087e17aca5a8f4709ae245e25a897291e3152c2cd932491cb025404b95b52932239449788ed129623ac337894291db006c016822b012e02541e48965122e23c4476492f803600b41158097012a27444aa8901125e23c610c88f091cb006c016822b11ca3b1e763890091cb025c0498efb01b6033c1308f2d11ca0c42763c75d11d939eeaea893691e33b1c1d58ef491df272c47d866f1325237e04b80951d963abc794889d265a45aa394c0db01b2025c04a835129510f9e47783e7012a3b4c0498e7b0056) (ReplayFast.packedGroup 6 0x115c7284ff583a2074c7f5cf7506c63e127f2c15f1ee93f8e1b181551fbf047cb554fdd82123f667358fcf82be3de27e5c33f07e659b27e1c15f1f7705347ba4fb588ea3e4a7d9c56d1f213ec627392169f5f07b434483e70bc93eae0b18f8e9ed3102c24b4f5d8c5e3e4a7abc06b021203aa7a8c46f08e63e342f58f8e9e97074c16588729e53023c168881e9e4b0b241678f81264e3dfa791d3ad24113c8698294369e1f040423188431ba61b647c94f0d86c63df2780c1eb029d15ae23193931f0d157e3188f9280fb01f4102cdd9003e00d410382050abe035c08580351bb211642b585f28abf157c22c80d724493bee07d807a9def040436c85149deb0a5412482fe9ddb102c0438f869db3019c3c9822d106a005424d4ed7811e536a76ac2551f253b4e4538f789da303f40ea8ec89127092414a88929d9f008c7c94ecd81fa3de2765c6a10dc93b1e7658f7f1d8e4ac2765c50503da01ac6ec82e528760edc0928f7903a23dd42b681a9278e4e0c2d283671c820822764c6d30c5e09541648ebb001e08d4763c7c511121ae275dc2c900ce3a9e3c88ea190de1ae250cc62f000628624d7c1d51ef1000e001800f135d3a0e04884e30f113a060ee8f750ada5b3a73ecf93110b1394034846d1cfa22149f2826b04aa09847c18f7d1ef64abc7bc8f8503a63a04a14801121013a06166882310de4f02442c88504d609541308f831efa3dec9578f7907ee3e12442c6d5020211b4272888510861452442c6d50c5a11b444287610cf539f623686d5020213949cd87e89cf7208c3bc9429001201ea73cc1e902a615747c784711f2539de4e38e6f9eee39b60e78f789cab3e4c127933d1ef5394616c84e908b2116c2a3856d0c563e443aa81e10d7a537c435888c9c97008c36886d31f1a3e0416f8894881318cc20484f308a53916a0792da9c8302bc0e54e3b8d423ed2651cca31eb611bc8f14ca388c611a47b54c6998d2371c0b28dfc98d305d40b08dc4984f309c64e83c718d1306661383cb079230622afc55f0aaa1c3a2b5c5650ad64a0a0b4c1691dda44740b2908482d305a40b3817b20f5307660e8ca29bbf059c0b981771fbd37766ee8299052a3e7a6eecf99052e423a522cccb148a04cc5de4b3b8ae21c3a02fc4df00be171409c4a039676281c0988a02967704b40978b3a832b16fc0ca4c579f7605d40b2907e92d3511c829489d913a418425a8f8c913b12dc2588f8a8eeb03ec9a68dd281df03bc73b43d589ca11ac28a41bf8042116a077c71106160e9c07783d50e220c2c87895fd1c2205ac44e40ef837e315c01e871106160a4c1d390f11bba03bc71f8267233a1dd43bf80a1035604e44b4889c9bbb1c441d390f11bb904f6029813c898f015c38984c6992353a442044c78826131a62bc30b1922315a6e9c4b12e5132461ea830b0e2232440ba9552992305aca1e889c98af1c441d390f11c21297e917868c94330b5c12d878891e7024c47982c087ab1c4418583a70e220c2c87883d514320454700815f1c2128661ea830b0e2228624b4c30b0e2243c41d3816b1c21227638883a721e237a21eac01d061a0c2c9128e74837f0c3452f8e79037e0f547308e4d1cb211d40438dd287ab39e40df83d51ca6392423a97551b9d0f560df830b0e2201fc1d3871121e238ec71f84751b9906fe73c86fd0df61c44182830b12d21b7c1ea83a3037e38e4bcc920f003e22724b4ce7b192239e452f874d0e261a8c3718dd31c9a5e8421c8c7d18ad0f5637e86a30dbe0f54155868e87ab32441858e75060a39ec011889509f239e472094c1245e11646ef8e4b12d20f547374e418616052c73649699cf60c1401184f9061a0c2c9cf8e6c87ab0aa473d8489060a1b7c73c871306160a4c1ea8ca91ca90f5601d80ef0116018c0118895039a0cfc38984ef1c8a48f40668793095e202c44484391c9e388472085eb04ce39441ea875512d13916380871105b2390472294c10ac20e9ca084e7b9cf2297c38986fd0d46394c73084390dbe13043464e798e220c2c1d38e7709020c2c38890f11c7d39de1858c911ceb1c441d390f11b9939ce38883a3037e38fa737c035004251b2736c7111cda0e9c8788e009cdb1c440af8165074e3842654c51f08713246186808494bf297c23c847b182724e46eb4a5f94be4a8c6098c7d1ca6121c6e74c7d80ae5e62609c50b2f5e11b42438dd094bf1a8c28586e30e9a1c4c1868c130872297c62bc4db0d120b02609ce53090e02146e74a5f8e9a1c4c21c805d09b6104c21f4a19874e43c4708816b1bd1276e16986ba93a31cac4e5c6c12e45268e4d19155230a09347a149a39346096c1278ef8934744d41338f1084cb5424ba6919684c7098c89e826f1de5098e13182651e35264e1e081e5077525fe52f813114310e661cc897f1cee0954739497f84b609b47e543999fb23f3c741426984d20e64b4a40e38d2e1c4490880e292eb444ca448ef092e704c40978a1e92e35d5417e49699652195457a491f923e43ec12d8eda92cb4224891910e923f099c1278edc91df1c2c34394a88e5341043948ea304a640f2475c12303411ca647582551d1d0bf617e891f11de1ca24aac10b25792536b41875d2d09252e1e58c129287313c64783c7199924c66488c57078e335a497ca9b150e2b6a48fc2fd04c2099c1278f0e8313))))) (q (q (q (ReplayFast.packedGroup 6 0xac0628dd9067e0cb4345862b0c721b240938f932d52048429b8f750bca3e4429d92390f323e2c412868920c23dfc236900b1f191a2e06382c50c8b00c41204365818e0b1401886ab05b20b4c1668f851efe3e041b2823f04824f2c34b869d2eee0f641484365818e0b14018823f05a63dfc34582d91f0a1aac1b180c7058a00c41b2864504810d8e89f900106c63e12800c32d018e00cc6ec82d905a23e547bf86410d0e5aa48194363a27e031c1b18351200144fe06382c5223f00c411f4faf88de15ac73542cfa4723dd2093c6392dcd031e7be82cf1efe0b547c2913f076e00cc0158025003a574c88f82d71f2a00c40628dd90d0e031c7c88f250a6a54ec2b781269e4b3ebc29b85e4818f3df41678f7f05ae3e543448f8b05aa3e1489f83b71eee0ea488f80251e4a3e3406580c70222166c8b587a9106a21c424d84990b9e1034a23854727ae3e2289fcf7d05923e04062802b058a447c16a8f85004a03ac1678f7f0062494c1849400a23f3df41678f7f05923e0416a8f8505ae3e5416280c51bb2447c1f883ed065a3de41fd86872d5a0d9cbab8f74a23f0b5c7ca85031f16141c7c4840d0a123e441678f7f05aa3e14065811107520edc7bb859b22d61ea441a849a9e4b0b5c7ca80c509fa3c92805d00b059e3df2865c2c5018a4ffc1a9929b1eee054c08885470ac23e2423790cb1f164d5440e87a322274d3c8b550cb86a60b148898f8107f6432a889c2cd058e24dc7ca50f783c239dc1a98f849f6303140a74ea783aa3ec207dc62f05ae096c11a87c5109203ea3c4c031018a3eec27491150c56019487287891efa080c7bf8f93011e0b4c3688ea68f13439401680c50f12023c0488f7f1f160b6c27f8f571fb11e2616b806509d244540f980c5103e4b3411d8343068a3e0c7c282df0f1143960e88f789e1b01940338f0d1ee94206129911ea0ff3bdc7c94ffd89c6143a40bc507018a0b847678f5680930b2407e81d103ea08d43de929d102e01247c884e722863b5c87240498a0e1564bc387dd08b23e2c7c3840700911e261fd83ee89830b849684207818a0b141668f571f0107ae12782551ef64cf47c040c5a10203141038f8d090e3e4a062c2071f1a03142718f8b09ce3e4483f8f8903d65e1c7c741eb840e3e3406284e71f2207ac87b8f74818b081c7c691152226130473580c5040e3e3488a8ffd1efa0734069808112723deca3a8f80818b081c7c6911520fe3e247fe8f7d01ce024404680c51f163ddc20c81e303ca3dd47c2800d0a8e1162260cf79098202347bb81e31fc913061038f8d222a444c7fe8f7d039a3e4c12d84c10f11445607f8f78a22718ac88991151cd53246648850ea22b41fc7c480e701a65db422d51138c5641fc7c48ffd1efa0734073911308b6274c2088f8b1f0e024401f913d0f19444e7fe84c11ef9439604891151efd41fe7fe8f7d21ca3dd40f48f8505aa081c7c68f7901fe41fc735846f09ca444c3b2913d84b63e4a899c46326f5444e7fe855f1ef943de0b18f78840f42047c9820721df03dc7bc4207a1de3ff47be825b039a081c7c4863108ea5d04260c2d521ee3e12103cffd1efa096c8898f9121de07346ec84c11f16024410390751f2a43dc7c29459259a44cc7ba85611ef2571c0ba8033275e3e0a899c2d5068a08e4119862b00264c4ca2951238eba174249bc6891efd130620c8ffd1efa096c07389d3247618ac2608f87007e120403d8773255a4ac47bf86050d12191a260c9d301ce034c26085270d2e181449b50ef9ffa3df412d80e701a6448c7ca91131f2213c42768f891f1643bc24089d31f0e13043608526a1df448c7ca80c322263e442788f8921de1dcc2768f8b083201ec01c803f1f0e130421d512389ea41ec7c881eb288943be9568ffd1efa43bc31592b11efe43cc0f58f9109da44563448f8aa1df43bc7c8911383d643ca87bc1e921e73f947bc50ef89da274c7c55041859a41027fed08121de3de40728dd9040e41d40ba8f951f060d5c1228ffd0c7e5dfa877cf7521cb034c0428fd8a1a70984857c0811ef54206735907f81a6021283acf8f1f9f05dc7bc42079f263de40ba81771f063e3c83d86ab01ca41d47be8fcf1eea0d5c11f82451ffa081c2b09562a0f713cc27a84ef1f123e44bc38f8aa0eb096c16b81cd1f9e3dd47bc80f7143211d424084871f123e1c9d08f8ca0c3152c22850418da60c02750c071004603aca1d82c505d20b7c7bf8f7d1f0207e475082350f8a22249b540fb89c213e47c6848701f6145281cc0fb0f1940d69128e6a9fbb080c7bf8547006a00b401382d31f2a3f749c08f910a963e2432090338a0e11827eec2c71fba3e02808c1e902a9402601190091f0a402c7bf89391cd65d341b183511eea05947c1500985960b64804500b858e0b4c804cf811f2a043427e931ca00711d412d8631265d40067ba97571ef13ffe08482dd27d53ff611f803102a109be77d826704de3dec7c18357251d1b5e272803d090e3bec3bd884901f61b5c28a4f6989c63da2024c0491f253feebb6920a9fef12047d5c45b08223e1a750c0230c6218bc7c493331f2939463698f928f2b3eac7bc41479f2a1b5427481010c560b1407485471ca23dd403281dd001a3df41718f7f1d42518a006c1dd00ca0d14006881f0f2a4b34009823a801b003400781469ca3) (ReplayFast.packedGroup 6 0x30c7c082dd1efa019c08e8f7705b63dfc0fc8229011a031c29d878b045a3e242648e5500ee39aa116c01501863e0416e8f7d023a3ddc16f8f8505b63dfc1d5811f078603a4019846124923e447c987550c5e3272065c11d1eee00540618f8105be3e1416d8f7f07560b747be81f9018e18ea061c01501d2048408f8033006237640618f7d01963e241b184610292090a065c11d1eee00540618f7d05d23e141718f7f07563b341168e6b023e0d6c1e182ef01963e0c1fa84031591032e08e8f77023e0484063803106ae032c121435b84da3e4a116c01501aa4e52061ced50452005408e8f77011a031c0618f9109ea3d747bc80671d9a1e443f38ed71efe0b941ad8f84818700cc11684e909e63e340618f88845b08a4116435b9ca2229a116cecd1d923e4a114c11d1cdd061e062802b9d423e4a00acf79002a3e240c38f95006600ac27a84e91f223e34061c56d241100ae08e8f77039e0d947be81871f2a3d741b28f7d00ce04747bb808d018e00ac01280c5045203ac076879110de00547c481871f2a030c7c286b91c963e4a00ac1871f2a10f40158025018a08a407580ed01863e141b28f7d00ce04747bb808d018e044431984f31ef2073c06687910c8a08e49ef822d0f4e21bc7c8833f002a114c35f85cb269e063a0c3c43d00560094062822901d603b40618f8506ca3df4033811d1eee0234090811f018e00cc6ec868b1f1616e41b3835b0e1e1a1c4778f7f067e05240fc93290f7a4b34962882f103e09fc0c3849886cf08a42dc86cd0d9e3764062811d023e04840618f850d163e2c21e802b004a03ac0768f77018e04441b383e707e20fbc1d483f324b63e0418087e10f4645ac7c8856f1e4916e66ec80c5023a047c09080c31f0a1a2c7c5862b276616e47c4468b8d0a1a241f3870e8b7310f40158025018a08a407580ed01863e141b28f7d023a3ddc063811109d616e47c88e6d0c8b023411c9741067e39e22dcc067011a076c11c80cd067e1e9c88944998c0a126c819840d1f1110f6015822906ca3df42b88f9287cf0d9ca54423b8eb61742114c23b01ae030c7c283651efa0474090911504523e3427d84f70b720f9c7bb91151f1a13dc7c584fb1f22166c27c8f950c923df488a8f8d09f23e243198b1c87cf44f473593971f0609647c9423b823a3ddc73684e106ca3df4033811d1eee023406387910f2621bc41a823b1f2a0f9c27f84f71f123e349e08f9287cf04747bb808d018e13841b28f7d00ce1e4c41a823b1f163e54270808d018e019c3c98835103e4b043c8886f11ce0f9c2cd8f910a0a13ec7c48f8d0c66103435c844d0a1a125a1f3c4e10066007424d8499081612bc21e8f868477138428385090a063e247c883e71f15030e1b28f7d00ce04747bb808d018e076406182290476138428385090a061e4c7c48f911f1620d41f3c59b114108ee0618229023a3ddc0ec83651efa0234090811f018e00ac0628dd9047618ac9d98f891f2615c43228f7f07ce1a247c88f8b09e2166c76c4645818e07e41d592b10c871ef431dd2c504fd15c6062825504b63e047ab8e6a87cf1a1c344870f07ce15c211dc02b004a031407580c3045204747bb83651efa048408f803306b608ec3218f8a847700cc061823b06823e24114811d1eee023406381d906ca3df4033811f024200ac01280c501d60d6c3c98835081a019c0628dd9093616642b8870f0d0e18ea2b8c56f0bc908ee0618229023a3ddc04680c703b20d947be80670066047c090802b004a0314075835b0f2620d411d87a7022237647c886451f16166c8b583ab1efe1a1c387849b081a3e242b890328c8b3ddc321c0670d1218ee9538f7e86b737641ad8f9109e213b47c48f8b081340cc3428b3a86b70d047c484e51f1a149436643418ada40ca11dc0c3045204747bb81d906ca3df4033808d0242047c06380331bb203341a08f91047613942718f891f1615b49d99742847700cc08f8121018604747bb81d9011a031c1b28f7d00ce08a4066802b004a031427080eb06823e443f287c11f1a4cdc0858f791f0239ac1fb825306021b3c11d8f8909d63e2c366862b256224da11dcdd904750d066ec84f11f1208ee9d9937c8453009401580c501da445407584fd1f19030e08e8f7703b20d947be80c7004a00ac0628f95045203b488a80eb1f1a13e427d8f891f2218cc3aa80c3111a5ce2061d1151f1a13ec7c884f71f16166c061878e84533e5408e8f7703b20d947be8067011a031c1b4853b019a207c43592c10452151c11d8f890812517c7c393931f6a39aa11dc547023a3ddc0ec80330ada3e443aa94df27523e32114c11d1eee023406381d906ca3df4033853b0f2221bc1148f911eba1d54063973884530d947be8067023a3ddc04680c703b214ec3c8929d00664e9c7c4863304523e0c1a0913721be3b5412b8f7b1f024cf47354229a9260d947be863300ce04747bb808d018e07643c8929d0242047c00e8dd9067e0d6c7de823b04721c3c7bf81f51daa3dec7c085ff0452514229dc11f023a13d427984ef1f223e247c592492e850da606283690e621ccc0a943698242047c6ec86050e1d0d96090811f1bb2447c1b4870f0c0a19121b1c63b0c861c3a065cdd9024e3e54279862b011a3e4c23a8e770ed1031e1628031018e08fc1b28f9506c63e2406380cb0222)) (q (ReplayFast.packedGroup 6 0x229c008840d1f0e3e144398f8b00a23f747eb420780923e247c9810b1f1a04247c080d701aa008c2b8856a83d701247c48f93004607ac7be820701aa035c084810b0ae23e042b58f8c840f01247c48f9303d63df4318807d1f2a008c7bc806b018a081c11a8f8102420b8429d8f8d01d63e2c272846d0a1210347c8844d243222b211acf7d009201f47ca8f93004601ac0628255046a03ac27e843d1f1908d67c9825500923e24318807d1f2a3de417382ed1efe3e149589241114d081e0248f891f2607ac7be8631040a3e0436c80ca840b01247c4807d1f2a3e4c011806b018a048429d8f8d1f164454272846d081a1134960884307ae143a0f5c07d1f2a3de4175973128d25a6ca308ff51efe007c7bd9225011e01247c480691f2603b4084810b1f023e34163829504c21394963404980fa3e540f58049040e3df4102969a840f3e4c03e8f95102e3e040f5810b1f1a1b642608f7b04c23de410388470fce229c7c28843259a3b3416481f506023f2c119420780923e4c03e8f95102e3e040f5810b1f1a1b647668507040e116a0f9cfb31ee901267c9807d1f2a205c7c081eb02163e3436c8ecd004601ac00a862b0c823df4164825500921f8c3f492cd109208d40f981f51ef6013c01b8207882210647c38f8b08f2374a024c2071efe01f47ca88171f023e4c3208f7d04aa0b2431581eb02163e3436c8ecd1ef20da417f8f7505260d047bd80490f290d0602792f2840f01f47ca88171f023e4c3208f7d04aa0b2431581eb02163e3436c8ecd25624b343f18ef509823dea0f5c07d1f2a205c7c085071f26008c7bc806b018a03ac16282eb05ce0bb47be8f7f1f0a09540fc81eb0c5608d496687e3226242ba0f5cf7900fa3e541768f8503a60b9c7bf808f102e3e047c982eb1efa095403382c51d9a07ac7c686d9114e1f8c3ef92cd10e64ca427184e7068a3e2c7c88f7508320d0203ecf9300fa18b47c4862f1efa18ac10380d5040a0902103cf9300fa18ac3168f890c5e3df49129423037d07ae0858ffa80fb01f4065d7551f1901f60658f9300fa035c27c84ff1f1a3e2c1038f8103d64cf40438f8709ae511caf585d508f233e20f5c6ab00fa3e4c27c8f8d0da2081c7c083f903d6508c7be43f98a0a13e41fc8b2b2b8a17c21fcc4ff1f1613e47c680d71f264cf404385d509ae511caf58afc840f01f427f8f8b01223de42828f9103aa13e47c68f930da2445427080d70d560bbc16686e9040e23d428983d7810e511a103c0d721a63e4a03ecf93004601ac00a807d040e3e0412a82611efa3dec02781fb006e104420e9752840f01f47c98023018a042498e8e551ef901f67c98023018a0f5c7be807d1f02042498e407d87ae3df403e8f79040e3e441fc8f8503a60fdcbaa8f8d09d23e4c36982ef0d563e3437488f711ea4a5a1fccf930da60bbc35580231ef20ba499a823f1f1a1ba47fa83511e1a13a41fc42079f261b4c1778023040e1aac7bc806b018a13d40ea849b1f0a0ba4075823f02160d447868f8d0dd20fe67c188f707f24a5a24dc4f50eaa229c35e882d0fbd0f5e7c98023040e3de41eb8f9103aa13bc7c285b91f023b34369849b114d16e61eb8f9109de3e143aa8f930046081c03580c502124c8c7bf92b10f8a2224b9c44ef89ea3e4c0118f79018a3b447c082df1ead0f5e7c98023040e3de406283d70192074c0e78f851eee392c76343d79f26008c10383d71f023b34369849b06d23dd4764907b0f29126e0338f93004601ac00a87e30fbe4b349ee823527ce3e2c0f98f7b0832013c01b43d79f26008c103806b018a04249918f571efe0b7c9588f850f82202c43583d7068a08b47ba43d7a5621f0440587bd105e042400a80c509de16e4458849b07ad16e695887bd258a07e41e4827e89df005406287bf07a2126e7bb83a907d616642d68f8b09de3bb424d43699d9a3de400a8301114e0fe41b48f848ad70b24272846d0c623bdc42192c1259a4dc229dc50305c23d5a264c0151f611306027808289331394231934a88a713942b5907e887b3e247be82c9222a138473e8f950a123e447d789af0abe5d02101cf810db23b3412081fb04063dec7bf826104f510260ef81e11fd50fd69ce807a87cf00540628f791f860f360ba8f8306ae3f921e1c1d31ef10da694d8f82800f0b2400a80c50eee4b340039445067e05321b3c14f029a155c2b196a286cb43bc735422d802a03140a7814d0a8e15b419f8f910eaa455c44f88b1075216641f58f768453031403797171efe1de43f38773105a018c01180eb263a0bac1748f811f2a3e14766826d0da613bc9ee9041079a276a090c10d0981032e7c48f93127222147c040c78abe4f7cb9f845281871664b1c4015803a00540418e6a802b0054879400784a642040038232805700ac7ca400384b6000c11c40778a0a13fc7c8859b1f15005606381110066376408e811f02423ddc0468015045201dc7ca82e105da0b9c1758f811f0a3dfc7be8ecd0756019c1b480c31f120d047c884091f1645ac27692a88187005403b8f9505d63df406182e71efe07e4063801d01aa0b847c080cb0abe08d2065c2532069030e00a80771f2a0bac7be811d1eee0bb47c282e71efe0eac0fc80c70c8501de00a80c31f020b6c16e8f7f1efa032c3de80770c564ac472a913d1cd501de06587bd002a) (ReplayFast.packedGroup 6 0x4e966800d1f1a032c0648f890006080c7be8ecd0a0e13fc7ca8f8b0daa0244009845d0c563aea009c0491cd6018c0018ecd0196080c7be82c901923e2427f8f8b01221e2c3d182530a0a3e44a2e87df001a3e342838f950daa0c041f980e903f23dfc0628547040e3e141f79401067e0ea41db82331eee004c03b818e840f000c1018f7d05923b340248e6b00c6032c0648f8909fe3e2c048879310e214147c885071f2a1d542e941f9801a3e3406580c91f12000c1018f7d0592012473582531d9a018c062808f03f23b5ca31881f0c561f444378777030e3e1c208937d08b63e5407486d5252e09fc35d83f307924d447c24187807e11ec77d400d819603247c480710006080c7be82c9009239ac1298ecd00c6031427c800d1f26008c07582e71efe023c0c3881f1dae1ddc31593cd241e3e1a0c3c00d01923e2403884f9018a3e4c01180eb05da3e140f081d91f223a047bb400d9f2600347c580911f2a03247c484f90196000c1018f7d0592012473582531d9a018c06286d30c5e3a847c2818709b24f7411c83cb0fbe41020c3c3c31f0900360648f8913a618ac10180c91f12000c7ca81871f0a032c7be82c9009239ac1298ecd245e151c0068f750ac215b47c78f9103c23e4c2448a18830f03247c484f901960124735800304063df41298186819701f40648f8900e20124735800304063df41298015018a37640a6814f067e15a42b0856d1f1e3e4427384f509da3e347ca8f8b1f263b3c20c92b509120b9c7bf9329255a1dcc84093cd00723e1cb4f94eb241d032600a80c50196032410340cb809239ac0018ecd04063df416482530abe032c7c9420780fa4ddc03e806d045213ac2788f8b040e3e42114c00304063df416480491cd6094c76680c6840f081c7c680491cd6031495a8f510006080c7be82c9009239ac1298ecd2a223e547c982e70c623dfc95887c5255a20943b9844f00124202103c00304063df416480491cd6094c766846f09ca157c3b2420384060b8c7bf82eb1f2a000c76680491cd63e4c13686d3040e09ec7bd42078006080c1758f951f261b4c0248e6b04da0ba47c2806f002a07ec103971f1f0e4f343bc87e71da5081e0fd8003009239ac10182e305d60b1407480db00de00547c58229279a3e1c02e8037082e1a52101c06f0006012473580c504063e3495a8f8b046a3e241ad8206846b080c7c6806f018a13e411a420784063e3403780c5040e3e4427d82359d9e03aa103c0491cd63ed41018f8d00de3e4c0018ecd009239ac062802301d613f47ca862d0da60b3473d92350fce21d410390410cf60e6c7c1420380de000c17780c51f26008c0758203009239ac7c9848700061b64136850b05de08d47c486410dd22bc211ac62b09c201247358487000622147ca85031f164c3c96088431ded000e7c080031f2508b67c283451f75081e87b81df1ee9076e01f847b0ee903ee2378efa8007012473582050006008c062862f0c623e547c482e12591000e001806d00fb3dd40248fd880070124735800304b6099c7be8f7b251e00161e68f78800700147ca8023009239ac06280fb03b63df432482d700fa4c8c0758f7f06ca0b7c04792b11f0a1f04966880b10d6081c1168f75288a07741a2907b0005081e0248e6b090212247c38f8f0fba41eca2c8f9083b703ec0028f950046012473580c5263a13841038f89113608d47c684f709f640247c58f9104d64a3c7bd90ef03b509ae0248e6b012211d420490ef0ed108d60248e6b08ea008c00a8dd9222a076c7bd928f03f61ccc7908f87093200fc412877b1df5081e27082dd00460054062889508aa3e341038039246608f43c44207809239ac16e8023018a22547c684870da244541fa40fb809239ac07d820587ce3df20f5d2830481076e0248e6b007a4f447c584f70dae3e3207dc0051f2a012473580c505ae01f49918f7f06ca4ac4956877301f63e2427980ca81f701247358ff7009239ac03d803f1f5501f616b8023009239ac06280e909c201f40658f89112a141427f8f8d1f223e2c36884871d0603ec0ed81e103f23ddc7c28f7f076e51440fa8f7a819711d43b2407d80920d92002c023009239ac062812105c23e34075911509c2141c2818f891f164c3c411929d000a032c9e8803d1ef6519c03e8f7c81970124735825b04ce3df4a338f7a800b031401181211f1a012473585031f16141c7c4930f104a1dec411929d0a123e442708487222a01f47be863f000a09bc8794005809239ac00a8dd9000a00fc01e8f871ef64a3c0fd8f21067e0d84167407d809239ac00a80c520060cfc7e18f78809307ac3158207009208147c040498196081c0f5862b00923e2403e8f951f26008c03580c509ca11b436c823505d603ac28184531f16210c2068820840f07ac31580491f1201f47ca8f93004601ac00a8dd901aa04240858f811f1a139423682071efa18fc17f826104d63dec7c1804f12ee07ec1a68037024e3c84203841f1f0e11347c592c11e1d0bfe0f5807d1f2a081c7be863f0c723e4c0848f8102163e3436c80491f1211b4272862b1ef203146ec82ff1eea3bdc421884725821f9c22888a70a8e3f8c7c242ff840e3df47c981091f02042c7c686d900923e2423684e501da07ac31580691ef201ac00a81d11dee210c423883f25821f9c226849908a2))) (q (q (ReplayFast.packedGroup 6 0x50f400f952f136508de10685c3038e072c3a5811703da0bb428485d707d60edc29d937e841b09ec27782ed03da170c0e380cb0396045c0948183012a0f1428486ab0b8e11341f892d503360ed42f2820d0ea21cc434d82370e1e14a42a990dd0bea0434292840500fa1a6420b856b0eb6348c6bb8d4f0baa36822b5c1290eb6510c3af8dab1a5a356c2b58d80882f04a42b88613082e510c2dc8d090cd635f22dcc5b90a86212c93287590b3a369a309cd4b1a3e35cc6ce85d588525a0220bc4170b735874684842b1a65105e1bb8129082e2dd4a6c8be4882f04a42dc8b6b19fa105c2c78fc68b73150c428884b10fa22cc10186ed0ead15c66d48d2b1ab236d46bf856b8b3a10ac933444d84f613bc0f685c3038e032c0e58117012a14241ec8125041a1d4439982370e1e0d741a59631080a0424b8186992932089c226856b04b215a22b5c24b0ad32cc42afc75916651136113844d04960fb2226c22704b20fb63af827d8eb62cd213dc5c3038e032c0f682ed0a1258a4a4c83f12886066c2f2423d8bca066c1f840cb8b86072c85880ca841b50ac9b740cb85da07b42e181c707da066c28481cb076e065c04a80cb26de4fa4a1586970dfa04eca1e96272e8e1a4caab805f80be12b2065c4ef265614240f682ed0b86071c1f6819b0bca1cd40e5819706520254106874b046e032c3874237a9864f0c02686db0dba043a065c5c305da07b40e3809526560fb40cd8197076e072c28485e509de0834194874b286a1a6c07683a90356154c2b385f5266a0434b138699047a00dc01c8059046e0d4406542378c560cfc2af823704fa09ec0af81631e4d09ee13d83e7222109f613e844d261a0a5c79990fe889b3bcc0af90fa84fb0a640fb80a10f0a09f211bc44d01421e043be92cd259e08dc986944104f908de8468eaf046e42722afc5690abe3e6c7cc8f9f11263e722b4c27b07ce3ee22afc15f02c639fa11ec23d287a51ca106c2ed03da170c0e383ed03364cac28481cb076e065c19480950c0a1a4c29d851909be016c7eb823d287a083229dd557095913be838938089b31b743a844c9825a04c451d449b8bf21c9437c445586425352229c7131bf65b72024c5ff00ee1a943148fa700aa0abc02443f58ca652521f3c3e707ea2bf2227c05b2aae10fa226c09b1bba423414d90a6887b026c14b8fd0886f4eb422c441f806200d4af28437087d105ea1e8139022e498a204cbc707f32f042178bc287eb51941f3842915d90f9e572946487af25fc097812d17c50f36099951687870f1c1e78cb2872713dc256436989da50fa1b2c1c700a607121adc11703450d1602980ba868352646704301a75a117217fcaf50cda348a171cc171845098e17186510cb62bb212cc9a304b2098a171caef0cce2c8a12bc6550cc62c92125c9a304c6095c1258f0885af176c0ca42cf8d3652c2160c03505220b9c4fe42058432081419e427f8c1a01da13dc27b04fe3b84126910a84ff097c1248edc84f743fc76d825321f509be3518e3a84d71a7414482c0817302e439f42398d4247f211ad13b04b63c1a119cbf5154a2cfc7fc8bf6823b53444ce83d9023a51a41ba422d8d8242e2114c6a306161baa103c6c526f1080e21786128173080c38b86f10dda02e46d08bfd164219b410c839313710816471861681731c5c5fe82290e2e1c7462f87191b4a17f4590871313861c6c6c489bf0e2a081468d867700f21d7c6d495e70d3e417405c82071e8508a638b87191b4a17f438d96771b11080e38b82030e321b046d24207869a08f4b548f20840b1c5c1c98b2084071c5c99c41f983f204bc0988a1a83f329840968be483e707cc52d812d17bd07ce09781311429075e43681d7210e059477741d782ea058476041878e26509a0bccca308f63d8a0b4c60b2be5051e35186a90a4d032e0bc8168819304cca408544818f0a7497f8334818b0c7cacb40b980fe4cf4375407d8d3a0a243494077894a4e62024c0b9020e4942015c70b0e060db200ac1391dc5004e08b9718801f03fc9d2400d8d9a140c3494007893e001634d93ca800701f40248e6b040a0124735913d000600147bc810d1f1a13242a380491cd605dc7c785610aba3e247c884e503aa001c0ba82d51f06432c7c24005899200147c485611f1e01247e78e6a800b01247358f81000a3df42648547001a3e442ae9074801b0b240248e6b04a613c44d78007800603b40634005809239ac00a80c5000a0532001c015018a03247c4800f000614147c881df1eea053c00780c91f12000c2828f9103be001c7ba4003801e000c8728f74800713240098f85001e032c0648f8900e20124735800304063df412980c5000e3dd40eb81df1eee3e4404a93810055001e0068f8d019603247c482031efa000c0248e6b0ac23e3c2428007108641fa009c00f01923e240ee81e103e5003e0068f8d019603247c480710006080c7be82c9009239ac1298ecd002a03140fc8f7f00263e1c01f847b030e1e343b98091001e4ab47c5823309fe0cfca1d822c802707e47bf8097001a3e3406580c91f1201c400182031efa0b240248e6b1d9a018c06284110026207c0488f8b09fe50ec0758f8505ce3e5403b8147245d01de1018f7d1eba20da009c1f91efe025c0068f8d01923e240388003018a004c22d943b01d611647c282e7028d) (ReplayFast.packedGroup 6 0x9e61db81a483ef010c14c81f701421e1413c4797964e0e545534521822a053a1cccfdf029d04de7618175211103860b281611de1031634e868e80c3057c0ab8dc2804b16440978a46803300941bb8018804f027c153402580c20094b10898e804b009c00cc025003204ec3cb402780c2009c1cf944312f6568449980c5123103462c2924c80df1c4cbb1406d8b7650aa035c24d213d009e03580d101c223f4036831100de009c17e80190449037e48f91091de20934887406d80da037c07786a3219a0e6447e8025003204dc45d89aa873314840f7806d01be03bc35190cd2af5037e03686a311fa0184290806f00d6006401382fd279e25d40f790cd119101c64ba81b3073101b6030898b130201bc03588fd01c2034418c80710a4201b417d83a712ea037c7f3498180c21a9c4c088fd004e01bc03580e101a20c6417e90c100c2148467682fb131533b603580e111fa034418c806f0e5201846768669131533b6036806b1e6a056485649db8226276a62bc5990959276e2cc818a932b02f40e148fd91fa1d74290498790f21fb4bd5891287031a9caa4434398ae3ce2038c07113b61482038c8d900e1037e01280192a9204da038c52101c2037c1f7807100de0184499899507960d0c3a2872b130e0e046764ddd98ae3adc0b08ee6868701bc03690bb0686462a44dc25f1e2d082638783b904112236446889b1b5e19bc692489b8cc6195c690488d95e62c9c32a8b2c8c4b18947b794c723dd200e38587070e1a192cafc889a8c4b52fc4468f668c071c0c31241fb8486180c0fd8622836306c44014d298e961b8a204c40917c210a45ea41b1836206cc0d68fa28ce319c4b3094f71a3e19dc59246718ce234a485b8b308ce319c4a7b866915e50a5614a8fc4887710fc21d86a5291d24ee233893a9bb3479c8f8846323e91be637c81331161366eb3c8cd50b02332a6b9c7591a2d359e04580911f5916a62d485012d6535965c782f519e1114627984509a931cd42bc91170e1a201a699c2f505f62e32403d5f329991e8e3ad8db283b3076487a83ab100e1e8c0c64cc38a5e330a698c7590ebe3562681d6390be533f63ae8d9899f72cc454a82f915c1328e672965519dd32762dd941a89a313449ea4c8d80fa140c9fa4c238a4a1b9a5fbc69d0c1a0a1c3474bf585124c6a5f3c84727a64ee2481c09712052ef60469302946b07941da88ea936733ec698842d1a9124de4d9893714692eae940873e97533c041ba43438686430a59dd5a5155e2c8e10a821916892a0e541875b14fd2c760f483ff25492bf604782c7103d2bc619e8ae5a5ca09d2530c5c10a3e1bac26d81051461291e217956f040528ee383870b0c8d28c626d8ebd09a9286e099852b085e205250cc6550bf25dba002c4a50009268e3a1857f13461d124d7c94b190903d607a89ae93cb140c25649db8eba1d844f249c394ca163452a497392e629940968be8937f53945de49b9975628d40998c8e936728c449bc937148e0f3c51149af8966138c91e49a386ee25fea409272928b366c097812d17cd24de1e483c7145d241e80d970d211123de15d946905f9229e4538bb707222b6a47acc8d146604cc5d448ef83064b4a168c2d505a245a2458d0730675229e1cb838d154d228608f90108a9b14bc2e5854c84af196c12b411d865a0472449c4f120c10f5607f83d4911b11b44a2488589d24cc2437c6972e41202e129880a89d713ac744486d89623da23e0c4870f811efe37e87be908f139489942ab8556577241ec2af24ed18262dd97bc85171824145483786165cda303c7310c0d20d635196ba90671a649c8482d8d2e5dca0d4c1e30351208e0359704904314c4a3d48178e42495a405c2ef28b51fa60ae96b68fcf1a5cb6f47e58c7e35923f0c66b2ac11f7e91794c109b51f4634686930a0e20f21b1c4ff13a648bc2aa83632bbd1f1602c927a82d301b404b81fd022a016401b925303d20ecc9508169029d1f0601e82671df505e60bc8ca308e611ac2328f5882f305e43e0847f08ee3d823e0d1d9090a3d520bcc17923b51efe381870b06011e66174824484b31a8c18582592d751e56bb7842b2c051e46395954128f2523c17589768f1f0c9c4da478d8b86241c1ff459d8a5a49cc2ce87898252584a3c0d2610aa11dd621795650ed3435c42847658b8259f20bcc17923d51be609985448dbb27d432e8a508db704cc0da46d7887210fc02b9228871f36a40c28a8087070e3c5dd8c0d07062e821c7c6d718520e3c63546d786f20dfc67746bf90663cda35ed121217a057c7a2437386e60532345cccd0266291a0cac5e3032919461098215180119162c88d668c871a4c34682e785ce1b3231fc5930b161644681463b80b610fa31cd3db260118bebe193ac8c5b016c925813a8c270c8419d45d5ab3a4cfa2dcc2192b3a244a0f5c36f06e20ba40f54571a21a42840af8f108ad717e4101453b8d3218a2277c7c704e511362728510882f086c43c87ed2f56185213dc0770e125cd212cc22704561a8c97b424ba6864d9211bc259049508362ae96ce8197142417681ed0b86071c04a80cb0396045c13d84ef041a496c9f49747021d0836106827b05da07b42e181c70396025411b87130e96146422784de846f08343a5827b09de0bb42e181c70196072c08b8509046e58e42d6937f0276)) (q (ReplayFast.packedGroup 6 0x1a847c147e18fc222322a6c5951939107e390854c805b00b420f45d389ce174a83dc0ff20f541d607f907491870df4461427983ca09e23c2c51f0f093b8606b8ee09f9f18047e74d67811a359a450c35f11410d8e20c83629df7024c77d443d85de10f220fc01f083d3d2e07e8f4a801f075400745d383aa174a777d5d51ddd41fe34e97b6a0f71394b9d507583aa07c2839c6992d493b8606e8ee09daf575476b5061a3a23d4c23491ca8883016c220505d82b24342661ccc31981412e2e193c9022e071a820c3cf174d40d616f95daa067066ca18431b85660c6a808c58b0b22358a805c14102fd3e9618f8ffa98370c7c60d4a3b8e1a1c1c9388a3a984f06742db85b50e1a3f4a2dbc19d0b6d306660c8c2690071c0440148e5aece3e9447290d4a01316446bb500383da07a42bd50018de618627d7cfaf05793fee09990d8936710a44d94ff78dc259c27fad6390be10e3e1c78ca088e311c47a4409d813a52d47aa84791ec13fae09c80029fcf10a41e64fe5813e04cc0014fe38eba345a7efc3a5293d3f763518993057a0afc38090cf2af13f663ae8ce49faf04547804fcf886a5f027e1d4691f853ece05984da80b3015402c81ca9f4717f4a3c84112b9114d629a8fb29e431ce4aae42ff9f463f3c33986611e420bfc34c8fa31f9e19ccbd882ff291e17f41078fa31f9e0e7439c955d0c42108c2c895fa9f9f3e8c2afc75f0abd3f2e0728fc781a60c527e1c24105ba0af27dec73921e13ec62dd85db0be13e8e17f8fbd1f460bfc82e85fd1f62104436094aa9f7b1c4c11c4fbb8a4a14749cf4fb9a8d25a6c3474863ad9e218a7dac6c3253d3c76120969b1e393ece39a96f09f631a7ca5293750c453ebeabc82be9f5b3cfc825816b22393eae26093930c513e9e291851b01d53e8e3ac96d72d39357e2c585911abd36c63b0950a99db16ec3a84a47948e2ca43308db0948f194c3368b2e832b14c40ca47e18fc233b43f08a469f3f1c242d84f9d94f22e2404f8d4e8f2f56fc55242ff8eb20bfa1f2c739073a1e5a1f1c3e307ca03aa7cdc74b0dd53e663ac876115c529863508a609f2b42d40af8f3c86df0ca41b783bc9f1b192432385052dfd3e1e15e8f87057d0bfe17f86771f193e4e07792a49f1b19ac5944f7b8d4249aa322c58b0c893d760f680ea9e431d646dd4ca3919219943b08ca29cdb3dec96e4bab87b20ffa50dc75f0ec23392464c75f25d922ce2ec84a90b61221eb67837490c704544804757822a0dc2327c3e101d5126e2998f20864f31c45d58c391f1a34b46908c8314a60c9c1e78d0b10c634645e688c909363d7419d87eb0ffa4b4c9b0818304ee3fa413d91971435126e5e6837d10c634642dd86a30ea21bf437d86ff179a0c9c1e787232e5a1fac3fa88b30fee1ff41a392d3045e060c7f485b31a2a171c295849b0eae3494355864e90c70c9c39181850a5a4b4c4008805110e218c2fc93e11cda34927c6cf8d18e23e461d28c1e9f1f14b4b0f92dc9f1b2eacb1f4f798d424c62642c3c527ed2eae7bc8baa983f170c20283ff293e259c0f681e51fb6547c0e3836527f12eae60f87590e3a32146918d0d0b222bd43368bcf04322eaa7c5c7591f1515d62bd857508ae274a7c5c76119653e26ba696d898e35134b214c1f8eb230ea4d7c7591a451e36838878d2ccd160e2c18a4a878f1b2436580ea87870f1c60f83c7078631c24a5c6c9260e13fc9e543c7935e0f1c4a58c3a8c9f193c9e54f8780aa08aa7c2c14504da05fa7c1c30f24dd3e06ad88aec9eff0c7c1fa4a47948e34727bed0eb0b413dee0c295f09ef30e241ce8ab4934f015c4d34f77842608545e34f7591fa1a527b4c39117293d8e1d284049ebb2f3410d8b669ea34a8c9e44f4583ca39e47ed84cf13d13cd60f281c49e6708c481e458394a6160c5264f278b2e398a481c105017d006600c89029a9300646a448078032201a3e2c0190f891f4600c87d08f1b00643c6424b8032092a20fc019083d3c9600c94c29e430064b1644538032114a787c01924b9081e00c82069e1b006495a4f0780325c7a090c01902413bee00c97be9deb0064bdd4ef380325e92615c01918553bbe00c95d69ddb00649fe4ee3803254ea770c0192f2d3b6600c96e89daf0064af04ed580325c0a769c0192dc1208600c88209da300647eb4ecf80324e1228cc0190a313b3600c96629d930064b4f4ec7803258c2760c0192ba53af600c93229d770064a1d499980322662757c01926413a8600c93809d13006499b4e838032496a740c019245903ae00c80ea806f006401b4e7f8b8650aa73ed50d071a538a1b7d6cf06dd29262178a488c9f48bc3274a1b99fe34546928a530e4a17e450d435386a65cba73dd3b70b6939e6bac8fda9cef5054b2f4e6f8d524d5a458c52d026222c4ad94e6d892620b2735c27724e9395630296f69ca315fc2fa4e4b8b8a508271dc68d0dfa4332676c66d0ca62bba523c66115d90ebe1e283ae93c700c4b0449aba3d247842cd90f8931f0064b9a819f2812129434b83b704961a449c08523015a53b24c5c2892b7601f24c0c0c113c6015429d497b92f60edcb9a497b8d36129403b86910c0a4dba4bad409295e1c242de84a500ee5d842da49339a1658d4690491f91fa1c3a48cc331026923f600c934291935e6c68548bb8b7a4d023c2c6a12441) (q (ReplayFast.packedGroup 6 0x21fc4298591085e1bbc73b5009a9f621743ac8c0505fe33ee6bb900923d52176a7d885d236633ea339cdb50ce62ca28d9c7390c0a46ca905c219168133ee67d94fb0e720e943ac8b29155e56948aa51dd91c652b267dc7590e72482c3ac94fb0e7230146328b8923ba15fc1d2878d19f5482e591920a9f93027c7e45249885e10ac6864f9d803e3c127bfc42f0c352176a7d875910ba2ca45978ac7155e56947bf485d8e720e9442e4cfb980a2e2453c8f9d025a084c81097831f8921761ff840512721e6411b459d84323dfa119c85d109a21e43ac8cfb0b3a08cc6d08417170149162c6955ca48338ac717824d1bad48e604a80990b69240e481929925f9442e389910a83d705240f548878652221c1de50d3a1a617d27dac5ff0d321a4c7da9714999b1d6466652378e725564a8a91f52a6d48d639a90ee9f53170c7d452338b2e599a8f5c13123d5154e2f885530be948b624d80370e1a115c2be521da90a3c041b5521987b2100290bc7390ebe546caae81f923d5483e3ad8aaea4170e948aa51f5826647ae80695450e7d47a6185883525460bf28f3c6a7291d478e099961f2e59478608482c2a3bb1c7492295b0a3b72f3c2868bda9cf7129416785bd00fa190c28480e71cf53b8e3988ee2a3a712941678643126213f451851c58eb216448e24d3381ca34ca8e5d4692bdd47262c985911a19471eb6a92ee87370e6cb4851c58ebe35fa012c0250b221bb473b51bb8eb255742c8919c9cab1a5c72a51b39f1219c28cec75f1afe39dc6984f198eb20e261ce8389158d094611b921d04a108d611a8267049e3c6267dcd7b1aee33ec58751938ebe32828c8c5c72611199633686651665463e3ae8b348ee31dc439f4cfb9ff22de2677ccef19f5463661180ea93c7278c94149698d3a25a28a7d2a3267a0afa797d2990be90ab615684009e2b10cc78a82491e5d34ce069913e99df34cc6778d33229d45ce24f80eaa2d710d4bba5151ae9a428a18dc055063523ee35188faa29f0bdc5ae43b187624f8413b84cd89264da2182c6a301aa0c141728faf057e1334373514b8a5a59728a3d72f27ed07ee34c81faa28b573c7ab5143a212426c0af8f08a27f0c54200513d8ec636d289cc519245131ce9368950926731cc4994fef9fde524289bc52d20f944ce83f805304d544c60ab8eb681f700f407d512f82be3f8288ec7590ec24472877d0ef07794486103868ea22f445c48a511f806e12ac125511d8b22333288bc7092de506d60f781b4a0fb10bcaa7820285af0b5c07550618776264c1f75011a02259fa4e9c9d3241a1a327eccf53239611ec8e94ee5a8a6097437149b3936641826b8c081267a3b92524ca4b1492293a4d9c9b31e8e11d48e349b38902119c7a4465f98e635c432f89b29dcb14943754dd98ec632ca63ac481090e472260bc0e92abd0b0630582c1094524c606a80d70d990b8e49882e3079e305c63a4ceb99d61d746de4d718cbe19ac6b8493b8eb232c2232c93b2b7a11948f2846b23bd24ee6ec893b23c611b48ed446588ee11948f74eb59ea6474c23791d098e73ad47728d74982b1d746db49438eb63f621e4c94318e60f241e58c149dcb10a42168d4c9d6b10ac2168d349a571a6c91048fd8ec61d7469546bf8d7e23f40ba81611d6923f683e81651dc92086a2888fc8947128c9cc45e189521782253c195094e208257dc07915f52716251936892d327144b4511583da0fc2889c457100544462fa85ef021a4e3c27d8526a0bb41ac82e8f70a2171a6486650f3a1ae4a1a483c90721e543fe2ef85dd1d0506c60d88e709fe744bc237912c920f241c0b58ff2a1ab223c9ad8f5ba1fe3d6c244847d09063d62828d4c92976538486a49698c0a126a038c0710e51126e8a2849b006d227644e896920a143fe7ad90ff08fe11dc7b750ff9ebe12148f250fbacf6163c5bb50f9806610fa762d1291d8a3d7a7a2c1ed1e893dae1c4839d156d3d6e7ad8f6b08f211ec7b84f6b9ed612048fa50f7935e348287ac5e50be13e26360882d1f12465a72ac6c11ca923963ac8b28836306c412688e4a1e73a8cb858ec29eeb5d647ba50efad9e0daa253c4a701d5437686e8f10a1d74a2ca3383fc8c4b0b7c18a417b8c4a30ea0b3c17b2302059c850417b82f605948514f758a4e13f478680dd1ee943968c8918d08c6464a86fc55f04fb09f459850dda2f611bc8bf400d801a1a3a47ec8fd242a0034305923291fb1a3c348809911f93d6e8f391e3090e3d6a782d2e72ee2100244dc89b292e3c141299150913745cc44d9138a1b3057c8504af395ea1d645794137a26a3f3414c916881c3038409b50d78ebe1d645c746258eb630da04ec09d0c494356a5d94caa1a713ec2f750d1821a4ed2865c5050be1430e3ad8d5aa16342c4861848708f23ce2861cf4308f646ca860cd971b4e172c6df50bd80f205fa85dcab9028a2c0a85bc50d0f2918c68dd91870c624712858d1bf1e7a12048d850af8f8e09d27e3c40507fe259c16f8fc6a15b143403c8429025e1244b898544a14f084c55e509f8de6150a479c6a3012e23ca47dc8fb1d5e5e240754cc3aca6330a657ccaf0eb632ca84ec2192b3d423619a86f10e7d42269519087a1ce072a543ca87125e085459c50818eb232fa7c1c12f0262284a4cac15327065ccc0698994832305440c88152911b) (ReplayFast.packedGroup 6 0x4db2611c32d2ddd0f861f083fe97a310b45e84c1b90f2581a586cb0d19a91f7e19493f089bb48bc3ef84dc97ef4924b084ba58d424484103828d22e61a325a8c10d01d6147418a4acfab360454b584a878c1e2a1a530c9730eb607e216bc5c3290e1d4437f82d689bf042c26f436f87b20dba517d78d0d261b24b594a29885a10ac65a443f8a4a39f47dd401b803600bc21f96f494430f64a87466d846628843368f98944308cc34d82831ce64332506c3ef1fa63f6a4dcc6051f111e263f687ff0f1126de10386e28e7b1a6c914868d273202c400c4665832e0f02119c2330e7a08cc30789b70cca0d424dbc2830e7226dc304c6091f2126deb3082339e3208ca4ccc459241214147ed4975940a1f12459c4a52839182634d9255122a18241ee897501ae22ca4bac3dd122a1a6c76782072f6518262e2942b0e0258bc1de830f03261a6c92a8915040e5ecc787428b9372396a119c28305161ce4172823287e30e9471f42e58b8a02dc3549255038e412c903907112460fc40f382e507d63bd420043f1a8125b24970423384661ce41f8924528990fc611983f1046654721f8c6091146105c86b42e583da0fc417282ed287108ce141828b0c1e147c3b2951f0afe26644ba86090466228a304c7590e7e1c743048b50933302dc9fb80cb27dd25d6141828b0eca15fc5d2873f1146183c119c7650afe1a8492a951f0a3e171439c93410fce1c047c88fd30b8e41c439c83a523760ffc763830f133245d4119428b936e15fc3078351071225d414185c300b208ac0fe82012cce59c427d869d05162fdc3499353242a1002145c69d2a06170cb388059045607f414596891ee9281601a955493875a2476749b792ea1d643af967323391e2696e878925b525d639c8fdf0c1e0e26113835085071d641c482830cd625d205ac289218a09ac2518093016a3b0476b8c17159d22c628f869b0d821b9c077823885070a0c458897585063e2a458c7392a2a163491b4283850619b4335875915e90a0e458828292471aa42e089230ea21c0437e83f4916322c439c955d0b22485a167c6a90b7a129445d86ff0dfa16c49ec82cf03ce1b141038fa71f6522c6012883d91a2170428f942b27de1c0437e86c507ea4fdc88a951e8c13086c4db42838506182486b84170ebe228cb3991c50e7d1826a8e828385061d643048a0d23ea2de2304c0250a3e17043ac84171146182450291f5189d182620b88a3145e1c744e1873e85070a0c012851f0b821d645d2860917fa39445f4873f114621344b992728c1308e437f89270a3e3ec430489751e1d0a0e141883c8ee315fc3b24283804a147c2e08759050625cc3b891f516f2313c6478d6f29b20614211925f013658923b8cba517d22ff42c8852d0ee120f60128283004a147c2e08759143e20f445188b1140b1c74728873e916328845128a0514520c8410d8591116120f63f68417140622dc50246f190264aaa365c4a500fa262c384897487eb0a249f88c8d285e3b3a141c4a514c10096307802484b30a2485c86cb20c100960128efb04b200946984259873a1a5c1fa9197105a1b04113883d06164fbc141825918463c34010839327ee16ec67685db25aa56021fac0251ed61bc4012839d041e306c18f83f50eb2355260dc75918891bc6012875917b500963b080250cda19ac5688025073a19963328226804b1d641c48759004a33ea22ac321183500961ce820f0e72089c3788455189e0c7c1fa8d7b045a009267dc759174a2fa473b8bcf0b1a2fa2345d0c50d1603bc036468b8d1641fc3858021148d0e7667d94fb1b621d641ce8cfb07353e7e2178542873b0e7467d8efb8ec24202345c26b20fe50349f890c5159e00740f281a32ef632342ec84a91f3d0e761ce82ff0eb233ec39c955b0ec25454345842f15c60864a6b4ea78c0a30aa1cecea7073a1d84753866d19f61ce477d82190746455277dccfb29c93a9e67d8f989cfb1a5c07282e5224133eeb5f83509913086c7e449998b7633b47d885f10e020fc42ec8998931f04c473e44a7805e129a305c37b213914d601985348947182c251497b81a63f7207fc0ff1d4d25d64c7897b12e907ce0d581f2959f041477d49b988d2393a47dc75912e522ce1d28ec68ddf027c13b898286a353ec37783510ccb1d6433246f1aaba1156217861b11021fd4926435191661d641a886ef0e7233ec37888fb2326115469848fbad1a1bf4185883727ee3d8c437828307c223ea22ac55f0e72086422a842f2ab91bc61a8875919f622cca7d8025160229646448d3704325bec47186f0804b26e456782192f5a00945874acfa49211524dccacf1372323c10c842f29ad33ee3af86ef218a0c2cbd188b30e724022459c75929f633ec1a842d7a0e2170c45982d6a3771004b638404948f01f464684ac8ccb291c33286738d825c22332c6650ce54026b3991ba86a31d6455786ef0e720d44a8d42ad87b20ab44ce4351861620d4a4f93f725460e941a882fc90bb0ecc76646ef90ba40243ac86eea36704b419e46ef85fe46ccad286ef1a6e1bc444087f502620cf2378c61b085a3402377d1b32b4a0bfc3778417114647ac44087f5066a1bc48e4873e8ddf0bfc5bc842f0dde186a8fac59123e947ae30d91eb085e2c3a926c973067947ae9248948a3670bfc5578be9168a2f6c21789490ddf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88c68986970c1e3b24688897d26ae07fc5b18ff911021fd4b028f4683ff1a5c144830b106e2fd47c39503140a0154100832f03fe092c64683f528ed088e68b8ec91a22088c40882311e8f52646184ec99a2e3d1c3608ec89e5b1ccc389832927553b267648d171e5a3d1e3ad8d129e5b1814416922f2a79244e10c95e30fae1fbc43d95cb0dea244a789cf1315d13c563ae8ca69e2702fc1bd8c309dff1d6468a4ec99ae63452111cd150d9e51320f5c1eb04453b1e3ae8d229d631d8c65f422399ca2b6c17b8b588443088c11080369d530e8439783a69bbf3fcc77846859bbe1a7c38986e30a061a14a528ced253d39ee2dd85ad0be1377e38984f7106601b494f4ddda8a21b9212ad1891e9e473c8ea91d7116a467a038c141080201c45928fb713e628044f792bf13d901c6038825490074fdc1d343598e1e48c40918f0684ab468412a826d04b645ba12acf2d04aa3c4a093c2eb06b2049c1a6880284930b2412494e6925f2a1c4978bb704262d626d6d02302ae424a0a6c0850106034c00e814c9aab15840a84d4996e656dc5f04d1fab5a21ba67dc5c312220164a7a4caf83fa0a44a2886c50d2e1b92541ca8308ce1204774460998de1d6c3048c6a98eb16f434d8e7b23a52bf6a06870b00f922ce2df869b094a22cca578c270dfe1c24908873c8c2704cc0c286132a6a4f82568d22f04ba599426a48af84364e32322d4931fb5126625b921b093112c632296ea81e703cc57e444d8eba2b421dac4e3096222ba199c3b5066510ce231844c80d701ac2198c7504923c542a48eac98eb3bfc2a48eaa886710cc12f825321152eae0728baa8fd35ae46ef8c750fd205bc7544c759bbe5d747454533a0661792035c5330a92423c0358eb098471d6c58c4bab81a60c6259fcd1f0eb6348a595cfd918ea3d3423c8f46964b2ac4b454a91886e3c8c8654a83a24a11d47734757862654fc0868756943b03a498848fd91fa32ba4b4c48708da3d22447cf5b2cca223a453c9d504ba17ca410c6a32546021418682c282e741740ae81731d851d5e074814684c7007487c425784c619d412b866f1b59187e59f8ada84c7095c1318b2a8c0f4a8c8f080848c03021408585f480e301c449b45339e2a4532278d0171dd60564841445788be117406b976c826b570c09a8ec90ead0dbe27e86cc86c35d94541435da2f613c48c142d783f225cc35683d6817f02fcbdc88a683d707ac17a927883d72a4417c8b24817f0b5c1bb835d0e8e2eac05f86a703d6523c11188a50e2617f4300853308ae181c1b78d4906c225a21b7c3770e8e43c416b8bab0d4e1c4c3a885e707fe323ca09435d85ae0ddc46c8bab03d61ccc05f86a70bfa18847d1948f044643c4389836f27560d741ff45798eb63f7a1b7c6a70e2647f20f5c0bf06ee229c38986a706de1d1c87888a519f6308c50e81eb006e188429984110af115f62e195fe8af31cd41ff875126da15f42f3857886df02fc45386a706ee229446c90f1293e0dbc61190c510660ddc46c96b521e2492c30f88210809229e16b88a729322eaa606cc0d16612f665ec8afe900f51a4b5383ba8c033b2440341eb8e261c2430081ea91f723ec4a24cfba1d63f0a611c22329f507ae39a8ec903d600da5d5c3e51f65287639a8c22817f5afc05f43e186ee1d1487840bf817e0ddc46c90f084fb35546ee40bf86ee02fc20283ff07c22eac1ef8b511fb609f42eb85dd290e0414075427d817e52641bb85970f1902fe1bb827d20fe42e45d59499017e034c06b8ec6817f04e44a28fbb06ee02140ad93c7017e000c80c8cfb072201e47388a1ca173547c2ef85dd1d8d41fe09c9499128a42e483f90c58e26430e2e092b8a03327fc04f8afe84fb52641bb8945027209f4202830f0fca165c042901902ea3a7a13ecfdf04fa1d6c60650b9a1720b5c45350b985ae52647d9507f950641fc84ec981000541fe943809f20ef430c6ab50098eb630127ddcfbb15293f7e59a839118213ece7d98b269fbb17fc0064fc9a4c249ca5ecc39117b13eee1c88b429f670e4460147d18f7e599431044ff89fe1f421cbc39707193ec67d396249f2329e460281331aed3b4676884da9f13489411b4821adaa20827b5d18f15c12b3e3998ace9df755c430d49b78d2e26da65acd79026629f216bccb52d7e3bec55682d70cde2f3216bccb521e23dac1bb949f196a3bec8788f6b06ee2eacb5f8cb5155a2d0c10a860f044e43c41bb86971f1210141f090cd060e0c3c16b8e0f254605d46e44f89996a5afc5568b43042a183c1138f889df73dac65a90f106ee3beca4f8bab0c1e1f844e5c733232e12f44e54efb9ed632d48788377293e0e4465a90f10c1e089c65a96bf152a086c77d4f89827225148174f6b996a3daca8d4f759e1224e48a94f6b872232d4b5f8b31196a0fb277dc377080a24e488481751e110dbe194836f133a0f64399946921dd30361c88c0c99f70e445e64adf96661d7456f4397872e33ea77ac75b0ec62b8a76dc75b161d37766ee8adc9ce7569ca514d55872e3552728ce5107220e5c5df4e51ad1e2b8a1c6cad1071a2a726eec38d155135561c88bb8967f2b542168ad095272cfc9058a92967f085410d8aaa8f2f1e5cadf8215167d33ee1c88bac996b1cbcac84165996a3b6c0b2907699ab0ddc6ee4cb582c205d47554c8f8aae) (ReplayFast.packedGroup 6 0xac4598c671b460c7c19d87f310a65b942168d24854f30241ff837708020bbc2e181cb1312026c5c590c51af236bcb3582a70fae1fbcbca833c895336e43ad8dbc893f33ec8cb4421a222204432e440b889e10e426993c887a70f4c509812f17850f4e7c1812d14950f460998efa80d701ac44d43c7870a0df4551428f8b5a5c92146c40b096a0da4b1180a2844713ec7ae41dd9bbe077423a846d1dd5077689584871dd1068e91580ca81833a8404980ca80bf1b44288402b933a0a3419497a3017e017c34b806f044e00ac34481a3078e0304a8f83508183017c0d1899d051a53441ec869700561a2419483c704465e8c03782270d9e0a3ca4c83f3044a07740608139128a40c20eece1f0ea2169caa39103047212b4ae18dac81830ea419f81dd01810f1e8a08fd31d0646320eec2d909ea455c3aa96bc81830b641d4833f1c521d442d39547213207741e8880f1112030427984e922be458c261921281830b6419486b9018218acba188072939068e111899d00561a24bd1805f00de089ca6883d9293202fc06b80e70a02127c254835b06a2551c0d1801d107648941e342238056017c194914129a20f640c98f0f0a0213dc7ed40c185b21aec35c87550c56457c4038633227500ae02f8329228253441ec802b032603043618f0e8183017c01586971c7500ae4ce828f0652017c41688072f4601bc113869729a20f64a4c83a9017e0cfc06086fd0e061a1c015875106ea088caa385470b3222ec2d2813906a208944a29023206240b48ab880d113d0306194805f0d2e4504a6883d90d1a1b0c060819d1e1d030602f86c3133a0a3c194882d100e5e8c0378227228253441ec9499017e551c1ba87350182081c0f384010dbe0f4c951923f244a0084028846109ae0d441128945205a22747f090270a9635021e9c05f07b22674a688329051e201caa383750df601bcbd19499017e0f1e113823902720d444a282251fc2401c0af8e8c81830c3c200406faf4641cc02f899d0d125e8c210891129a2169c1e38329228201bc0f380c0878f035c44684ac8183017c48894d10b4e5e8c2108329228201bc073951f095901be2ff8ba50d09017e4e2806f01820bfc4e297a3017e089c1a8805f1c564d0202fc0c1017e5e8c1138351138a4d0406082ff133a0a3c194805f100e0a348a097a307b20cfc7238e2f1a660b541e38809259a539c1249241228a38d21e3c2ff07b2391c1d483f3067e1d641e940c180be5e8ca4c80c10e2619641b3c2271c5608965269768818327140608750823b016411240c187b2017c4ce828f0652201c1e3811d04461c14a6896cf138a0a348a097a329321a6433f86830d360d9c11386591a6603042d885d908020aac7ab84db149a450a060c2270cb2068c1ad801d0182136c526916705ae40ba26dc22713fe2c9c54a8aad19122bfa1b3c3d92f52100418a810d1fe904764ce828f0652017c40383c729a20f6439a811d06ea052c26d95470aa61a0438783670ace599a2a9c9c50ea1136e4ce8329138a43a43408750878f0f6419492351441017e4e2899d06524504bd183d9017e017c2a985af0e961c4c9e58d33044e0f1c1a884010556043426d45afaf46154c4e280bf2ec6089c9a083508aa7017cbd194990aa641cc338455387b25344bd18d330b5e181439983292932154c1ad91fb0e1e25146fc455387b25344bd18d3300be16bc3028733138a2674146828f065252640cb840105560c5408693c90be22244b13873d2c7214ec2a989331ca61c3a02fc99d051a5e8c1ec805f227d29364c98b4d2cd22d0a02fc99d0d0616bc4e2828d2f46035c069899d06524504a6883d90ea21c4c113805f034600cc256851904c61004155922080bf035c069819708020aac7ab810d0396555c09d962700bd20ee3898227128a29322d7c6050e66267419497a329a20f64a4c97a9033e20ec2528689280e16bca19870f044e0e744a28139149b37946f58b3b132520eea688a4d133a5ea441d89c5051a5e8c1ec8401062a04342f84a4da9a2067439983290c0a5ea44e2899d051a4504bd183d9293216c4a19870f0e96089c09c840105563a2426d839d128a37946f88df30006264c2598b6c938b16ec4e2874f0e9a43324e2c3d929a25e8c699874d0e9e0ca48a081a323f600740198ea7023a1c0c90c95cf0c8617042564993964e2d345c3402f805e444c24d4395872a02fc1be8c3892fb02fc4be8b95153925f605f839106fa2ad2481c5c32dc50fd60f68eba84b317fc6fd87130d960a249fa807d138a3b5c7609353281a0fd44c9825923f63a9a443cc712c92510c5e59499186e0c7c0b696191a1120462e187112ce2599c88884fb2eb24c542008ecf0336041c0e3465d88024a4c29342eb8b825082138d1110801092e2fe872b2b9225dc07482eb08b255020b6c16d1789080632e82f7046209c4ad8416d95d205b45b18213049629347f18ca72cea0804687869f1d921c4c68887511ae63454a4c8c312f1608c409685c116c6293467b8903013e000c31c8fbe82db345c77f8fe3194e59d41258ae9149a3b2468b816d1e263444a4c8c31063e08c446187eb0fee32141a3424b8402343cb4c967484470ca48e588868403080410c8ae884033c4c1008c7f1d9234442fc92d70fe221f457486570c2908067898d171e2a2ba468b8eff0432)) (q (ReplayFast.packedGroup 6 0x3ee045806901e645fc1d982cd0daa03fc8864011806e45ec0349183076603cc8bf810522da4434008917d012203ec8c382cd0daa03fa07dd17d02063c44079917f23060ed407d9178876b0ed4420882f10d903ee8be8091221a04148b6806901e645fc1d980fb22d20b1c07f84d78db2461207dc05722fa04140818f1101e645fc26b80fb055e41cca7a40fb9e2251f407d913489af03cc8bf84e7076603b43b9877b1036212498785150c561b3c49844838d12461a008c10522da03cc8bf84e70766120c886810300d203cc8bf84e7076603b4421883f2582135c0078bbd002215c4876844b0a03151cb6744d7820a135a01bd1830a0200dc8be85111e22042426bd16d059a0b1c26b91868a234434052816b206d05a60bb9180814b443403980d3014900de079917f09ce034c288884310821ddc417877f006e45b408281091f9a443478884b327e640dc052c1770ae246042b08520806f03cc8bf8e2d05960b341639177230e45a40b48fcd0966029489a81fd0a5e45e402e8037097a4432297d40b26be16642cd81ab04f243b201bc0d7019e104401b845b247618dc08d4169a2d203cc8bf8e2d02063c4488691850f8205ac2b89135206e0abc0b44511876603cc8bf80ed0a1e12cc7e68105090645b2280c0f322fe460c27383b300163f34081810522da120c7888063221a03cc8bf84e701da20fc5de81770ae243b49df918083bf0ecc079848322fd002e079917f2306139c1d980ed01ae022c00590a100ca077c4398793107e21c428784af096e12cc8bc917d242616642e7854727ad002e005910c89f72124241cef72309002e04580f322fe460c27384830a8e13ec409800f001648bc8be84b3092d13ee1d980f322fe03b441f850f096648bc8be4483a306075404580f322fe139c1d980ed090621ccb0b883f0b32143c25784b30a01120e1d980f312f215842f943b381e645fc1d991810906461227ad03709e645f21d9c0f322fe035c0678e2d09ea461424384791e2245e4084810300a210449eb87dd22da3f34886845b0a8e15842aa91830db2075485080650a220b2c16682c722ee461c8b4863727660ecc61584fa8a2303cc8bf84e7011603b42899617095e12cc2cc8501a42645f227dc2cb252645da27ac0f322fe43748bd8463272645e2279c1ab035e43b408b94f289af1a248b4420b8a424282079c10b1e22018c0838fcd0076022c886810d22da034c0678e2d02ee15c40b584a9230240dc29081150a8e15842ae917b06ba460c0ea84f309ae1dcc3bb881b1e9603cc9bd844b22ee45a48bc8407191e082c02d803689e7042c788910d02ee46042b880d302d640dc2908561022a136eb1389bc89af03b4405807a899b15c40b5855d1fae40da261c521206d12f69f9903689534434788857102d64a8481b44539bf21d4221acfa729d90ebe05f82332b810eb639587310b2d0cd64fb812d15410b968178ea3049a40f2167c58129410966014825885835b547d74049809233aa05bc19f223d01de35396ae809312a403b830b00923d8a03bc0b71b5e59ac0248c67181201dc6a985c126822cb4113837b074a387203bc0b71b5e59ac0248c6718120c7c03b84af1af232d42d5833b2ae21fcc153c6190443214c84f40b78e26430c03b8a7d181204b45c58d53013e04e484e40779812170c5c589d700ee43146d782210fe21f6405b869b2792495404d80b113060a9c13b8f3522421a4c9a9943884430124633831f058101de6a98b8b221636bcb3585ab1af201dc11085c3285612a203bc04900ee319a110c7f10fe621f442986190de63e7c218853c80ef56c45964049981202fc03b802b19364b743f9879d064235e41108da30092565c6c940498092170c03b80bf0e6a175c64e8b2d0afe34947e080792015088605f80770056326c6bc897f0b1e349203bd7951af10126254802b1936302419080491aa629f405f812d25ba1fac3f987fd0f5e01dc0c181851b4635e4a418fe91b2501de1d782e4809300ac64d8a7d059e368c0c28c09009236bc05f822124ea09dc03b42cf866a275c1678c750dfa22ea19ac02b1936302419080491b5e29f405f966b25ae1fac3fe807704ee12f493a83ad030606141e28da30b7a1294b9a946f0b6a1c143868537175101de34d802b193602fc19a8da304fe09ec03b84a503064f1c38587030d224b2c1e2969b06e90cd60158c9b017e4b5c3f592650d3629f40c292cb066a1a4c249859f0ea636f219ac0bf0056326c53e92d70fe61ebc3f8887d009236bc2fb86150c32108c0158c9b030a04b40dc809b0f0a1962110c2191659012653e802b193602fc4eb87130bfe302419a84c31b265a4c21a853b0092083c1108da3094606147354435817e275c21184351af232d42298f8f1b45130e53e84c3084635e463b80c8898729f429d8049041e368c96b81850a5e1fac93a926504ee13342d0433594fa2cb40158c9b1716302410985ff066a09dc9b480770926368c3098d78866b2cb405f802b1936084c3899275030a22ec6d142e58372027c9fb8b8a85832cb410983352b6202fc30440b78b861a6c8629255181236bc16080b71246071c1728c9b030602fc5968219259649d41e2827708024fdcb6a800c858343146d7966b0252130c1608d790b864d04692863b085a089c71044c3981243146d7966b1af2) (ReplayFast.packedGroup 6 0x4cf48b682f1014d002e0209037221a002c06981ab035e0292012c0f322fe12dc0129178808303cc8bf80112306443427383b301da01040d9806922f2009497480a2804b002c079917f01ae12bc259929f22f9002e2cc804d001643b40128fcd035e4432012c0090b32002c876804d035644340d69037023204f2005c04d03560024069812303420ca40058fcd020612a2005c009009a06ac51a91770246034c0d083b905a245a4008918303c203cc8bf84e701da00948b68109221a3c44031800b1e5211448bd4025801201340d5812301a606841dc9169011e28d48bb82d10022460c0f082ef052e017c788910d0366009481b405f81e645fc008918309ce002438587070e1a0ecc0768e2d00e6018c01d903901ea48f4a3e917d096e0d648bc404da21a0024069805f22ee01348508157206e439c2b84069896e4ba49af405f8022460c079917f00be3f3400480d300d241d41fb916d02123c442b88177023e053c8c08561047645ea034c01123060754079917f0116139c1d980ed0f661edc43388490ba2143c3aa84b3230e45f434482d1001621cc034917a80bf03cc8bf80112306139c00480ed01a6040c0828f1122da443403181d5008e01348bb83f7059641d43d98867177a173c28090ec809b047ca2b4047820615c2008c04700be443400480d302063f3400881af036643b481b88eb004b013448c4011804a45e4079917f02063f3402f800900224434066935f0efa1e8404d88a1146a58e485089db21d9026e084916d00be0024008910d0e161c1c0698e2d22ee100c1fb8a3d0732487485081451445017e01291790012004488680cd076603cc8bf80ed0356011c084810322da3f3425b935f0f061e1c3da8849110a461c0d1917707ee07c2012c0090022443406683b301e645fc076809b1e220424081805122da3f3404580c323021f748bd806909ca03ec07190e7206e070c020802501421df402f887322ee0b34065918681c7443404d8f1100a2040c7e680c3230203ec3ee80090e161c1c1d991850c9627d436e8a510cc2221c0718a5281f706ac0d781b321da53e481b40cd83a607448bb88a12141030e886801100121c2c38380d31c5a058c1cc90a0813701cc023c01100121c2c38380d31c5a0e642b8402580121c2c383870d01aa38b41498297008d0046012910d002245ec2ac856d2302058c8504011802245e40818fcd008a03cc8bf84b70a8e211c40e882f0efe030a012c01122f203cc8bf8f11013645ec2b8855d23023a6c0128fcc813715642b68166808f08248b44011a21a00449c98f10804b040c788910d0023026c0b44009a21a0024788802502d1002600883b301e645fc07680d302063f34886800922f212dc02381ab036606bc81b90ed09e60d6c8be859909c61bc4a05404782063f34079917f001245e425b810922da0ecc076935f0f0e212426b8516801300248bd810922da00441d980f322fe035c71684112bd211642b2918527661b640ef400982063f34045910d021245b40129181002203cc8bf80ed019e38b4023917900a2002425784b322fa104c2d4975f051e166487681af039e03340c581110226247c850856f1e01033627280690f521e9c3d08849019a1ecc1ea82f303e10026079917f09ca44340818fcd004a460400883b301a641ec4218841258220bc3bf93f3206e030c004844b0a8e152410540c382063f3488693f3206e03b406980a301f606ac0d78599014b0d6c8764047a21a040c7e680f322fe03b425b804520f6210c42092c110321dfca3580470146428481b81ab2445009600880f322fe03b4012917b014a3f3407f810922da44340ed9179096e01148c286d90866210c42092c1105e1dfc42380fb0a8e030a0efc6e9110d076e9c980ff806e004207dc0ed01a64fcc05184eb09e902960088103006d026e2ae90d880bf0f141fb8f4b0806256201bd10d099a3c42012c011076603cc8bf87dd0ab245e48c280371f9a040c0828f1104d245b49e686d90ef2076c43a917d2e8618ac33c867b0c220bfc3368759004a44d459980af093d00de06b8011230a1f748bc8559076603cc8bf80ed096e00dc8b681091e22029402f918701365d0c8be8dd30d9e485202fc4e900bd026e8bc80f322fe12dc04d8011076603b471693b301f63ff48be40a5a21a21043bf80a5097903ee69585a8806f0044079917f1c5a035c8c2855907660bbc36c89d5086e221c31e86e88023460c01b917b00223f34886808b00d203cc8bf84e7076603b40ea80fb01fe207c2288f110212135c8b640fb81f603cc8bf84e7076608ec788810922da0b2c163917722d2077c4218841258220bc344917d081a12cc9aa8369092a152c876859921420edc0d4423b83aa03cc8bf84e7076603b406b8451108621a42878515095e12cc25b917d22f24a7c2cc823a88a301cc079917f01a64b042b8816b206e04542908547108e0ed6b13917881f703cc8bf84e7076603b407d917d081a12cc64840fba30e03ec8b681091e22443403483b301e645fc06983b5093222b4421883f08a2219c35b85d30ae205ac2a384c2893303ec8b6910d03aa042478880f322fe139c1d980ed01ae1ac4359849922f2114442188690a1e17442578599253d11461d980d3258211444498547214205ac26143b5a21a461c04580f322fe0ecc07f86d12309))) (q (q (ReplayFast.packedGroup 6 0x417c22b8ea2812b02fc1c88abb15822ae45638951089214ac425885510ae1ec4a50927f0aa2171c04a8abc814f04bc0968b96814b02fc7b48ab4806f0df41c28a9d001e0ddc3a287150e9215fc4a3803681471d6c5f84037870a0df44f68aa9078e00dc550409582c216ec2d981830db500de2958951028a11243c0400f814e43c4a2180bf001e03940a980d506ee1d1439595d104fa02141cb866301c1003e01b80a721e20ddc05187450e56003c086810b0149003e05f85c3006e0ddc05390f101461d243a29533019a271c04a9443001e1cac22f85eb01d6064c06c81cb12aa03b44be8e790d4a095c07040ed86ee43c405f86e1019e0914134838d164a26ca06cd2a3099e149c37080a4819b071c1b28013820e004a007c7110b860fbc1f4966d03261d440078f44814f00dc2e180bf06ee0ffc202878d20e20b7c0538fdb03da03ac7ab81050396071c82580c30ab225f4b13809c818707b411e40a786ee0ffc20282df20e200dc2e180bf021a5d549cf8ecf01d6307c7e381e5038e0adc6348750806f02fc0538f190a3a030c2bc80368187170c061837701ce029c20280e901ba50945a840c38186029c28e80e901ae0ddc87887450e560c6405240cb964a1afa061c0d70109029e06b808501960ddc06183ff01d2170c9ab80d7277a033405f80cb06ee1d1439580c307fe03a438380a720c247e4a218269071a02744ea8fda819b032c1bb87450e56030c1ff80e90b864d5c06c80a4814f032c1bb87450e56030c1ff80bf2886035c07480cd01c609141348b25071a029cb328b2a814b02fc1bb8245014903362e180cd0be1038e95e8f5081b3035c07485c3019e0c5c1c08442819f583cae68438819b032c1bb80c307fe039c06b80e901ba4ef47408318819759c47ed85dd0b2d030e2e180bf06ee1c44a218749182e1d141d687511fb627548448e7f12fa0ddc202809d08161a9cae740a386ee1c4405f80a301860fa460f8405219a3d144b340c38146170c1bb87450e0e510c9ab914101860f742028fdb1d9e1794082819b13d1030e2e180bf141a039481990f48147170c1bb87450e0e510c051962b077a064c87a40a584d25742051d443017e19141bb94430e9215fc3a283ad08be028c05240a79d6a25a48e684751e9902961bb83ff017e3f6c0ad86bf0b8e04a41718c1907920f0c29582cf0ed60272051d0e71ea1026e42f88010761024e3ae8c0e80f71ce405f8233070501a6260860680bf3e5ca47879100ba4d6a026caa3042a2cf2023c0470ebe011c50d83a70099014e2e085c307390136878804d1526089c8aa404d9946011e1898cef044e089487896c28083424477c815f220100fe202862507fd00de635838516610096000971d0c61004e267814727f1004610d964e801f09bc9ab400180024432005c1152c4d00263cd818080030024788800101090026039816b02ee15c481b9181022a002c00485611aaa053c56780e708bd0026005807302ee460401b816b206e15c4008800f027207a40d580d92306075408a80f72c4e00240a8836d0e5e165a004c073137a45e41ae917b022a38b42a385570ac600247e68053123d003e008807302ee460401b835d22f6002c0b590370ae2045407b80011c5a12a40a787350a8e155cb50800f1f9a024c0298eed2c4e45e44de803f26f620943bd807b12ea3e22007d0ed06ba45ec8c181d501ee06bc01d8115029e151c04680630002589c020917926f60a3440e92c1001e45f2008c07302ee460401b835d0016460c0ea816b206e15c408a80f700c6000404a81e3138e5b3c1b9854700263f3404580110356551c0d094550b320f8c8b496170b9e0b4c4359187108a4d1c281917f21ba45f4259850e8027025409f81bd00260f8c87e834480235b3c2a3917b022a00ec008917d2c4e01048bc9355096a526a008c08b2d9e151c0f1811500c60004b13804122f24dec40e92c1001f1dfc40f935f058a3c348bf400b80e605dc8c08037230607540b590370ae2045407b8063000238b438687070e16002c7e6808b0076009419f835f06520cac8bb962722f20104023917b06ba004400790ed012a06a49e381e32d9e5a5c0d584a71e1a151c02687c522fe04dc5f3400f8076460c0ea80f7035e0a34007917c802303941628399103e151c960937a801f060c8bb803b2306018c008804d22d20b44007404d81160a443448293230e028416c87c2808f04547168561029e5b3c06c90ed035e0a348be84192e861f1432391350d1207dc8b44041822a589c8bc803b00e626f423d8561245e45fc90496cf22fa570c87681ab051900960058fcd00e605dc8c08037230607540b590370ae2045407b928d138e5ccc6aa90ed0a8e45ec1ae81af09b600461da8009a1da45dc01d808b2306018c146937b001245f2005c07302d6002c81b400f875602342e483ab011a06340ec87a70b99002e0298571022a04ea004d2c11e52207c8b482d90905000606780d300121c1c88680011f9a040c788800b035605ac254903700a604d2005c0011f9a04148b68011230603cc8bf84e70766002c27d87b6801700047e68047020a45b4081801123064434079917f0012034c83a83f722ee0d7c25440018022460c88680f322fe139c1d980ed011600942878841107e21143bf87b5001641d40518001008600ec00791351e22) (ReplayFast.packedGroup 6 0xb4e8ca90a502c62592168c75b17e50006118837b00010b2e1658d94859f0bdc01342cb8eb63642162cc0b0eb6301a051c0a317e50b061098b7c857f3fbc243847922623a5a157c1451d6d0a5e66a83428523531442840c58bfe03147ee893105810a3e18f9576851b17e430582190cae23a2142c75d12e50886099820584320cf410282210fe500be8f3802f03ed0a0619a812f026227b213fc6a92aa109f63b1820884f701c43ad820884df07dcaf5416195060582116c675045908061bd82008247048c19942658dc21d5a12bc0db1cf904d608f813484ab0ebc7de423d817e55b2003c6c9000d08ee398922c845f0bb4182422d8b1e42b2105c667216d082656f8b0b1556082405f837d158508262b4949915860c7cacb8b17288615a2017c5fd0e261a9c45280ff1dc6126c194802e83ff2bd40ff85c315e61c44a1581e883ff2bd42268af3153a07fc573859502da586ca4c8ab483ff2bd40f48af324fa2ad454e89f511861fac3f8887d00e24d240f88aef0bf250140ff8a89115e1d941f341ff95e61c443518ced15d614b457341f784963f3c94486a700bd05ee0bd807103e307c405f8c33178e0dec57641f183e22d947638cab178e43dca4c8c331f0243dc5e38d050fe6214c0fb85952a1a05b20fbcec7195643dc3888b3f1a4607c45b28bc7047233e43f587f70fe21f64a4c8c33063e1c8c9a48d1d15da08c47bb8347078a07dc52790cd1fee10020fbd2df004d07c60f88c811d8e32ac4d78d21167e261435181ff26ad07c65e390f703e230cc7639499195507c659f8d23079e3b1c65581f70fd64b5c10782090ff21ffc9b08277106e07c2104c1f70fd64b5c1078ec71956348c1e7872306422cfc1a3822f15da084c8f48b6483ef348c1e787f703ee1e3c0b641f7a88643da0f8cb651eee2bb20f4c75b110d0786260882083bf1e6476e8f1702de058c74792f51d59076ebc58f1a821708b408541d99c823b7c09481831c8907566b28b32839f0bdc17c8ae2839b419c23d905683874a8c042939309bd06b617b81a984262b94ae541a784320bec13a89870f8d068e10c82f5082e42ba0d0c6970d82274413286e48323086460d418d88da40520c5ce5d08d2394a0b8d4e30a8105a64a282831199059e2648a1082c344b489484691de104fe0158232826f5cbc2004135869e054208cc1571d71044e4da816c822324fc8b8842902d903feb62862280e3431434f85ff00e25b144c64071822217fcbdc869f0e2653ec31086e50dd6149403890cd12221004b808081268e17b43f4407182221a7c37297b90dd6149410381cd0bfe188421194fb02e21fec038886f08be24442e185bb0bda17a426896c102320ddca308081026e359c09f97010fd210fc0b083bd063a0ca407f8fb704aa160c089848908e6474207fc0ff096204d473888df08e624ea09ac5831b360f2c09a8a2c82c353ec4019592827f359c0e69701129a1d0c397870712021fa421f83bd126e095209bd4fb01021a7c2ff86212a8e5c043f4411982221a7c2ff86211222579492584150b763ed4b6086eb0bda170c0b887fb00e21c4c3a481192a8e069c13c807d04121cdc7dc836a82331a7c08886eb0a4a24442f685ff0e9218842e18071023202fc91297010fca3eb208cc1110d3e17fc31089110b765b0437585250b8613446b385ed10de1d247da85e90dca5ee410381cd0ff601c422f91f9023104d62c38a26823343c491287e5230247048e191b7233622d479f411388e23d4a088c68529f61a7c2ff8693055241ca038c5ff00e204442ff869f02265b5403897b90e2604642dd8fe9033a4f8c5a88e7a82335ee408c80d701ce14744db41198d3e04d2089c69f0bfe21bc0898119026b552c25641198e2601b2089c0710bfe044603e9072812b0f7420040718bfe1a7c31085ff0d3e188c2ff80710bae14c404a407182221b0c2ff8171041e042c34f89d32d325ee43898fb5195e0a1ca288f1d055e4bf4478852500fe48449259701082a03ac2bd81a70ae6400c03841118d2e3774b8a410bada61fea07fd56b2ab23feca8a40fb966e2a64542821b157d03d649780f38eba02b659d8b291712084c6024019803202b205bc2251c3902b635085bd094a445c13d827f0d2202dc0ce86c5040e02b489c40ed8e020f02059c3a706d9006625286a12a4a1a842de86ff0b6e16c405994ed0a36148c75e80190dc902ce37f85bd0b6216dc059851b0a463af400c8eca81671bfca0e80b30b7a1a849858a3081671a842de80f301da309c488875111e603bc07a82c3057a02cc14080191f4e1b9a07ac0ed0d4216f43a8891111e6309c07980f505020abc21a40f581de1c0447986a1057e0eec0598ea125b103b607986a10b7a16b424e80f50ea21c040778fd3077a0f0475d80b30a4603b207ac0f3094212742d680990d4200c400e83311dde3f4c1e08ebb1d5e02cc16185bd1222540a079c5bd24721b2a076c6a1057e0b0cb1282851e0d0386390852b10290366b998190812b16ec2d8869f28123c7a01bc9451fd5003e0079443017e3c64b6580bf1e322ab41be8ac4801f5afc007803706fa0e145564037ad7e003c05f8ba31589003e00780bf006e0254507839113dd029623c8e96812b02fc1bb8037014e251c052800f02721d1438a87050e9215fc04a8b9f17322a64331844900f2)) (q (ReplayFast.packedGroup 6 0x253c063968d0e024fc2063c287129e0ffc1bb840105de022404680910116023c48588f904260a7406387d30dee0c7493283bd077658ac0c982db13762d44b2c85a2850f023c04683ff06ee49d447c82192216272213dd40f133509ce3ad89e6847f04bc0dc420185fe02fc39f908d0dda23a20d8c3df0c9d036e04b809901b6037444b415d9fde13c201ac0350d3a1834143815c82e71e740bf415d8d1e2794349414195262e12071c8cd14060854140406b9bd21d4201cc1730b86434c93e815d0a8e0504844967105d600e438880e32aae43348888999019a045ca1e813b1f3a01aa0b9c2eb007205742a3874924fa04e41008353270605440a994932e8a00c400e80332496039406980e70be608fc05d84590a4e1004038914728fe06c482889eb07a605ca115cbc91a0e586c61a420184565d54100422b8bea04e43f485bb02ba151c6818084843b093cb9e41df9d1e093c74641c18b821a940e14141a92617ba07ec9e31e0903deba69509057902be8448138807b04e4a1e938b27b500e601c8281027205742a3927d01ee050401e8a9913da05142a78ff10b8e054407e8152807b49f43a4815d0a8e00e407b814105020ddc01e85c11cde586c4f7895110aa1fd419e90c501f500f693e874902ba151c01c80f702820a0409c83772a1a520c42587f7015e27bc4f88145063e26d47f883c5007902be0ae927d0e92151c01c80f70282543442a87f5050204e41bb88b7067a2adc10781c1015e000c04f8a85106a08243ad8ac6838305742a3927d02a2077c4314141850204e44fb90bb1fe205440a9949301fb218c2f7801d01a6170405d40f781ee057201cc15d007203de2c481fe81c749f40ae85470b8603649e480afa5461fa2040c6d3041100f69c18135077900e68858e4b087200e40a0927d02ba151c725803b07ce432201dc151228e09ca01cc15d0a8e49f401c85c301b100e6147814103561d240ae837724fa0fcc842803b078a0fec85580fd007a00e484b80e325461fa475f954903820ac485487cf043a01163c787890ff100e61f9927d0e92392c0a083fb215600e414981ab252202048518ebf2a920b2415c827a80730a4c85581ab01aa02bc7d080e3212e25dc85182c9248600e4022822b26b24322071cfa12156083c95b9151057500f60a0874900760fec85581ab24fa0fcc1139671212e00f40838fa125664adc16390a32e9a42a201ec03b02821d241139097210a0fec85580fd07e6170cb3390d303da3aec3e690a88077100401d96711c96434201dc4010612038c0a08401061200ec1499085217e074c0d583f31d7e03dcaa482b71f42028495d8782807700e49128ebf007a00ec84b82b31f410a3e0a0927d02ba151c725974f044e03ec84b815104e700744ca4141a0e205742a3927d04e6089c0a080d501a6035c77985c32cce030c76f414184e6540c0a08081287a1fa2139c15d24fa0a3cba78272851f170c86996712cce05742a3927d01aa043408384010186071a139c145028203ec8079107257a055c139427b8ede3e82139c2271fe240ac0a280fa82bb0574725828e82bb05744628273162609ec58c4273918a057457c8b0315461c441398b1726921a5c58a85f905a219540b642d1826241f4676914a85974774b02428f918a05b43a488c502ba0b2c589927d15760a3c9a48b1506ee2a8c4fc812d116e1fc443e8a190eca2be2165c071051f0574104827382ba2314611420384061bcc7cf415da6920572100c1390fd1077e0a88137003a5ed20dfc21904262da20b9ce8d205605dc803415d918a0572053c0a7144a04c4507416f810a020c06b81be82bb05b41398663040249f403c81df051e08c40b99393010a115cba2975501aa0914872816f02ba41e20b9c12924fa0b2c121803102a205ca165cf1702de3b72147cb99025a289a0efc16d059609cc3a4927d051e2e64118816d00f2077c1688e8f1d2a47e4a388bf307764102168c20102710a3e0b6828f05974e4c22b975508c90a3e0b6807904e608043a4837724fa04e474f858f188e1c9c11881df051e3a3c8fc94712d060eec1e78c8a84e705b4100874906ee49f4629807917de29a446187f310a604b40b681391ac2163c8708e9f02223614baa8d3d0b7a17d2100c2732c1e4d241008749118a2fbc93e8c53063e0ddc69e8d6102620a9c0388d8a854f086421783390fe21fcc43e82a685833f2c04a4273918a08043a1872b05950136138804d17d909c610c82c0840318ac17688c502da080493e8711271609c42e1907121a61082138c88f2726115c2324201918a05b493e874905a20bb403c866306ee09c4179827305e204c41008c4685e705b43318b710b1e04c48354271918a05b493e874905a20bb403c86630c560ddc09490e704e62d2418f823103be52dc10c8b7d29661c442e1827084e7084c19e87f10f9209cc13a823105ee3152178c1311ac50bb646282ed05e20bb401080830c5605b4b07825d21a90bc6b07816d0042020c828807108710bb6315960f02da11742e18911211210e482842d1918a0b42169d50328790b46315927d05a22fc416986972f150b4e3a482d117e249f45cc823105a60d4c1769195214a058c88742d385a22fc45f9927d173208c41698ba7079e462c176c65700e22fb2169c7430e0e49f45cc8231077a4e0c169866302d9) (q (ReplayFast.packedGroup 6 0x8fc451820084af15b42b085ee846b3e647b54231885e086400782a70dea1bdc30c954d1f3d03dea7f80f684170fe42158bd0840b084c16741e18eb602e20edd1a312723d9a0dccf6721ce417a0dbc58f2bed06a600790da832321f40474179811e2c7a05ccd1b046a2c840bc8dab0cee064405c88a30fda06a46d08bfd04324b5c64a813f19bd06a60bc81a91b5506460bc8dab164202fc1c38c5e82f3003c0c88b2100f206dca4c8bfd18be0c7c0bc869f0d4e36a45c08675035905e60db8bfd032205e4a4c8c5f063e3e5c21182051add06de670817903222ff411a8d6f0262510c6c4852b036e479c353820f1f2e108c0b841b79b1235bc5fe8b211702084c4c741919b422c8411a8bfd001e086486d8d6e82f32c8403c82571b422c846d28179036e064462f41b7a93206da0c8cbfd06f606420bcc20b170205e45908da50cc606e462f823103c2076a0c8c2310cc6064410c84ee83732ff412b8da1293233840dc8d6e8417095c6d08b211b4a198c10a8ff911021f2c1058c5f017e09d417a834084170e14a8341799b4a095c6d085f9041605e45c0420b846a1a8c3548da90416351a0bcc74f1b4a095c6d085f91642198c11a8ff910fe20ac1398da90d42351c2158795091a142c22284491b12165421c860102f109ce7fc88810f96085417b8259801e09d212bcb2100f21a647d59443164236943318d890fa2529a11fc1312a8508d62c985891b56510c6c44205ad0e57da0dccb210372346c216866f026208120dcc0bf06f2317a0dbd63719c106a60389338833f3f4421e8299229105a64a282ff02d1065658f80bf18ba0dec5fd41219aea367c60190e118c50116a808d7d026235f4b33857f008a0ffc1bb8195193e048496e897f18d61fac6d387fd036e23bc6df41959afa01140ca8d972cce15fc0cf8da724e6213c0d4885f18d65344860818324b106a61ff837721c1067e0cd81b6808b06546cb8fdb20e2011464f83dd07b614646ab8887249e21543fa819f07b206a2022d501078a06546cb85c3024231ac0078044836f26842be4195acce15fc2e18d7d001e54040ca83c5036e327c4bf8e452ad2369a0dbd6672a0206dc6358d7d001e15fc90190e11b4d06de0ca950102420f6464f41959afa599c2bf8195193e480c6d3927310aa1fd40159501001e06a645b8c6a832b0ffca8083a50243599c2bf8fdb0b860c844ef80bf036e35f4844888712fe369cb4b819510c2131427b81832dc6048472283c508020bbc0868ed5263a2cc45c68079046a06a20dbc0bf25ba1fcc42981b88243171c7ed81b7017e4b747228dbf0fd61fcc1e287550ffa214c20093ed2eaa2cc409081b99b2e24fc6be4121acce15fc7ed85c313be35f4443897f00f2369cb4b8195098a13dc76a81212dc63a145c682991e1506de6358dbf079e39140cfc391041104f609c8439126637b208bc6971ff201248cb86c104ee0a7c3734001874a0002075ccfb1c41023e32b95668117134c4f481cb022e589a044c0890ec2022a046c2190411022e0cf808b01120234047813d017e1d6449688ff00e203ac10c9275027e254a09ec071011204f4045419f81121d643af89e081d703ac044413d846603ae3ac89ce818f1ce4038950081230a2412c80c4811702243ac896e8113031c044895d018e02240cf808d011604bc0dc87ab0f5a213c09e809124ca4f844b089510a9a257a063c0eb018e06dc3ae88fe836f022c04782f5047e06dc151423f83de067a0dbc19f0fb61ebc046808b036d07661098208833f02240cf88c70eba2382075c1d9033e02240468091011603ac4e088e112de26b429681ef1ef903ae04480eb00e21d744cf896a81d70764044823f04e61d74044808d0122022c4b180eb04ad09ce34e813d01121d74aa8895a84af02244ae423f8eba25820ecc13d097655f209ec0890279067e044819f027b25b43ae89e681d74f842179418818f1d7448740898112067c04480390afe03ac0638929117a4d5c09785bb28062492063c0c7007216542bf813d04fe08fc0ec413d811a022c45c813d120908fe38884bb19da023404581312806044446a88550f624fea0ecc08d0116232c4cb813d98e64fea075c089011a022c075891c818f023404580c7123a067c075c8cf2932497c49a40c7807216542bf8711018e03ac49490cd117903ae01c857f0b2a031c045808f001e04c415280eb10aa1fd4b0a813d033f12ecaa4413da9322302075c0390afe04c42ca8711022224fc4d888d3224e265a063c0c70f5a1fbc42780eb026614fc37b800f066d03ae4a88920818f0234045823e811324ac25d80c7121603ac04488dd011a02440458ced1376216c4d440eb8116023c389892b1352272407587db1305031e04488dd0116023c34e89a901d620140ec894f0512031c67680ed1bb624ac0cf813d0266379a063c8dd011a024404589bb27c221943d880c683b3266c49540eb81122374046808b0f5e031e9fd892a811309cc143968d0dfa24ac06383c50b860224a4f830b06ee21bc147894f04f6076409482571e6a03aa147c69d0512270a139c27313b90a1e47c890b2216272406385c3011e0854143840506ee0a3c4ee891312550a3e046808f285624ac1138e1b24ea382c1db894e850f442c4e4890b042a022c04782ef05421f5c43d89912c6626a2063c92b050e) (ReplayFast.packedGroup 6 0x1bf4355868d0ca61c643a68713011a12bc73b842f0862394c22984130881023604688a3016219b4698408d8ca61d2c37e96d5001a02641548e2b0ebe1c440469500813321e4329807b0e220264a80841721e5026638986ad015a4cfa03dc711017e01ec11986ad0715025e37e874b012e026434940618dfa245407586fd0e96018407e80e92daa3d5a074c0e91dc20434a5e40fd81d6042444580ef0e9a1c4c388874b044e5d549c992a325e258941888255044a072c71581691bc901ae1128de480c303ac3a687130e221d2c03092e32546003c035908702d238fa030c0ef01fa4a9403086fb0e021c441fd8375074903f6388814b074a2c72075c0eb01f9043644a85071a5103f638890f101de1d3473a83a701fa0434089ce1102be05dc7008e3d0aba17c207ec6fd0e965b5418840eb8e22003c38980ef044e0c1c030874d0df61c0407580fd044a372470e83fb1c1e0dd40b581490296379409c800b2bfa07247108fb1126503f607780eb0e26089c17f8e2b01de1c4c14340eb8e22003c3898227074a024670e808f850e0892030cfff28ce0b741228241017e007c018813b011e37341ab8dc500c2371a047c09105fe023a048c0bf01de1c4c38882251c3a37940b5815906ae37f2047c0bf1c7e0d5c4834019812207a41398019027a00e40bd859502da03ac3888751011e526411581ff03e21cac2dd80fd0b82017c2f683d30272060c3758227022624e4172417b803203acaa4413d81d6006409e82752a9228da09ec1ff04e605ec09e81f1236609d43f9885305620064a21829d12a205b2158c1e9012109d63ae809083e303ac1078219291e07c20bdc091011e05ea048c08f1a4e09d407580190122523ca2181f6812309cc13a8c3b063e07c40ff800f1a1a04c415380911a0109d604782751a4e251c00c42758032510c0478d2702da00641cf81ff04e609d465981f1043205b44c78d0c84eb006405f827301d6523c7cb9349041e108c2bf8d0d026214ac0b84273979e09cc0478bc900321d6c0d0888684e700643ae949917590626098958a827b22fc00c40ed83ee523a047c01901da526400c80ed007216540b6808f00e2221c3ad860f027903b6047807111f9023e0f885f9012206240ff865701da00640c4803903e216540b681ff0032023c146887f10a65434a4c8c2e831307c407580190e22062413a875d04e607fc007808f11021fd419e812d219a28da139c273031109d60c481f104ea003c0f880eb00321c440ff808f11021fd4866833d025a2952139c27503e1036e007948281230bac00c402981b600a40484183861600e438888f082f71d7465640eb82f6060c0758dd883071d6c0bd40ed803200e42ca80ed02d903ae075817b8d2e221a075c17b001e03ac00c80390eb630ec6868595063e565c0b6417b8d2e5934443413d9a1a58ec0bd411383e2003c2bf80190b2a05b421c83d302724094524820b067a1fc43f987d90f3a214ca868cf5185e2d847c2802681db006401c857f17821dd45e140eba932006607581f1003203b41198f8a81db03ac00c827303e103ae0388c70803334b40f4801901d600acb1f40eb80e207c45e68c3903fe0a344dc8048803303ac0388bcd017e320c00c8d191a165e447c7897f0ee224ca075c071064d00665e6813d16ce044c03881f10436060c0cd8019126610e473f80eb01d9060e09e8b6700e207c410d897d19064b5c3f887d910fa07fc68581172f22147c1188cfe822701c4696893b14a6044c05f813d16ce07c410d818319064b5c3f8887d0fb207fc08b8ff90a3e012467f86ef232d060e0158113827a2d9c0f8821b18720c9c00c8cff013e0e54acf87f10fd61f643fb958304ee0c7c92f8183077e3fa41e28112827b2f3409e9699056504f615886a300e216ec3a8979d02790ace0f882b119fe342c0ff979104610ac66968f79061632c2152c09701324e62151c071176d0a563b1829e833f3f440cf82951fa9095612a8388823304640ff42a18eba2c3a14fccc9053b2b540388cc5053a08645d8429d853e332c1508c210162228c43c8071198a0a74b878cc685430a7c665800f00e2331414e8cc70b3a2ec214fd44315aa01c46628bb1043233040388cc5053a331c32b829f0d4632947728079089245846b88f66853f003c0388cc516aa2ec410d965b19960a746638ad5044e3fe44408ca50fea0cf426480790b86583c067908914523bf214ec299199a332a14cc605105a465c36087112692251c4e8953d2e9a0d341b1428f898245720eed33d127a18a208cc15d120e0774243846d02323a62143c7590159080626093930c4d0306038951c816302c488e87610eb202c4060807119d21ce414740b18162030617f80bf0e725474aae81310b22403439f40b18162234411485250a3a06c49fb40b180e2080414c82ff017e1d641c480ad044e249c28f82871fb6175c2ee85df21fe521c7878ecb01620302143c13912e640ba100c63f017e0bfc14387590e7e1c6c5f9820104322c62143c0710eb20a1c6c7429985fe02fc0158299223a1cfa14cc76100561d6439c944b00e233a439d828faab255d410042878e36162c39f40898112144a00bc089002d09fe044879284f702243c541d581121d9a0e7c1d5039e2d7c17d8a9684e709cc3ac8bcf04eb08640ff4273817e1d645e78d0d2392))))) (q (q (q (ReplayFast.packedGroup 6 0x642ca8051142a2e6c5ef8beb03e625440a2800f10aa2a943cf90bc80a3078401c8595003215fc0288c5114ce35746c3831f001e01c47fd842d1b05014602881e1007200642bf961b18b601c462c8abd00c308640d44051807200642bf8a5b189207cc007814511861fcc582879d2179013e00782152d9900b60388da680371d6405c400d80365d5400c802d009e003438987110e961b9c028807b0ce2394c23b8e6080a3013c006874b0dce006401687130e2256ac32c8e5d08d63982016c04f001a1d2c3728051009e006c039874d0e261c443a580612546165c2b095ab0cb239a472e84c1005a255422981cb05ad0146027800d0e961b940288061809e39940068e331cc61b4c00d84c11c4e0984104405180a201842f5804f2b5600343a586e50e261c4400c86591cd2382471a8e611cba0b3427480650daa04042318e53087212bc70c81d10111018602887110ab2165a028c01b2eaa1d342f8404f80361c4c3a58051009e089c9e781fd229d0146030812900a21c444a28f510035018600d874d015e1d2c006808d05860144389871100d501460288759012225ca028c0510e9a1d2c048813908a61c44030409180361d34844408da546006a028c00f00a101ee00d8713263d014638880510e2619c471f40518e261c44089851f003238fc21c8e390d82197a00dc0510036006403d847308fe121404680970a3e3962028c01b003201ec244805080f7006c2bf801900f6373c05b8dd680f704ec04687131951006e00d80991ba9006e03d87130036024404c8e4f08224eec31d8e0702b237d204cc07b011a00342f58f9a812304ec00c848100f617ac731401b803201ec389801b08720244050809780321c4c21c80968037006403d801b01220264050c47b08d217ac72c40998032025e048807b0bd604f200dc07b012e396c2f5808d001a1d2c3738e310e261d3400d801900f638540508e570826131c31d95af021e37846f780f11d4206cc12f809881433964046800d0e9638c407c8713095e1b3c24984e3244e1b5c420840729d1025e3898263003201ec046846f08ea398c28f8e1702be4be47024091851611fc2398e4880f701ec048813b011a147c00c87130872028404b407b8e2601ec09d8ca9011901ee09d8091011a01ec38980190a3e1204234800d0e9603ac3728e5d07ce094c12f8e2f2cde38aa03dce13016601ec0af8e02816702cc00c40918df61bfc048814b1baa15dc0a4414b8e22165c2bf80910276142c04687130e2252f422280190a3e10e40078dcf1b9a24cc1d282ff016222a4247409182761c440a58dd50b2e158404687130a3e006421c80911bad052e0068dcb0e221d2c2188dc3022a57f4a1e8dc10586372414d90fb0031052638887e4827b3924726846f1b9d04ee0468113801a3e6a086c1311afd03f63ae829e81e3388c71240ef84262e12075c00d1c6903a623a8018816f11f42408dd4811b023405b874d0e96375c70c816b02ea057c2298e3f25ea382205bc00d0df602dc71f83fd07c102de006871125f502660068e311c863854bc08de080f71c442b0859680a31d343a5801901425e6402d843108a50036028800d0e261c443f086c10ce101460288c12801b014400687130e2201ec3f08dd702124a8c99e92250042117472e9755005901ee00686fd0e96297cad5405180a2003403d94c1013101ee0068051245e1d343a580b700f6137205bc71308720262028c019001a1c440288e5d08e63c9a028c019001a1c44244847500a102ce039809103150286244847f1ca5026600c800d0e221f942cb80979c9e12047314091812253bc6e8409188ce11d46e7407b98fa1352028c5971cb500b600c874d0e261d2c7308dd708c6394c21c8263005a01447684067916e03ea030c2ff07490036007807b0df60184006874d0dfa095c325406180f6019c030800d0df61c041b883fb2f1d01ee033807b06ae024470c8e090e9a1d2c0af81571bae48fc229409180ce01ec1ab87130e220bfc04680ef044e08947078dff02be055c6e4923f1bc9023638887130ce101ee03387130e2238fc17f807b01de19c203dc7130e22089c05b406780ce1c4c388867107e1019e38883a50e2603bc11387110121018638890f100ce01ec077806080f701ec38883a321e21c4c1138e1d125e03ecb2b80ad079638da033c06700f73e4c5d540678df61c04388806705be0b740594067817e019c07795ad2b0e5b6c7ab874d0e220e9c0898e7480cf02fc030c7110e2619c4bd3400d80c21c4c38886590132003c71f8e1907f6391c0e9871100f6012403086fd0e9603a41498303012e039c90a800d0c8639a4a3482ab011a38bc6f18e2b00ce18cc02180f11cba106405086af0d6a36fa050c2d901ce151c91e827f095e21c425685990bc6227c7334097813201ec07483030526003c71f8e1907f6391c0e98061012e1d3437e87010e963b54270800d27e21784a3482ab011a38bc6f1891b1c56019c16a804301e2069413d8e0d0efe06bc05040e98e261c441b34099801e018438987110cb25e9a03dc06100f6513a046c7130552089a03dc71300c2232437e80610e965b5400685470ca601ec734836f0d9a141c2818e6109c2397472f840d011a2074417849709660aac6f1408d9cba39849aa88472f5e24f4729407b80c21c44aae807b0e96) (ReplayFast.packedGroup 6 0x82400780190afe04c486d820f015a069c0a481390bda208405241db801e00642ca857f165236d46c780790262586c295959502e231940569499016e33a40f797ac81e3006407884291ab201c46a741b7803216540db842903b6350a0f4c2f704262bc20edd61b188a526475841b7801e15fc0db81310dee0c7c2a0817110a220a40ed8ac729323bd20edc131003215fc33a807904261244aca81e90a1a07bc6229499197d06de0db800f003215fc5f48b0f1a6e19d403c850d035a12445bc88270fda0cdc04c8972836f003c00c85950afe06dc0ed41e9803215fc33a807900c212442868d4f16de0e0452c41db80322abc5ed8bf323b619d403c8291249d04f60f48fdb03fa003c858809d03e604f404e81e90be21d3c0fe859508ba252c22c413d8272027409e81db069e07c20fec741001e42c20f9c595245e07a42f8874f03e61174ae393ca83e700cc20d841d2b7235540f48fdb2b8607c20f4c59503d202749b1955703e107a697c803303d107c6483815d057e121c23c8ee6839b086c19e40a5839a23b40528e9c839b073475141e9a6c6027201ec00f0079078635385fd1f2e03fc796935b0f2100f601e8cd115ae2ecc10c829f2b52006201ec07119a61d6c66b400d801a00f20edc00d0c5d049e006812683ab003479141d3801a2a420e8c00d04750726006891e80db003403641b5801a0c020d9c00d19d906be00693408353003451d41a7801a39fa0cac00d243d063e0068436831b003411c418b801a50aa0c0c00d09b105fe0068c2a82fb0034acc417b801a5bb20bcc00d271505d6006882282db00348664169801a5a4a0acc00d2be5052e00690e8829300349f14143801a53c209ec00d275904ee006938e823700343874113801a507a008c0111a91043e00690cd02031ce4922921680cb01c403240f98b7a006a032c76100c903c65fb801880cb01947de801901d6019414f858d01e219ac3368e77210103c638b871d185903ae6d88065803208cc03283e50b261d646328d77063e5cac09881b71b1e4384214801b282e353a067c00d0ea102e6006808b21990266006968c812f003403282330032507c2e08053041e1d646328a791aee353c1bf858d1fcd01961199584805b01c4a25401b801a006c032802d03c239fc66e4063828a084c755401b803600b42e180970072165406c90890032018c6248b051aba01e40a28ec30cea19bc6b580711ad1018e006801b005a003c01c859500c615fc00c8429019e04c48b880b910aa1e7cb46809700322a3c04c90bc819f006c01685c3012e00e42ca80d9211200645cd8aa517d601e40a28eb7019e3b0c33a8bf88173025c00c8131036e545c18f90a680c7006c01c857f012e16540318c3d17a634bc69c831f0262003c0a2948b0f3602e40bf40978036526404b40b995f6006204bc01b005a170c0328ad9003201e40758bb5053e04c42c7806119b2025c2ca86010a6a3a7ca1e96270a75025e0328cdb00320a7c56c8bb50b1e018466c807119ba02e43568131005a170c03c8663199e025c2248f6728a61174aab8ea481d7003400d8065053e03ac66c807119ba006456c86750bfa2ed4397802d00f204c40788ea3023650f4b1395ea81e308043a7908881d701945da801900364d2456c857f00c20a7a05bc00d219d02ce3959650815f196c00c40a18cd2069a04ccb4b028a2dea04bd7551fea0212044c00d2409006e00d800d005a170c05c875b2856369a03dc42b0031018e0069205005901462868018805b0064028802d19bd0146a21807b011229b40168a3f00c6299c453844900a229ac0388a6f0cb627ec03c82fb03b50146031807b14ce162404488a714da1124028865513f601e410c828f1ecd0226031934880f704e4028812d00c600b4044807900f601d42c7806505390226044813900a204b40318b051636163c21681a920aa1e5c0468438811300b4038807b04fa2b6203dc13900a204b4031802d00f201d42c7895680eb3a7c9518083010a1804480801d01a65dea031c051001e00b42bf859500f6018c03a81ef053e330c56c95b300c2215466c87f500e20cf466e8213045a2d5c0468cb680eb00b453940658eba02e2031c05100f616542bf800f00c6357411f879b030201e458840638b2a01442bf808900c601e403a807b001e00b456c89fb00ca2c141d4950d2b2e08fc806852b1096215437a8323064a1e6c42c87b102fa06d40a1818f0f4a1ea40ea8871088e1094207971109da448a044c5950272014403d8e8b2eaa235c80d818d202d01460168a15176a07bca218beb17be254442a879f0112003c5ef81f30b1e0602016c02d00360142046c00d23fd022603c8aa4805b5264016407b825a04c452d406596222a9458294831595014658f800d2c8201c46cf8bfb005a02fc0288c9314e204b41908d6d054e01ea028c0b900a200b4b1e83d927ed0146016802b03c2369c649805100e2367a028c05100922dfc5fd802d017e086c96b87f110fa05e2028c1e11b4e00b401589ca805b0784028802d00ca369c1418d9c80cb00b403280510036367c0288a711ada02240468b7f04360f44048c42d003102360288a71026631740ca972d0fe21fcc43e8853040620f46a24089803219bc58f407b84723512035c42f20023e7a016c051003600b2032c05100362fea028c0390afe)) (q (ReplayFast.packedGroup 6 0x16b400d42578bae006a0cdc19b003509562df801a84a716ec00d41658a62006a020c165008100bea4c802e80531a64014418383060662127c00f054d091600785b88143003c050424181323ea20e8cf2503a103363a780cc83cb07946994015801e00520d1c00f034506b600781ac8477546c0cc95588457568c11588b683bf0f2c55d40a5961e2b1c0528aae82c3058400c40df81be241c0ef816b02ae3aac1278eac83bf077c133912e813b027400c42399d1a096c80e4235801e04e41409044845b08e41168019046a545464e857f21e2436caac4239803210b4a8a4235aa2a006c1169559026208ceab896e5045f186442a86f52afd08b6aac82190469085610a823484530cc433240c18746056a04dc13f01d6026c11880c080cb086403241b3836608a4351816d029208bc046957310ba1baa114c1b3011a0a244bd41b38452039c0f28afd0d4606cc0b6808d00e212b4502868a84530c34351816d029208bc0cc83ef10620ca476689b683331a8c0d9801b013200640388001061608a4b848f792ae6147429281ff0872100413c83f50d121b040248655135500d60cc801a8003000401a40458002011208bc001022d08ae0008bd8844b00046064037800200da024c0010091085e00090768423000458642038002591a100c0011bed07fe000893283fb000460e41fb800229120f9c0011b2d07c60008c7a83b7000469a41bb8002310a0bec0011979058e0008d5682b3000453f414b8002313209fc001166904f60008b76825700045c6411b80022d72087c0011721042e0008cf2820300046df40eb8002356a063c00118dd03060008d808163000464f409b8002304204bc00118d501f60008b4280df0004556406580022b82029c00114c5011e32a8018802f062ca2540078b8206ba000c75f000e00040298759034e36d2003d10b00010016ba682430f325df2000c13d003219dc000800f00e20402000c0531b62001404b8000800b001400780530162228c3f68007073a083c466833c800f0234000400580a60304ac2400180a600140009584800b1d7c0638001827a000411380050426003c02987390272233419e90210fea0e9445580b0800b0004002813d001e014c5c18a0916e619848fa400180e253ec000813d027e084c3af800f0c72001c3fa87ef115602c422a80170eb2563c5408d7f1fca356200bc5ff0ebe001439c8c7500361d64aae8ca1071e026a003d2d711ea0cf2000c071289201bc032800500de07ec09e875f0e721d6463680011b750016029810b01d60014194810b008e005c4e58006802f011c085869d0256465c360882d016e06cc00b839c808f042c029800506520cac46488b1232e1b04b688eca802f281415483930dcd0016085800500f9001e00787390712011a002c005002e042c34b822702da0e72002c007021e1ccc0c780170c0a046c085812b0b821a6c30282a50e661b0428f8e55000a27f476587e7005614e495291c704c63ec2095c10b00fb014c4644017811a005c087810b00a6357a00bc6050e66005c08d8c8d00fa04acb594017821e1814399811b0a5202c44518759002d04ae03e828902f9005e0858053109a1fb4315813d001e27346bb8d4f1932363c602853f0a7a0c8410b871b02564b5c2138899042217ec00b410f821e052c30287332402046a0a5c10f0eb21a6c08580b111461fb40078053015a301419e816d1f21043e302814b02b21ccc08d810f0d3a291c51780990216014c1ce9451119220b4a9896b2821f18140a587330236042c302800f0e720e24023882d1a3e5aca085c13d003219dc34c810b001e043a085c6990c0a579c8cb80ff02164bca09fc07121ad04f602988e500e2157a029c053027a02fc09f413d80a604f409fc099050504f60b180b1114621e417f813d00a604fc7bf820f01320e7209fc13f027a34c20b1cf21027f04fc39c951505fe02c4451887902c6083c09f8f7f0ec204f4840416380a604f405b839c827f04f41a880b111461fb410781630eb204fcaec4163841e014c09e82ff0162228cb7e842f0fda21e409f867310ee321c96b8bd6827b0234029c759027a08cc05888a30fda02fc3078053027e2d4c05692d71689014e09e823305fe02fc05888a3082e058c3ea88790c1e089c056838900a621dc30d851f1816108cb128b93232d058e0b190d6836f16c400d4163827a08cc17f80bf0162228c20b951c827b04f42e1818b289104f63ac876116be0e6c39c828305fe02c445184172ab104b601c80190d421d3c83880b907fe10147a29089027a0b7c28c412188520062036c581003100d60db8c03006a325c6db8a771aea04cc036801b030a14b400780f10ea639b201ac06d006a300c0db8a77182a339c5c397931b6606346a6802b18c6230c3f887d902420bbc4c980268243300c0db8a77025a2e1c60a8ce72f2636cc0c68d4d013e00ac63188c30fe61ebc0dd87eb0fee0c7c6db8723001e10041e2834902c60482036cdb700da1e8a0dbc5c32f26062c6d9410da91a006a01acdb70eba339c3ad8db3029216ec351830b011a0a2401a8f8681e304cc72240a59ca228048f1852d0a56006c2a68b1880c300642ca857f001e06dc078806100e23664104810d0a56586c03c817118da56541099499171e33c403b81ef150101862bf8019036e03c421c81db00c2) (ReplayFast.packedGroup 6 0x2ac14f89bf00fa08442958071000210bc098817d011a046c10a87650afe14fc87894e281575454055955900e2023c03e898f042102aea8a802d047654b4190823d00fa565c108401b82ca006c0db93c70ae9006614580af003101be02980e280d701ac07482c31e7901ae16a8f4280a7014c79c82bd235d014e16382bb1e75012e129825f003500b6a2581b32baa00b404c82890fbe262cb8393f1077e1b0c3868707066201ac029804b03c6067403784a302ea0302037ca0518ad012eb8386c32baa081c757804b17e9014e3618289267602d4135830d0302014c13a406ba89606cc3ef93f10132491c05a913280a702ec0108c5680970a241dd8331077e262c06980ab2eb609e4760402b819e009c15683a5004e061c00780990272033c00f808d080a0ad4810843903fe0bac11a402781ba012c0c6804b00fa012c0388001005601bc00f8041004e06ec0ed822b0a5a1facbcf81090091009e00f80710002009c09e82312529009e00f80010436009c18f814b085e08ca013c0010436007c035833b00a61fc43ec802705de3d8a035c42f067655c43f9885300d5012ea2580c32aba0104296802b012e01bc0038217063e0564aae8201044a08248f1824f0846000429d8981009500ae015807d2895030e06186cf01bd030e06186cf2895030e037801f0eb6043c00786cf0eb6031c1b088b70fe21f643678007042e08141f6407d845a030a037c07d2b1a544caac951b00e2007c0c680412b46045cb72885110fa1f6441c84bf0a1601ba084c02b1371041e8d382bf2351041674e90650522419a081ce9d20ce03a482c40ed801e0cf2071d1b11e7a0afc8da40df8056512a06ed10b002d031609882d8807f441477e815f2129005e04c85c302da1a6c0c58017003e00ac113808f001e0e9420283ff007e4084084928d087207fc14b40178b86005a05ed28922d5027e0cd825504f5012e31c804b000500de0258036812b094c067408781ce035c06e84fe8053012416b809f114a431435380990092007c08994fb1e3a00a4062825328a2021c173868901ce14240d2813920c641b42cd9004810f044c1298833218a026400f88e70826315c06b8139010e41bc3948094813f02f4046809e817b085c0008659013e02f41298112817b01242fc801f226e557204fc01f000201242fc8659011e003c04f95190bf2175404fc12b017a540204ac2090d5a04fa025c09f06c10106129802b0082025412f80df05810106007801f074a012c113808f20424a8409c80890336101402081090481012e071807106c2094c0cd804b038d038e00f802b04a606bc0c580cf0d3206ac00783a5044e023c8109783013e3f1206fc13b0be10356aae87f310a62432061c071000102f610d88e90399027e879809f042d01fe14e81210a8901568268055208a599482380e905863a4c03f904880ab0aa4153904904ba411a00fc055003e02a63518182803f01540388227003e038c46688fb0072165414080a9017a0bbc15880791ee902f6202839f026d02a611380e305022334158909b02ae442202ac01f14c100d635380ec803f04a40d3803500aa02642e181c503ca4f242f8810702da0adc26792a3017a5de400f801d004202a41cf814f21a2149c9048f05120e0bf427e864905ae2c240988aa8815300d409481a72466015604c85c3038a07949e485f1020e599c2ca84c5009600ac0b684cf017a007413f8165036d012e2e183a5056d00d609485c3038a4f24025805501aa035c0828401080a00d42ca839f018500d609493c900aa041420283a50252170c0e293c900aa041420084050206012c10685eb02ba02a406b81e720e200ac1aa834b024a072401a93b10ab20bca02ac1290b8607140d3804b2792037c02a820d2546056c04c81e7023209cc1d2802b04fe007404480bc823304a42e181c5034e012c9e480df00aa0834951815b20e206c41d24055a792170c15b85c3009617ac84481c5041a16548388ea101324f241fd839f0e8205b402a817b1f1a0bf44ec811882f71e640bd82e903521c240e9953c80ab089c02a86a50179037e09481a7009617ac2e181c503ce02649e483ff08020834ae7831505ba0b840b692a305ee1d042ca8f8d2762276412d81190556037c30e82268557069c09493c905561a5217bc1a70132100418a81290b8607140f395cf05ba012c1ff8ed9041a079c1d285970ab6095c1ba832d04fd012e17b8401279259c42e181c503ce434c0b6890900960074083878d00723b643f4827f04ae5b3a17bd3c92ce2041c2e190d320e206c43c6803907490ade20280cf020a0adc01f42f3920e0ae4161905a85e342d40ab911a85db0a0c158820885d7000410c823b011d0b6e3ae803c85b3073447188ae85af02bc159820885ab0af48df42d18b2e0eb43a24117ab4601c403d800080df000403e806f011e045a00cc48b00310b3e2478018859b124400c42c788c60062161c46d00310afe2348018857b11bc00c42bb88f6006215cc487003101e603c80188567198c00c42b18cde0062154c47900310a9e2338018854b120400c429d8b1e0062148c48900310a3e2c480188517112400c42878cea0062141c667003106962cc81a484ff16641f5401b8b66006a13dc5b5003506760ce801a84f312ac00d42758b4e006a139c5d90035097e2ed801a84b7))) (q (q (ReplayFast.packedGroup 6 0x356862808d003e037c11380d7050e0354008c011004d035e113801f01be009c5458b070436035a06fc0010072009c3ad801f00c2023406f80ad044e035414382831651037e00080390eb6009c862806081af0a0c06ac001009a510c1cf902f2e66439c8a1405f800201341cf805e81870a1c03c8ea281474e4cbaa80850106411482480d700420b1c22d9046809b00044a380010e8a1cb4026801f001e04e402a40978e8a0002032cc4104623182026c04d080a037c18d8902809b02641ff840505be013494280df00ca10e4202804d21a2573c1ff9035001e01bc07084592aae4f22032c04d07fe101406f903500ca18b49e440658002180c3a2404d8002583c000800f00e210e44a3803907fe1014838893905be0c3c02685c302763f6a026c9d9044601ba025c0470ad5009e00080a301c2007c026813900ca0e7c01393930872492c0388151009601e47518e87050e2fc40a28ba08097028c013843900e20352013c00100ca0e7c026813901c2007c0618aa315422abc04b8a99004e05147f696cf02a657d402540c3809a04e4070801f00f2030c82b8e9711ae5d5482782c320a5030e0008079007201941cf8741009a04e4070801f01623a8c15382a91d323a7412e81d5026a09bc07540b191ae5d54058905f05524162058c2a7058e419a032c04d0272038400f800f00ca411404b80791d26235cbaa9047058e412204bc0a323310196000804d0272038400f800f27263a4c4a3807915525994551828b208d0136000800f01c2028c04c85c32112013420283ff26ae025c7ed81ed016201bc3168064816314149b193732aae056a04bc13b21a1013600080e10b86422400f80a3073e03649ab804d017a02c47628097041601c420440b18002028c070801f0b860e7c9ab804d017a036484481a7041202c406181f701d7028c07082b100f22f545f68be1173a048415740c3841202c415895eb180102f6844862d0872579403280711e0a1ca4104404d80020e7c07086cf009a025c05881f729f5025e00080e10b860e7c06c90890132028c48395572c165be444889991e0a3b1404b80c3016b43444b8404d800203842e1839f01b2422404c80a308720132051c00101c2028c2e28099017a422406f839f01b252cc05c804d844e02d476291430186013459b8079028a3b0a06fc001025a554205ec001014602642e2960f2966300406f8b40814703ac07080a3031a02f40808c00817b00d405e80008203000405180eb01c2023480480bd8d4a5264a4780bd049500d600094990069028e07580e101462f745f08be30d4a0a2c00f85c1038204e45688aa100f23a62051c0eb01c2028c00f85c102720402051c0d501c2028c0588079058a03842e0801f027203ac145810912a2285c0e086a515a23a62084c00105161c9401c857f10a2212c4148857059e4644b88410180e21a845f68aa717fe070c568807905163a62078c2b1129103ae0c682ed0b8203ac07880912c9503c600085c1003e5094b258001007215fc2a2875b10a22abc591964481d70004070801f17e22f941048091127e214443e942512922d02070c0010b2a00e206fc20900f20ac4328822701bb422478440d5a41e0822063c05b0875030e550809102422a9ca598a9e81831d1c00040bb80f20a1c7b740b585060a1c55340b185ae301c1438aa8815f0b94055c21d047101f614382b103f201c4466406b80d6599403e409ba2ca3c0c1529158812f01fc045808f23c9022e0458095854a0a9c7b0407f80fe0ae415482c31ea901fe03f8f5f058e3d9a047d1ef057e3dba045d0c71eb101fe15d82bd23bd01f679d806b23720ae48da40658396022c4d34049826208fc0044045a34e0a948d64041acca09748d382bb235500de4a38000805b09940a1402b857246b2014d4430001006e3a48000802f01e412c40018002546400d400180361d6c000800701d50006007801b0d9e1d6c00090f300560d8400b801f027e084cb0682048003006c3ad8017003e1b3c014808d01365574000800f0d4e00da015c01700361d6c00f85c3019e1a64003809b0001006e01581a7003500ae00d818d003601c400b8199044e023c00f81ff087204e481240278b0a3f2440b401b804e431401395010b82005c00f955d0002006c0448159005602c40ca812b001e404402080d5039900ae0f99501044a520a00dc0012a02170400b801f2aba00ac058801b008a003c12b80911f1d006ea8080172aba170401580b1064200040ac802d04ae0234048801b040615fc37c402d82b2005caae85c1005602c4a80852d030a00b400781010ea603c2016c1592a02007c1128e6c804f009c00b801f2aba540401680290d4e089401bc0950a5a523c7cb820f084654e2016d501002e007caae8163005a1bd400783370fe6214c03f402d825654040ec81632aba0484a808017003e0404aae802d067603843f981f310a65b942a2825304ae15fc0228f2f006d00b637b831f0a86025c42a80bf29b9009e00b8163003e0004aae90df0462540200bd44b015602bc14f810b137e005c0f8807d042214ac3908071000200b442588550ffa1db43fa85f90092465c13b9361004e07f2016c07d01a20842013c0710002005c0f889bf017e019496b4017853e00b4013803d0a56046c4df80af00e2000400b821b03f655c41178542815f) (ReplayFast.packedGroup 6 0x5fc1d04043854a130474e40038002000c82982a51d3a510c46b400384c20204107920d0132190402b903b00060b240fa80430115020617786e9010241a204cc41108764832045c0110016092419f83a08087010c14d87bd259a1ee43f1821f05061eea042c8c50001020e000801120ce020c39585fd010a191ca3c82e129a63a7408282a520a63e8c2b0801129a60572042c011010617f483380232e920c4c50e810502061a9c45297510fba4f5c07f92e70ac205a40e840838022020c0ee86a70625020e00090671d3a040c15290532886599203fc00913ed01f60048a5c80e700441438bbb05620a8a034c75d00220a7c54d806902722844097875b177601c45db82b120cd01a6008829f153600bc0088071176e0a7403c809105620b344138879282a25245d781791671019e2e185f100cb00441f48c172cda170c0f683f500ca08a419781232bfd019600883e9182e14ca031c2830122419c22791e480bf0824026c75b0031002e000800f009a3cf446c800a809b0004007874721ce020c0429049003a034c0a782f080972364000400ba23601cc0bb816b1f2a46f4824800b022a3554071403f850e0acc6dd4039a692000200cc011000200e4580803f165200647288aaf009a170c0898a97161e017c01f8b2900722c0421780c48033000401c8b010afe165458c8b0f02420344428887d105220e40258b2900e21a642ff820900a212e400c8493165e1a343958f971f46251c20a80ff26b6049a025c01100022b8c0258b2f053209f201fc011007e2b8a01cc01115c600fc55780391651017e9a48b2e809b004400084af161e10bc03090e3014900e60448a01161e003c048829d079a023459d403580f20282017c0112a41009e00882da8013007c58780010022002400f8c4f17d200d46bf8071016600bc6bb400980220a7c15080111992004414f81ef002201c405f8027053e00e4142801f17d20864326828f00f2002201cc01100720a7a01fc07104f900e63ae8d76804f009c01a8011053e1d746bb80711afd009e00080270072165400f8be9161e25cc10c833d26921fc40c88d7a807700042ca825304ae17ba01cc0112a51009e0088001053e0ddc05f8747004d00d60088294805f0a346bd4027988e0de45ee401f81fa0046008801f015201a200fc011015200bc8628001009a00bc01c80110d4e3eac00f803f006a07e409c803b073e0ddc013857f00be03dc057820f079a04846208d5105ae3cca017c001003e00d40268377004e00e42bf802f00c60c7c7fd81210122352a031c001007e00d402681f900760e7c0328026805f0234008401f800200fc01a804d007600e41cf80270afe28ac00f8a75043202440c4401f800200ec01a804d007e01e446d81f9002204e401c8741004e1a9c0c38fab1d460acc53d805f005e03e44d18a328023000401f803b006a01341cf8027007215fc0088071003e01a40318a0b1456084c0c44063800200ec01a804d073e0ddc01380390afe3fec1e6831f04262d3a00fc03b00f2000401f8035009a004403881f9003e04e41cf94430162019c751928903ee0a9c22e8e98803f108c0088071007600d4013820f04265dd45ba812116d5004601d8035004e018c00f82190022084c0908b85031a06fa00fc063044e00fc09c803b003e01f415482a51d1a5d54814401f844e00fc09c801f205d018e000804d044e00fc09c839f06ee009c031807f2726245c045902f014e23341658a0281170004033804d007e04e401d839f00fa02ac13692e7203d01fe01f81390076409403e915a80cf00fc09c803b1d1a01f47844063800200fc026839f06ee009c01c857f01f600447d289ea807f000401d804d073e009ca2180990b860364844807900c601c4b078439044e019c75b803f01f6051413840678002013404c806300e2089cb07803b00f2030c2e19089073e510c06c8027024202440df8c3f011634ea031c001007601e4061804d0b8642241cf944301b2026401a802700ce4314113807f012231845c280631b19022e0a28eaa80ff0004026809900ce431411385c3017200ec03c9089073e510c06c8035004e3d7c01f82b101dd019e000803b00f2030c02685c321120e7ca2180d9013205b400f8035017a019c0908e971ebe555cb058999023a3c1403f80b50115019e000803b00f2007c01c804d288600d41cf8377004e15fc69f80671881030e0b6869700d3000400f8039009a510c01d8035073e0ddc013857f1896358c03c8067916e05140b987f28077000401d804d006a08241cf80272886063457b8ab72c362be201dc001004e01340348131095e00d41048071073e00e41bb857f288610e41f3811110aa1fd405482270186170c01d908900ce00fa061c001009a04e401a820900e20e7c1bb8027044e019c81240698002013401a820900e22c1c257839f03421a5c584818308720f9c02382270022456a01ac0df003e035401a843901ae026409c806907ce2c1c141905680d3000406b80990272035401a8439003e510c14390570162030a01ac00101aa007c01c944301be035c04c86a700d200d409c87d10286030c081805115ed035e000801f01be01341cf8377004e035c143807901c207a45a340e18002007c03c828700720134a2180df06ee009c2bf831f116e06b43f98b710f3a580206bc0df1db5)) (q (ReplayFast.packedGroup 6 0x2640308245002652cc02e404d81fa0234030403b850e01e407e8585007606b44138099011a04140908051059900de18f805701fa00dc0264057822a548c3f988532a1a015ca9187f310a65434042811300af1d8c67e4055854a406a00ac015024a0172010c055004247b415c8f6480ab47dc7b982bd23e5014e22f87bf010d00ae3ae802a80630a2c8f8402b80921ab4355802b0412040c038810f01fe04442fc857f008e00a47bd803d01fa1dd407c402b80a618ac0b78005005603f414e807900a60acc3158f7113b23dcc3aa8f53006200a40da405381fa0acc356805301a204c403c81b905160132029c0fd05661aac0388029007a0a2c7bd8439016a477a026c0290079012e2bf811080930cfc015400f801e0122022c00f044101060078170800b04f4002403b801e522a01bc00f2b2d00ce007951680630d2c002402b81560012013c009140d009601282c305723a62012cea3057a417a010c2c301d23db200ec071005d006e00780c501c2015c09b80c8802b1d7489e400b82720a4c0058013003602bc00a827d003a089c80f876300d1007603c8e912726130429d401b8026008c1498071044e004c005813905ea01e4079901f12723a3200ac2f500c5004e0078139001603f40098293002a0a74026820900e2046409b9516802b04e400580fd0026084c007833d0fe6214c07e829d24e600ec49f803c80270314071807300f20a7403a81131d4602c49c9905680170a14005401180122992002c04b0182004c038800502a2540c08f801d006e5d2cb97801b029a003c4e3801104a2006400a83bd02390056038826300a500462b08010802703040028151023e00cc018815301ce0394b9797332706004c04b8109048e1b3423083bd001e009408d904280270534002401188ba117c01980e702a9003612a8148800b006c06082d1001e0034060800508ae117c09480411e6d0016002801112e6030400990b302ae4462009c3d70516009a008c0050272028c0028014801b001409c80c1001a003c02a400d92e6029c1e5800b829604bc07e40058b86422400d800f01820044006816d00160b4402d8005026a09a2005c00d0022003c0608013001601bc01585c31fb604340e2850503ce4ec2009c00d02da004400d800f0b8603042f581350042011402981290026045c0a3960b11225dc4a3e4013825205b42e181c50396064c06a801305d2016411b4053820e3cda010d20909f20084aab801303950116060816100f23acc7a08f2b1e760fdc2a5803c801b004400d800f0182014c2f5800d008a049c03c815b03ae3accaab854b24123cea022c0d9008a3cda006c00d02b5014e007805300b7006c06082d100d5014e005801b001e030402982d113b23f6a015c01b001e0304aab800d00a60b4422e400dac1618b402d800d006e090c1284011802200ac00540118022006c00c800f018217ac35f81d7019601943aa816d0b961af433e809e805700440078067025a00ac79b40678022003c060907102b6582caab8ed300b6014c01b845c80cb077c01e40118182019c06c816d022e04a400d80c100ca00640078011028e075c066815b032e066c0de92d5287a172c0cf8a8c80d319440a0406385f2082201ac00321ce053c0899557006a117403480630c5a43142274069812a023a031cf5923ca03a48ec4035800604e42e190e700c600d4038814905a603d404d4063aaae18b400680c6806b000cb058139006a57ac03b8890806b000c09c90e705a6026c03180690176007c07e8d771afe00d45f440bb8276024405d40698526084c03480ac82773d6413391e48177048405d8b8502f2352a031c0030272439c00c8209003e018c0ac83e7278a02bc09d8f31054a46920acc14f0032007c0898b130a56000c034800b2aae04e42bf90e706ee3d648f2854101d2212c42a91d910ae1fd49b1922f083e4b7404f8acc829f002c09e811081d703f405ac091024203aa016c75b01690046008802c829700440b340f5802203d2000c1e10001018603080008197004406540b3802202cc00041458532000209fc011039d04f60088ea8827700440f541378022187a09ac01104c904b60088b248257004454341298022305a093c01105c50496008894282470044264411d80222ac208dc01118310466008892e822f0044b36411580223322089c595000104463a18000821f1cbc000410b8e5a0002084c72b000104160088cbe8207004455941018022290a07fc01115b500f6008803c81fb004414f40fb802228e207cc01115a503de0088bae81df004465d40eb802232e2071c0111421038600889f281bf004452040d980220fa206bc01119c9035600883ee81a700445dc40d180222eea062c0111535030e0088bb6817f00445df40bd8022338a05cc011184902d60088c28815f004418940ab80220e82054c01115b902960088b38814300445ac409980222d7a045c01116b5020e0088c2c81030044678405d802233a202bc0111591010e0088c7880471d7400c4003a0ce008c001903f0086414c15289391d39010e00080110046000c81f804308725c6ca2180110822571c9eb86e31439010e03880828047416408182a72726414a001c0032052010c8298023010209b49c98e9c8047004400190290086414c02e84110046002c283920d27ae18dc26081050aaa) (q (ReplayFast.packedGroup 5 0x3a001c011000a000c044800a80230514000400b8002001407e8091001a002c00881a70026000c01c8123006a17b40a44011853a03f2005c0fd053a142c21c800501fa024400681a70026002c07c801101f5004e00680fd0232048c019400b800a1a8c0058003021202cc01486e3065200ac363818f0139000e07e809100060034054810100230ac4022400b800a03f400681230462006a002c0010006051405e40038022002c0028003003a004c05b80d68027001400e80110eb60172001c049000a03f4009800b002218ac006801d01be02e4099810f0272005c351804b056601e400a80750a3e547c2e0800313b2070c012401581d610e482b4005803a00140058011002a00663ae8a78802b02dc00a40178022007400a400583560024009800d000a012c03c800e8027004402f801f0031002e000801100e2002c5c4875d0141002e0058011001a004c00c800100e22e246bb805d015a04c417a80ed0fe21f241598016803f01c43ae80fe80271d7400e8011024a00440068119003e012405c813101da1fcc429810f009649cc12a818a8023004c07e875d001a004c5878657002203f40108b7900f2068a010c0fd016e54aa009c00d008e024414e8e72801b004c3ae8019002600840068071012500360069589002500360178145056200b45f48c0b012217e4018829d0ed22fa44d29727001900c60168be90122004c5a28079056203c4a82804e805b1d74009400d801a287a015d7551281004e00980c3003b01c40004013818a01cc07e809100260294095861b10fe214c3078227001601e414e89a504aa0372009c01d017e030c017814501a61c7c0158037018a030c0a280d30cae17e434e80fd002600c4428887d110615ac30b863501ee09340bc802d01c604e449c812f1d45004e07e8111021600f40298012806f024407e403181fa15fc4d2800d2e4e038a016c6a30186031407e86eb2eaa195c315809100f23d7c9ae8439099623da010c6cf005d004e0368030800300bc000813102290006017803f01fa00a401e852b0b0a00dc10480010116004c10980410242024407794b301ad00060168037041200fc07e8029007a1614295803b009a035c3538fab0002036c02140018d4e043c0888029011a0ca406780010286179c12981b50b960082026c0fd0432024402040378eb600ea016c03b007e00dc016403f8eba00ea007c1ef001d009e0058026807700a401b803f0106020401e810f007500fe08a80370ec6549c636852b0b0a043c088801900c201e40468019171e04fc10980ed00821fc421180910f9236d412c86a51f2e00fa01dc01901fa044401d86f5009a) (ReplayFast.packedGroup 2 0x7400081a7000a001c21c800d000604e4007800901220024099800a801f000400280070872000c0078a57004e01fc03d86a3056201e40158f5e801f04e4048800d0262415c1588022800b000c00c8139119a01f40028139119a001c21c8003001707bc80940058006003414e81ef00aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32278 : (runProg 6 (evenMask 217) (s32278,get4 s32278 0) p32278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h90 h94 h100 h106 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,Z7063,(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R (R Z4920 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5405 u90 90),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z6194,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3783,(R Z7195 u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨Z1051,(R Z5055 u127 127),Z1051,Z1051⟩,⟨Z1834,(R Z5526 u100 100),Z1834,Z1834⟩,⟨(R u117 Z2752 117),Z6728,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4188 u84 84) u127 127),(R Z7401 u80 80),(R u7 Z344 7)⟩,⟨Z1207,(R (R Z5147 u84 84) u127 127),Z1207,Z1207⟩,⟨(R u71 Z2018 71),(R (R Z5662 u100 100) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),Z6800,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z572 12),(R Z4490 u100 100),Z7593,(R u12 Z572 12)⟩,⟨(R u12 Z1400 12),(R Z5291 u127 127),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2244,(R (R Z5788 u106 106) u127 127),Z2244,Z2244⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3647,Z7085,(R u65 Z23 65)⟩,⟨Z897,Z4952,Z897,Z897⟩,⟨(R u65 Z1704 65),(R Z5433 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u116 116),Z6370,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z268,Z3854,Z7217,Z268⟩,⟨(R Z1099 u54 54),(R (R (R Z5078 u84 84) u90 90) u106 106),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1902,(R Z5585 u127 127),Z1902,Z1902⟩,⟨(R u126 Z2812 126),Z6745,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4279 u90 90),(R Z7452 u80 80),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5171 u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2071 112),(R Z5696 u100 100),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3030 57),Z6821,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z646,Z4547,(R Z7703 u116 116),Z646⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5324 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5827 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,Z6913,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R Z7126 u116 116),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z4985,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1763 u106 106),Z5461,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2658,Z6570,Z2658,Z2658⟩⟩,⟨⟨Z298,Z4063,Z7262,Z298⟩,⟨(R Z1127 u94 94),(R Z5097 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1951,(R Z5608 u106 106),Z1951,Z1951⟩,⟨(R u117 Z2852 117),Z6761,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z493,Z4372,Z7502,Z493⟩,⟨Z1346,(R Z5205 u90 90),Z1346,Z1346⟩,⟨(R Z2160 u58 58),Z5723,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3107,Z6845,Z3107,Z3107⟩⟩,⟨⟨Z696,(R Z4647 u127 127),Z7763,Z696⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5352 u90 90) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z5954,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3503,Z6947,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z7158,Z88⟩,⟨Z983,(R Z5018 u106 106),Z983,Z983⟩,⟨Z1817,Z5496,Z1817,Z1817⟩,⟨Z2675,(R Z6682 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z328 71),(R Z4119 u127 127),Z7307,(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5125 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,(R Z5631 u127 127),Z1977,Z1977⟩,⟨Z2920,(R Z6782 u80 80),Z2920,Z2920⟩⟩,⟨⟨(R u12 Z552 12),Z4439,(R Z7550 u116 116),(R u12 Z552 12)⟩,⟨Z1381,(R (R Z5248 u100 100) u106 106),Z1381,Z1381⟩,⟨Z2224,(R Z5756 u106 106),Z2224,Z2224⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6864,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4727 u127 127),(R Z7806 u116 116),(R u7 Z725 7)⟩,⟨Z1585,(R (R Z5376 u90 90) u106 106),Z1585,Z1585⟩,⟨Z2438,Z6074,Z2438,Z2438⟩,⟨Z3546,Z7039,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R Z7069 u80 80),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4931,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5410 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6226 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z194,Z3799,(R (R Z7200 u80 80) u116 116),Z194⟩,⟨(R u117 Z1058 117),(R (R Z5061 u84 84) u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1838,(R Z5541 u127 127),Z1838,Z1838⟩,⟨(R u117 Z2761 117),Z6732,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4243,(R (R Z7409 u80 80) u116 116),(R u71 Z366 71)⟩,⟨Z1222,(R (R Z5152 u84 84) u106 106),Z1222,Z1222⟩,⟨(R u71 Z2023 71),(R (R Z5669 u100 100) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6804 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,(R Z4495 u100 100),Z7601,Z620⟩,⟨(R u12 Z1404 12),(R Z5302 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2251 12),(R Z5795 u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3656,Z7090,(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z4958,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1723,Z5440,Z1723,Z1723⟩,⟨(R Z2612 u116 116),Z6390,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z284,Z3863,Z7234,Z284⟩,⟨Z1103,(R (R Z5083 u84 84) u90 90),Z1103,Z1103⟩,⟨(R u117 Z1911 117),(R Z5590 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z2818 126),(R Z6749 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,(R Z4303 u90 90),(R (R Z7466 u80 80) u116 116),Z440⟩,⟨(R u121 Z1274 121),(R (R Z5182 u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R Z5705 u100 100),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6826,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z651,(R Z4583 u106 106),Z7734,Z651⟩,⟨Z1447,(R Z5337 u90 90),Z1447,Z1447⟩,⟨Z2332,(R Z5836 u127 127),Z2332,Z2332⟩,⟨Z3449,Z6923,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,Z7132,(R u1 Z45 1)⟩,⟨Z971,(R Z4991 u100 100),Z971,Z971⟩,⟨Z1773,(R Z5465 u106 106),Z1773,Z1773⟩,⟨(R Z2662 u116 116),Z6602,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4074 u100 100),Z7268,(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5102 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1962,(R Z5614 u106 106),Z1962,Z1962⟩,⟨(R u117 Z2863 117),Z6766,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z535,Z4392,Z7512,Z535⟩,⟨Z1364,Z5213,Z1364,Z1364⟩,⟨Z2198,Z5738,Z2198,Z2198⟩,⟨(R (R Z3123 u116 116) u128 128),Z6849,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z703 u94 94),Z4687,Z7771,(R Z703 u94 94)⟩,⟨Z1557,(R (R Z5358 u90 90) u100 100),Z1557,Z1557⟩,⟨Z2412,Z5974,Z2412,Z2412⟩,⟨Z3512,(R Z6957 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3753,Z7166,(R u7 (R u1 Z101 1) 7)⟩,⟨Z987,Z5024,Z987,Z987⟩,⟨Z1822,(R Z5502 u127 127),Z1822,Z1822⟩,⟨Z2679,(R Z6710 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z332 71),(R Z4132 u84 84),(R Z7318 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5129 u84 84) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),(R Z5642 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6786 u80 80),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z556 12),Z4452,Z7568,(R u12 Z556 12)⟩,⟨Z1387,Z5262,Z1387,Z1387⟩,⟨Z2230,(R Z5762 u106 106),Z2230,Z2230⟩,⟨Z3322,Z6871,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),(R Z4732 u127 127),(R Z7815 u116 116),(R u71 Z748 71)⟩,⟨(R Z1601 u127 127),(R (R (R Z5381 u90 90) u106 106) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u112 Z2482 112),Z6130,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3551,Z7043,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R Z7073 u80 80),(R u1 Z14 1)⟩,⟨Z866,(R Z4939 u90 90),Z866,Z866⟩,⟨(R u65 Z1689 65),(R (R Z5417 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z6310 u80 80),Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,Z7205,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R Z5067 u84 84),Z1070,Z1070⟩,⟨Z1844,(R Z5558 u127 127),Z1844,Z1844⟩,⟨(R (R u117 Z2769 117) u125 125),Z6737,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z387,(R Z4252 u127 127),(R Z7426 u80 80),Z387⟩,⟨(R Z1229 u84 84),(R Z5157 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2053,(R Z5675 u100 100),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6808,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z626,(R Z4507 u100 100),Z7614,Z626⟩,⟨(R u12 Z1408 12),(R Z5312 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u12 Z2258 12),Z5808,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3388,Z6898,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,Z7094,(R u65 Z31 65)⟩,⟨Z926,Z4966,Z926,Z926⟩,⟨Z1734,(R Z5445 u100 100),Z1734,Z1734⟩,⟨Z2623,Z6506,Z2623,Z2623⟩⟩,⟨⟨Z288,Z3875,Z7249,Z288⟩,⟨Z1112,(R Z5088 u84 84),Z1112,Z1112⟩,⟨Z1925,(R Z5596 u100 100),Z1925,Z1925⟩,⟨Z2832,Z6753,Z2832,Z2832⟩⟩,⟨⟨(R u12 Z456 12),Z4316,Z7489,(R u12 Z456 12)⟩,⟨(R u121 Z1280 121),(R Z5190 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R Z5712 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),Z6834,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z657,Z4599,Z7743,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5342 u90 90) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),(R Z5856 u127 127),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3458,(R Z6932 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,Z7146,(R u65 Z65 65)⟩,⟨Z975,(R Z4997 u100 100),Z975,Z975⟩,⟨Z1790,Z5473,Z1790,Z1790⟩,⟨Z2667,Z6618,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z319 71),(R Z4084 u106 106),(R Z7288 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R Z5115 u84 84) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,Z5619,Z1968,Z1968⟩,⟨Z2884,Z6771,Z2884,Z2884⟩⟩,⟨⟨(R Z543 u76 76),Z4416,Z7518,(R Z543 u76 76)⟩,⟨Z1372,(R Z5221 u127 127),Z1372,Z1372⟩,⟨Z2213,Z5744,Z2213,Z2213⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6853,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4692 u127 127),(R Z7780 u116 116),(R u7 Z710 7)⟩,⟨Z1574,(R (R Z5363 u90 90) u106 106),Z1574,Z1574⟩,⟨(R Z2425 u48 48),Z6002,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3524,Z6972,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,Z7174,(R u71 (R u65 Z127 65) 71)⟩,⟨Z992,Z5034,Z992,Z992⟩,⟨Z1826,(R Z5509 u100 100),Z1826,Z1826⟩,⟨Z2683,(R Z6716 u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z336 7),(R Z4168 u84 84),(R Z7341 u116 116),(R u7 Z336 7)⟩,⟨Z1184,(R (R Z5135 u84 84) u100 100),Z1184,Z1184⟩,⟨(R u7 Z1995 7),(R Z5651 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R (R Z6791 u80 80) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z560 12),(R Z4470 u100 100),Z7581,(R u12 Z560 12)⟩,⟨Z1391,(R Z5268 u106 106),Z1391,Z1391⟩,⟨Z2235,(R Z5774 u106 106),Z2235,Z2235⟩,⟨Z3337,(R Z6879 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z782 u48 48),(R Z4907 u84 84),(R Z7828 u116 116),(R Z782 u48 48)⟩,⟨(R Z1605 u127 127),(R Z5387 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6146,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨Z3568,Z7049,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z7078 u80 80),(R u65 Z19 65)⟩,⟨Z879,(R Z4947 u90 90),Z879,Z879⟩,⟨(R u65 Z1698 65),Z5426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6342 u80 80) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,Z7212,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R (R Z5073 u84 84) u90 90),Z1082,Z1082⟩,⟨(R Z1895 u53 53),(R Z5576 u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6741,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4266 u90 90) u100 100),(R Z7446 u80 80),(R u65 Z421 65)⟩,⟨(R Z1233 u84 84),(R (R Z5164 u84 84) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u112 Z2058 112),(R Z5685 u100 100),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3020 57),Z6815,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z632,Z4530,Z7639,Z632⟩,⟨Z1412,(R Z5318 u90 90),Z1412,Z1412⟩,⟨Z2295,(R Z5815 u127 127),Z2295,Z2295⟩,⟨Z3430,Z6903,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3675,Z7098,Z35⟩,⟨Z942,Z4980,Z942,Z942⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5452 u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2652,Z6538,Z2652,Z2652⟩⟩,⟨⟨Z294,Z4055,Z7254,Z294⟩,⟨Z1121,(R (R Z5092 u84 84) u106 106),Z1121,Z1121⟩,⟨(R (R Z1945 u46 46) u54 54),Z5602,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2848 u53 53),Z6757,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4336,Z7497,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1312 u58 58),(R Z5195 u90 90),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2131 u106 106),Z5717,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z6840,Z3071,Z3071⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4631,(R Z7752 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1490,(R Z5347 u90 90),Z1490,Z1490⟩,⟨(R Z2347 u125 125),Z5866,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,(R Z6938 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7153,(R u65 Z69 65)⟩,⟨Z979,(R Z5011 u127 127),Z979,Z979⟩,⟨(R Z1813 u100 100),Z5482,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2671,Z6634,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z324 71),Z4103,(R Z7296 u80 80),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5119 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1973,Z5626,Z1973,Z1973⟩,⟨Z2897,Z6776,Z2897,Z2897⟩⟩,⟨⟨(R u12 Z548 12),(R Z4423 u100 100),Z7541,(R u12 Z548 12)⟩,⟨Z1376,Z5241,Z1376,Z1376⟩,⟨Z2220,(R Z5751 u127 127),Z2220,Z2220⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6858,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4707 u127 127),Z7798,(R u7 Z719 7)⟩,⟨Z1580,(R Z5371 u90 90),Z1580,Z1580⟩,⟨(R u112 Z2429 112),Z6030,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3531,(R Z6990 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3776,(R Z7189 u80 80),(R u12 Z161 12)⟩,⟨Z1044,(R Z5046 u127 127),Z1044,Z1044⟩,⟨Z1830,Z5518,Z1830,Z1830⟩,⟨Z2689,Z6722,Z2689,Z2689⟩⟩,⟨⟨(R u7 Z340 7),(R Z4183 u84 84),(R Z7375 u116 116),(R u7 Z340 7)⟩,⟨Z1197,(R Z5139 u84 84),Z1197,Z1197⟩,⟨(R u71 Z2010 71),(R Z5657 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6796,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u12 Z565 12),(R Z4477 u100 100),Z7589,(R u12 Z565 12)⟩,⟨Z1395,(R (R Z5276 u106 106) u127 127),Z1395,Z1395⟩,⟨Z2239,(R Z5781 u106 106),Z2239,Z2239⟩,⟨Z3357,(R Z6886 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z823 1),(R Z4912 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1623,(R Z5394 u90 90),Z1623,Z1623⟩,⟨(R u57 Z2509 57),(R Z6162 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7056,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,Z7064,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4921 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5406 u90 90),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),Z6202,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3784,(R Z7197 u80 80),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u117 Z1053 117),(R Z5056 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1835,(R Z5530 u100 100),Z1835,Z1835⟩,⟨(R u117 Z2755 117),(R Z6729 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4211,(R Z7402 u80 80),(R u71 Z361 71)⟩,⟨Z1210,(R (R Z5148 u84 84) u106 106),Z1210,Z1210⟩,⟨(R u71 Z2019 71),(R (R Z5663 u100 100) u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6801,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R Z4491 u100 100),Z7594,Z599⟩,⟨Z1401,Z5298,Z1401,Z1401⟩,⟨Z2245,Z5790,Z2245,Z2245⟩,⟨Z3376,Z6891,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,Z7086,(R u65 Z24 65)⟩,⟨Z909,Z4953,Z909,Z909⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨(R Z2608 u116 116),Z6374,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z269,Z3859,Z7223,Z269⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5079 u84 84) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u117 Z1903 117),(R Z5586 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z2813 126),(R Z6746 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4280 u90 90),(R (R Z7459 u80 80) u116 116),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z5178 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2072,(R (R Z5697 u100 100) u127 127),Z2072,Z2072⟩,⟨(R u57 Z3031 57),Z6822,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z647,(R Z4556 u106 106),(R Z7716 u116 116),Z647⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5325 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2321 u61 61),Z5830,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,Z6918,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7128,(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z4986,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1764 u100 100) u106 106),Z5462,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2659,Z6574,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z306 7),Z4064,(R Z7263 u116 116),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),(R Z5099 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1952,(R Z5609 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2854 117),(R Z6762 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4376 u100 100),Z7503,(R u12 Z500 12)⟩,⟨Z1349,(R Z5206 u90 90),Z1349,Z1349⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5724 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6846 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4648 u127 127),(R Z7764 u116 116),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1499 u125 125),(R (R (R Z5353 u90 90) u100 100) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u112 Z2390 112) 126),Z5958,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3505,Z6948,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R Z7161 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z984,(R Z5019 u106 106),Z984,Z984⟩,⟨Z1819,Z5497,Z1819,Z1819⟩,⟨Z2676,(R Z6694 u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z329 71),(R Z4120 u127 127),Z7308,(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R Z5126 u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),Z5638,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6783 u80 80),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z553 12),Z4447,Z7558,(R u12 Z553 12)⟩,⟨Z1384,(R Z5249 u100 100),Z1384,Z1384⟩,⟨Z2225,(R Z5758 u106 106),Z2225,Z2225⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6865,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4728 u127 127),Z7808,(R u71 Z742 71)⟩,⟨Z1590,(R (R Z5377 u90 90) u106 106),Z1590,Z1590⟩,⟨Z2440,(R Z6094 u116 116),Z2440,Z2440⟩,⟨Z3547,Z7040,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3610,(R Z7070 u80 80),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),Z4934,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R (R Z5411 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6238,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3818,Z7202,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z5063 u84 84) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1839,(R Z5542 u106 106),Z1839,Z1839⟩,⟨(R u117 Z2764 117),(R Z6733 u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z367 71),Z4247,(R Z7412 u80 80),(R u71 Z367 71)⟩,⟨Z1223,(R (R Z5154 u84 84) u106 106),Z1223,Z1223⟩,⟨Z2030,(R (R Z5670 u100 100) u106 106),Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6805,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,(R Z4502 u100 100),(R Z7603 u116 116),Z621⟩,⟨Z1405,Z5305,Z1405,Z1405⟩,⟨(R u12 Z2252 12),Z5802,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3658,Z7091,(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4963,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1724,Z5441,Z1724,Z1724⟩,⟨Z2613,(R Z6394 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z285,Z3864,Z7244,Z285⟩,⟨Z1105,(R (R Z5085 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u117 Z1914 117),(R Z5592 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2825,Z6750,Z2825,Z2825⟩⟩,⟨⟨Z450,(R Z4307 u90 90),(R Z7469 u80 80),Z450⟩,⟨(R u121 Z1276 121),(R Z5184 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),(R (R Z5706 u100 100) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z6829,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R Z4584 u106 106),Z7736,Z652⟩,⟨Z1461,(R (R Z5339 u90 90) u127 127),Z1461,Z1461⟩,⟨Z2334,(R Z5837 u127 127),Z2334,Z2334⟩,⟨Z3451,Z6925,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,Z7133,(R u65 Z62 65)⟩,⟨Z972,(R (R Z4992 u100 100) u106 106),Z972,Z972⟩,⟨Z1787,(R Z5470 u106 106),Z1787,Z1787⟩,⟨(R Z2663 u116 116),Z6606,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4079,(R Z7270 u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5107 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1963,(R Z5615 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2864 117),Z6767,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z538,Z4400,Z7513,Z538⟩,⟨Z1368,Z5214,Z1368,Z1368⟩,⟨Z2207,Z5740,Z2207,Z2207⟩,⟨(R u126 Z3204 126),Z6850,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4688,(R Z7774 u116 116),(R (R Z704 u80 80) u94 94)⟩,⟨Z1560,(R (R Z5360 u90 90) u100 100),Z1560,Z1560⟩,⟨Z2413,Z5986,Z2413,Z2413⟩,⟨Z3515,Z6960,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R Z7168 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z988,Z5030,Z988,Z988⟩,⟨Z1823,Z5506,Z1823,Z1823⟩,⟨Z2680,Z6713,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z333 71),(R Z4136 u84 84),Z7320,(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R (R Z5130 u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z5645,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6788 u80 80),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),Z4459,(R Z7576 u116 116),(R u12 Z557 12)⟩,⟨Z1388,Z5265,Z1388,Z1388⟩,⟨Z2232,(R Z5765 u106 106),Z2232,Z2232⟩,⟨Z3326,Z6874,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),(R Z4904 u84 84),Z7823,(R u71 Z749 71)⟩,⟨(R Z1602 u127 127),(R Z5382 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u112 Z2485 112),Z6134,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3563,Z7044,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7074 u80 80),(R u1 Z15 1)⟩,⟨Z875,(R (R Z4940 u90 90) u100 100),Z875,Z875⟩,⟨(R u65 Z1692 65),(R Z5419 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6318 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,Z7206,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5070 u84 84),Z1076,Z1076⟩,⟨Z1871,Z5564,Z1871,Z1871⟩,⟨(R (R u117 Z2770 117) u125 125),Z6738,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4256 u90 90),(R (R Z7442 u80 80) u116 116),(R u1 Z398 1)⟩,⟨(R Z1230 u84 84),(R Z5159 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2054 u48 48),(R Z5677 u100 100),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6809,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z628,(R Z4508 u100 100),Z7623,Z628⟩,⟨Z1409,(R Z5314 u90 90),Z1409,Z1409⟩,⟨(R u12 Z2262 12),Z5809,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3390,(R Z6899 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z7095,(R u65 Z32 65)⟩,⟨Z938,Z4976,Z938,Z938⟩,⟨Z1735,(R Z5448 u100 100),Z1735,Z1735⟩,⟨Z2632,Z6518,Z2632,Z2632⟩⟩,⟨⟨Z289,Z3880,Z7250,Z289⟩,⟨Z1114,(R Z5089 u84 84),Z1114,Z1114⟩,⟨Z1928,(R (R Z5597 u100 100) u127 127),Z1928,Z1928⟩,⟨Z2834,Z6754,Z2834,Z2834⟩⟩,⟨⟨Z459,(R Z4322 u100 100),Z7490,Z459⟩,⟨(R Z1282 u90 90),(R (R Z5191 u84 84) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2123 121),(R Z5714 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),Z6835,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,Z4603,(R Z7746 u116 116),Z663⟩,⟨Z1484,(R Z5343 u90 90),Z1484,Z1484⟩,⟨(R Z2344 u125 125),Z5860,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3469,(R Z6933 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,Z7147,(R u65 Z66 65)⟩,⟨Z976,(R Z5000 u100 100),Z976,Z976⟩,⟨Z1791,Z5476,Z1791,Z1791⟩,⟨Z2668,(R Z6622 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),Z4087,(R Z7293 u80 80),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5116 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1969,Z5622,Z1969,Z1969⟩,⟨Z2885,Z6772,Z2885,Z2885⟩⟩,⟨⟨(R Z544 u76 76),(R Z4419 u127 127),(R Z7520 u116 116),(R Z544 u76 76)⟩,⟨Z1373,(R Z5234 u127 127),Z1373,Z1373⟩,⟨Z2216,Z5745,Z2216,Z2216⟩,⟨(R u64 Z3221 64),(R Z6854 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4699,(R Z7789 u116 116),(R u7 Z713 7)⟩,⟨Z1575,(R Z5365 u90 90),Z1575,Z1575⟩,⟨(R Z2426 u48 48),Z6010,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3527,Z6978,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7179,Z141⟩,⟨Z994,(R Z5035 u127 127),Z994,Z994⟩,⟨Z1827,(R Z5511 u106 106),Z1827,Z1827⟩,⟨Z2684,Z6718,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),Z7363,(R u7 Z337 7)⟩,⟨Z1191,(R (R Z5136 u84 84) u100 100),Z1191,Z1191⟩,⟨(R u7 Z1996 7),(R Z5652 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6793,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4472 u100 100),Z7584,(R u12 Z561 12)⟩,⟨Z1392,(R Z5271 u106 106),Z1392,Z1392⟩,⟨Z2236,(R Z5776 u106 106),Z2236,Z2236⟩,⟨Z3351,(R Z6881 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z811,(R Z4908 u84 84),(R Z7830 u116 116),Z811⟩,⟨Z1606,(R (R Z5389 u90 90) u127 127),Z1606,Z1606⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6150,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨Z3569,(R Z7051 u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R (R Z7080 u80 80) u116 116),(R u65 Z20 65)⟩,⟨Z882,(R Z4949 u90 90),Z882,Z882⟩,⟨(R u65 Z1700 65),Z5428,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6354,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3837,(R Z7213 u116 116),Z247⟩,⟨Z1088,(R (R Z5075 u84 84) u90 90),Z1088,Z1088⟩,⟨(R Z1897 u53 53),Z5579,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6742,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4274 u90 90) u106 106),(R Z7448 u80 80),(R u65 Z422 65)⟩,⟨(R Z1234 u84 84),(R Z5166 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2059,(R (R Z5686 u100 100) u127 127),Z2059,Z2059⟩,⟨(R u57 Z3021 57),(R Z6816 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z635,Z4531,Z7693,Z635⟩,⟨(R u12 Z1413 12),(R Z5319 u90 90),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2310,(R Z5816 u127 127),Z2310,Z2310⟩,⟨Z3433,Z6904,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,Z7102,(R u1 Z36 1)⟩,⟨Z943,(R Z4981 u106 106),Z943,Z943⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5453 u100 100) u127 127),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2655,Z6542,Z2655,Z2655⟩⟩,⟨⟨Z295,(R Z4058 u90 90),(R Z7255 u116 116),Z295⟩,⟨(R Z1123 u94 94),(R Z5093 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5605,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2849 u53 53),Z6758,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4340,Z7498,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5198 u90 90) u106 106),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2151,Z5719,Z2151,Z2151⟩,⟨(R u64 Z3077 64),Z6841,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4643,Z7753,(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5349 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z5867 u127 127),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3498,(R Z6939 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7154,(R u65 Z70 65)⟩,⟨Z980,(R Z5013 u106 106),Z980,Z980⟩,⟨(R Z1814 u100 100),Z5485,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2672,Z6638,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z325 71),Z4112,(R Z7298 u80 80),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5121 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1974,Z5627,Z1974,Z1974⟩,⟨Z2907,(R Z6779 u80 80),Z2907,Z2907⟩⟩,⟨⟨(R u12 Z549 12),Z4427,(R Z7544 u116 116),(R u12 Z549 12)⟩,⟨Z1377,Z5244,Z1377,Z1377⟩,⟨Z2221,(R Z5752 u127 127),Z2221,Z2221⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6859,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4708 u127 127),Z7799,(R u7 Z720 7)⟩,⟨Z1581,(R (R Z5372 u90 90) u127 127),Z1581,Z1581⟩,⟨(R u112 Z2431 112),Z6054,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3533,(R Z7007 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z164,Z3778,(R Z7192 u80 80),Z164⟩,⟨(R Z1046 u53 53),Z5048,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1831,Z5519,Z1831,Z1831⟩,⟨Z2691,Z6724,Z2691,Z2691⟩⟩,⟨⟨(R u7 Z341 7),(R Z4184 u84 84),(R Z7398 u80 80),(R u7 Z341 7)⟩,⟨Z1200,(R Z5140 u84 84),Z1200,Z1200⟩,⟨(R u71 Z2012 71),(R Z5658 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),Z6797,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4478 u100 100),Z7590,(R u12 Z566 12)⟩,⟨Z1396,Z5277,Z1396,Z1396⟩,⟨Z2240,(R (R Z5782 u106 106) u127 127),Z2240,Z2240⟩,⟨Z3359,Z6887,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),(R Z4913 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,(R Z5395 u90 90),Z1637,Z1637⟩,⟨(R Z2530 u53 53),Z6166,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3575,Z7059,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7066 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4922,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5407 u90 90) u127 127),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6214,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3789,(R Z7198 u80 80),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1054,(R Z5058 u84 84),Z1054,Z1054⟩,⟨Z1836,(R (R Z5531 u100 100) u127 127),Z1836,Z1836⟩,⟨(R u117 Z2757 117),Z6730,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4219,(R Z7403 u80 80),(R u71 Z363 71)⟩,⟨Z1212,(R (R Z5149 u84 84) u106 106),Z1212,Z1212⟩,⟨(R u71 Z2021 71),(R (R Z5666 u100 100) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6802,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,(R Z4492 u100 100),(R Z7595 u116 116),Z609⟩,⟨(R u12 Z1402 12),Z5300,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2246 12),Z5791,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,Z7087,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4956 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1714,Z5437,Z1714,Z1714⟩,⟨(R Z2610 u116 116),Z6382,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z270,Z3860,(R Z7225 u116 116),Z270⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5080 u84 84) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 Z1905 117),(R (R Z5588 u100 100) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z2815 126),Z6747,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4283 u90 90),(R Z7461 u80 80),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),(R Z5180 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2076 112),(R Z5700 u100 100),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3032 57),Z6823,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z649,(R Z4570 u106 106),(R Z7725 u116 116),Z649⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5326 u90 90) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2325,(R Z5831 u127 127),Z2325,Z2325⟩,⟨Z3445,Z6919,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,Z7129,(R u1 Z42 1)⟩,⟨(R Z968 u84 84),Z4989,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1765,(R Z5463 u127 127),Z1765,Z1765⟩,⟨(R Z2660 u116 116),Z6586,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4068,Z7265,(R u7 Z309 7)⟩,⟨Z1129,(R Z5100 u84 84),Z1129,Z1129⟩,⟨Z1954,(R Z5611 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2855 117),(R Z6764 u80 80),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4384 u106 106),Z7508,(R u12 Z503 12)⟩,⟨Z1358,(R (R Z5207 u90 90) u127 127),Z1358,Z1358⟩,⟨(R (R Z2162 u46 46) u58 58),Z5730,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6847,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4676,(R Z7768 u116 116),(R (R Z701 u80 80) u94 94)⟩,⟨Z1553,(R (R Z5354 u90 90) u100 100),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z5962,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3506,Z6949,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,Z7163,(R u7 (R u1 Z99 1) 7)⟩,⟨Z985,(R (R Z5020 u106 106) u127 127),Z985,Z985⟩,⟨Z1820,(R Z5498 u127 127),Z1820,Z1820⟩,⟨Z2677,Z6698,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z330 71),(R Z4124 u84 84),Z7309,(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R Z5127 u84 84) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),Z5640,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6784 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z554 12),Z4448,(R Z7559 u116 116),(R u12 Z554 12)⟩,⟨Z1385,(R Z5252 u100 100),Z1385,Z1385⟩,⟨Z2226,(R Z5759 u106 106),Z2226,Z2226⟩,⟨Z3318,Z6866,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),(R Z4730 u127 127),(R Z7810 u116 116),(R u71 Z745 71)⟩,⟨Z1591,(R (R Z5379 u90 90) u106 106),Z1591,Z1591⟩,⟨(R Z2453 u127 127),Z6114,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3548,Z7041,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3611,(R Z7071 u80 80),(R u1 Z12 1)⟩,⟨Z859,(R Z4936 u127 127),Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5415 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6286 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3822,Z7203,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5064 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1842,(R Z5548 u106 106),Z1842,Z1842⟩,⟨(R (R u117 Z2766 117) u125 125),Z6734,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,(R Z7413 u80 80),(R u71 Z370 71)⟩,⟨Z1224,(R (R Z5155 u84 84) u106 106),Z1224,Z1224⟩,⟨Z2042,(R (R (R Z5671 u100 100) u106 106) u127 127),Z2042,Z2042⟩,⟨(R u121 Z2963 121),Z6806,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,(R Z4503 u100 100),Z7608,Z623⟩,⟨(R u12 Z1406 12),Z5310,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2256,Z5804,Z2256,Z2256⟩,⟨Z3385,Z6896,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,Z7092,(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4964,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1726,(R Z5442 u127 127),Z1726,Z1726⟩,⟨Z2619,Z6410,Z2619,Z2619⟩⟩,⟨⟨Z286,Z3866,(R Z7246 u116 116),Z286⟩,⟨Z1106,(R (R Z5086 u84 84) u90 90),Z1106,Z1106⟩,⟨Z1919,(R Z5593 u100 100),Z1919,Z1919⟩,⟨Z2830,Z6751,Z2830,Z2830⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4311 u90 90) u127 127),(R (R Z7472 u80 80) u116 116),(R u12 Z452 12)⟩,⟨(R u121 Z1277 121),(R Z5185 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R (R Z5707 u100 100) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),Z6830,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z653,(R (R Z4587 u106 106) u127 127),(R Z7739 u116 116),Z653⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5340 u90 90) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z5854,Z2336,Z2336⟩,⟨Z3454,Z6926,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R Z7135 u116 116),(R u65 Z63 65)⟩,⟨Z973,(R Z4993 u100 100),Z973,Z973⟩,⟨Z1788,(R Z5471 u106 106),Z1788,Z1788⟩,⟨(R Z2664 u116 116),Z6610,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4082 u106 106),(R Z7276 u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5109 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1965,(R (R Z5616 u106 106) u127 127),Z1965,Z1965⟩,⟨(R Z2876 u127 127),Z6768,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4404,Z7515,(R Z540 u76 76)⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨Z2210,Z5741,Z2210,Z2210⟩,⟨(R u126 Z3205 126),Z6851,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,(R Z4689 u127 127),Z7777,Z705⟩,⟨Z1563,(R (R Z5361 u90 90) u100 100),Z1563,Z1563⟩,⟨Z2418,Z5990,Z2418,Z2418⟩,⟨Z3517,Z6961,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3755,(R Z7170 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,Z5031,Z989,Z989⟩,⟨Z1824,(R Z5507 u127 127),Z1824,Z1824⟩,⟨Z2681,Z6714,Z2681,Z2681⟩⟩,⟨⟨Z334,(R Z4140 u84 84),Z7322,Z334⟩,⟨(R u71 Z1175 71),(R (R Z5132 u84 84) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),(R Z5646 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z6789 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z558 12),Z4463,Z7578,(R u12 Z558 12)⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨Z2233,(R Z5766 u106 106),Z2233,Z2233⟩,⟨Z3327,Z6875,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4905 u84 84) u90 90),Z7824,(R u71 Z751 71)⟩,⟨(R Z1603 u127 127),(R Z5384 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u112 Z2491 112),Z6138,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3564,Z7045,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3621,(R Z7075 u80 80),(R u1 Z17 1)⟩,⟨Z877,(R Z4944 u90 90),Z877,Z877⟩,⟨(R u65 Z1694 65),(R Z5421 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6322 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,Z7207,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z5071 u84 84),Z1077,Z1077⟩,⟨Z1893,(R Z5565 u127 127),Z1893,Z1893⟩,⟨(R (R u117 Z2771 117) u125 125),Z6739,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4260 u90 90),(R Z7444 u80 80),(R u65 Z415 65)⟩,⟨(R Z1231 u84 84),(R Z5160 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2055 u48 48),(R Z5678 u100 100),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3018,Z6811,Z3018,Z3018⟩⟩,⟨⟨Z629,(R (R Z4510 u100 100) u127 127),(R Z7628 u116 116),Z629⟩,⟨(R u12 Z1410 12),(R (R Z5315 u90 90) u100 100),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u112 Z2274 112),(R Z5810 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3425,Z6900,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,Z7096,(R u65 Z33 65)⟩,⟨Z940,(R Z4978 u127 127),Z940,Z940⟩,⟨Z1744,(R Z5449 u100 100),Z1744,Z1744⟩,⟨Z2635,(R Z6526 u116 116),Z2635,Z2635⟩⟩,⟨⟨Z292,Z3881,Z7252,Z292⟩,⟨Z1115,(R (R Z5090 u84 84) u100 100),Z1115,Z1115⟩,⟨Z1931,(R Z5598 u106 106),Z1931,Z1931⟩,⟨Z2842,Z6755,Z2842,Z2842⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4331 u106 106),Z7491,(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5192 u84 84) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R Z5715 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R Z6837 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4616,Z7749,(R (R Z675 u30 30) u46 46)⟩,⟨Z1485,(R Z5344 u90 90),Z1485,Z1485⟩,⟨(R Z2345 u125 125),(R Z5861 u127 127),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3472,(R Z6934 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,Z7148,(R u65 Z67 65)⟩,⟨Z977,(R (R Z5001 u100 100) u127 127),Z977,Z977⟩,⟨Z1803,Z5478,Z1803,Z1803⟩,⟨Z2669,Z6626,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z321 71),Z4091,(R Z7294 u80 80),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z5117 u84 84) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1971,Z5623,Z1971,Z1971⟩,⟨Z2888,Z6773,Z2888,Z2888⟩⟩,⟨⟨Z545,(R Z4420 u127 127),(R Z7529 u116 116),Z545⟩,⟨Z1374,(R Z5237 u106 106),Z1374,Z1374⟩,⟨Z2217,(R Z5746 u127 127),Z2217,Z2217⟩,⟨Z3231,Z6856,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z714 7),Z4703,Z7791,(R u7 Z714 7)⟩,⟨Z1578,(R Z5367 u90 90),Z1578,Z1578⟩,⟨Z2427,Z6014,Z2427,Z2427⟩,⟨Z3528,Z6982,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3774,Z7185,(R u12 Z156 12)⟩,⟨Z996,Z5044,Z996,Z996⟩,⟨Z1828,Z5512,Z1828,Z1828⟩,⟨Z2685,Z6719,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z338 7),(R Z4177 u84 84),Z7367,(R u7 Z338 7)⟩,⟨Z1193,(R (R (R Z5137 u84 84) u100 100) u127 127),Z1193,Z1193⟩,⟨(R u7 Z1997 7),(R (R Z5653 u100 100) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6794,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z4474 u100 100) u106 106),(R Z7586 u116 116),(R u12 Z563 12)⟩,⟨Z1393,(R Z5274 u106 106),Z1393,Z1393⟩,⟨Z2237,(R Z5777 u106 106),Z2237,Z2237⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4909 u84 84) u100 100),(R Z7844 u116 116),(R u1 Z814 1)⟩,⟨Z1611,(R Z5391 u90 90),Z1611,Z1611⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6154,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,⟨Z3570,Z7054,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7082,(R u65 Z21 65)⟩,⟨Z885,(R Z4950 u90 90),Z885,Z885⟩,⟨(R u65 Z1701 65),Z5429,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2593,Z6362,Z2593,Z2593⟩⟩,⟨⟨Z261,Z3840,Z7215,Z261⟩,⟨(R Z1097 u30 30),(R (R (R Z5076 u84 84) u90 90) u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1899,(R Z5580 u127 127),Z1899,Z1899⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6743,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4275 u90 90) u106 106),(R Z7449 u80 80),(R u65 Z424 65)⟩,⟨Z1235,(R Z5167 u84 84),Z1235,Z1235⟩,⟨(R u112 Z2064 112),(R Z5693 u100 100),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3022 57),Z6818,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z641,Z4535,(R Z7695 u116 116),Z641⟩,⟨(R u12 Z1414 12),(R Z5321 u90 90),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5825,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3437,Z6905,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,(R Z7105 u116 116),(R u1 Z38 1)⟩,⟨Z958,Z4982,Z958,Z958⟩,⟨(R Z1761 u100 100),Z5456,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2656,Z6554,Z2656,Z2656⟩⟩,⟨⟨Z296,(R Z4059 u90 90),Z7256,Z296⟩,⟨(R Z1124 u94 94),(R Z5094 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5606,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,Z6759,Z2850,Z2850⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4348,(R Z7499 u116 116),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5199 u90 90),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5720,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3089 64),Z6843,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z683,Z4644,Z7759,Z683⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5350 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R Z5868 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,(R Z6942 u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7155,(R u65 Z71 65)⟩,⟨Z981,(R Z5015 u106 106),Z981,Z981⟩,⟨(R Z1815 u100 100),Z5486,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2673,(R Z6646 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z326 71),Z4115,(R Z7300 u80 80),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5122 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1975,Z5629,Z1975,Z1975⟩,⟨Z2908,(R Z6780 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u12 Z550 12),(R Z4431 u106 106),Z7548,(R u12 Z550 12)⟩,⟨Z1378,Z5245,Z1378,Z1378⟩,⟨Z2222,(R Z5753 u106 106),Z2222,Z2222⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6860,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4723,Z7800,(R u7 Z722 7)⟩,⟨Z1582,(R (R Z5373 u90 90) u106 106),Z1582,Z1582⟩,⟨(R u112 Z2432 112),Z6062,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3534,Z7037,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3780,(R Z7193 u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1048 u53 53),Z5049,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1832,(R (R Z5522 u100 100) u106 106),Z1832,Z1832⟩,⟨(R u117 Z2748 117),Z6725,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4186 u84 84) u127 127),(R Z7399 u80 80),(R u7 Z342 7)⟩,⟨Z1203,(R Z5142 u84 84),Z1203,Z1203⟩,⟨(R u71 Z2013 71),(R Z5660 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),Z6798,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4480 u100 100),Z7591,(R u12 Z569 12)⟩,⟨(R u12 Z1397 12),Z5279,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2241,(R Z5786 u106 106),Z2241,Z2241⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),(R Z4915 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5396 u90 90) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),(R Z6174 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7061,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,(R Z7068 u80 80),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4927 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R Z5409 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6218,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3795,(R Z7199 u80 80),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u117 Z1056 117),(R Z5060 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨(R u117 Z2758 117),Z6731,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4235,(R Z7407 u80 80),(R u71 Z364 71)⟩,⟨Z1217,(R (R Z5151 u84 84) u106 106),Z1217,Z1217⟩,⟨(R u71 Z2022 71),(R (R Z5667 u100 100) u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6803,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z615,(R Z4494 u100 100),Z7596,Z615⟩,⟨Z1403,Z5301,Z1403,Z1403⟩,⟨Z2250,Z5793,Z2250,Z2250⟩,⟨Z3380,Z6893,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3653,Z7088,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4957,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1717,Z5438,Z1717,Z1717⟩,⟨Z2611,Z6386,Z2611,Z2611⟩⟩,⟨⟨Z271,Z3861,Z7227,Z271⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5082 u84 84) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1908,(R Z5589 u100 100),Z1908,Z1908⟩,⟨(R u126 Z2816 126),Z6748,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,(R Z4284 u90 90),(R Z7463 u80 80),Z436⟩,⟨(R u57 Z1248 57),(R Z5181 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u100 100),(R (R Z5701 u100 100) u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3033 57),Z6825,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z650,(R Z4571 u106 106),Z7733,Z650⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5331 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2330,Z5835,Z2330,Z2330⟩,⟨Z3446,Z6920,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,Z7130,(R u1 Z44 1)⟩,⟨Z969,(R Z4990 u127 127),Z969,Z969⟩,⟨Z1767,(R Z5464 u106 106),Z1767,Z1767⟩,⟨(R Z2661 u116 116),(R Z6594 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4071,Z7267,(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R Z5101 u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,(R Z5612 u106 106),Z1957,Z1957⟩,⟨Z2857,Z6765,Z2857,Z2857⟩⟩,⟨⟨Z519,Z4388,(R Z7510 u116 116),Z519⟩,⟨Z1363,(R Z5212 u106 106),Z1363,Z1363⟩,⟨Z2189,(R Z5731 u127 127),Z2189,Z2189⟩,⟨(R Z3120 u128 128),Z6848,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4683,Z7769,(R (R Z702 u80 80) u94 94)⟩,⟨Z1554,(R (R Z5357 u90 90) u100 100),Z1554,Z1554⟩,⟨Z2401,(R Z5970 u80 80),Z2401,Z2401⟩,⟨Z3509,Z6955,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R Z7165 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z5021,Z986,Z986⟩,⟨Z1821,Z5501,Z1821,Z1821⟩,⟨Z2678,(R Z6702 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z331 71),(R Z4131 u84 84),Z7311,(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),Z5641,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2928 u128 128),(R Z6785 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u12 Z555 12),Z4451,(R Z7566 u116 116),(R u12 Z555 12)⟩,⟨Z1386,(R Z5256 u100 100),Z1386,Z1386⟩,⟨Z2228,(R (R Z5760 u106 106) u127 127),Z2228,Z2228⟩,⟨Z3321,(R Z6867 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),(R Z4731 u127 127),(R Z7813 u116 116),(R u71 Z746 71)⟩,⟨Z1600,(R (R Z5380 u90 90) u106 106),Z1600,Z1600⟩,⟨(R u112 Z2481 112),Z6122,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3550,Z7042,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3612,(R Z7072 u80 80),(R u1 Z13 1)⟩,⟨Z864,(R Z4937 u90 90),Z864,Z864⟩,⟨Z1680,(R (R Z5416 u90 90) u127 127),Z1680,Z1680⟩,⟨Z2560,(R Z6294 u80 80),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,Z7204,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5065 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1843,(R (R Z5550 u106 106) u127 127),Z1843,Z1843⟩,⟨(R (R u117 Z2767 117) u125 125),Z6735,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4251 u127 127),(R (R Z7421 u80 80) u116 116),(R Z386 u80 80)⟩,⟨Z1228,(R (R (R Z5156 u84 84) u106 106) u127 127),Z1228,Z1228⟩,⟨(R Z2052 u48 48),(R Z5674 u100 100),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6807,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z625,(R Z4506 u100 100),Z7609,Z625⟩,⟨Z1407,(R Z5311 u127 127),Z1407,Z1407⟩,⟨(R u12 Z2257 12),(R Z5806 u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3386,Z6897,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R Z7093 u116 116),(R u65 Z30 65)⟩,⟨Z917,(R Z4965 u127 127),Z917,Z917⟩,⟨Z1729,(R (R Z5444 u100 100) u106 106),Z1729,Z1729⟩,⟨Z2620,(R Z6442 u116 116),Z2620,Z2620⟩⟩,⟨⟨Z287,Z3868,Z7248,Z287⟩,⟨Z1108,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1108,Z1108⟩,⟨Z1924,(R Z5595 u100 100),Z1924,Z1924⟩,⟨Z2831,Z6752,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4312 u90 90) u127 127),(R (R Z7481 u80 80) u116 116),(R u12 Z453 12)⟩,⟨(R u121 Z1279 121),(R (R Z5186 u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R Z5709 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z6832,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,Z4592,Z7741,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5341 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,⟨Z3456,Z6928,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,Z7145,(R u65 Z64 65)⟩,⟨Z974,(R Z4996 u100 100),Z974,Z974⟩,⟨Z1789,(R (R Z5472 u106 106) u127 127),Z1789,Z1789⟩,⟨Z2665,Z6614,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),(R Z4083 u106 106),(R Z7285 u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R Z5114 u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1966,Z5617,Z1966,Z1966⟩,⟨Z2878,Z6770,Z2878,Z2878⟩⟩,⟨⟨(R Z541 u76 76),Z4415,Z7516,(R Z541 u76 76)⟩,⟨Z1370,Z5219,Z1370,Z1370⟩,⟨Z2212,(R Z5742 u127 127),Z2212,Z2212⟩,⟨(R u126 Z3207 126),Z6852,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4691 u127 127),Z7778,(R u7 Z707 7)⟩,⟨Z1566,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1566,Z1566⟩,⟨(R Z2423 u48 48),Z5998,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3519,(R Z6969 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R Z7172 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z5033,Z990,Z990⟩,⟨Z1825,(R Z5508 u127 127),Z1825,Z1825⟩,⟨Z2682,Z6715,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4144 u84 84) u100 100),Z7323,(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5133 u84 84) u100 100),Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z5650,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z6790 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4467 u127 127),Z7579,(R u12 Z559 12)⟩,⟨Z1390,(R Z5267 u127 127),Z1390,Z1390⟩,⟨Z2234,(R (R Z5767 u106 106) u127 127),Z2234,Z2234⟩,⟨Z3328,(R Z6876 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z770 12),(R Z4906 u84 84),(R Z7825 u116 116),(R u12 Z770 12)⟩,⟨(R Z1604 u127 127),(R Z5385 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6142,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3566,Z7048,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7077 u80 80),(R u1 Z18 1)⟩,⟨Z878,(R Z4946 u90 90),Z878,Z878⟩,⟨(R u65 Z1695 65),Z5422,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u58 58),(R Z6330 u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,Z7211,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R (R Z5072 u84 84) u127 127),Z1079,Z1079⟩,⟨(R Z1894 u53 53),Z5575,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6740,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4264 u90 90),(R Z7445 u80 80),(R u65 Z418 65)⟩,⟨Z1232,(R Z5162 u84 84),Z1232,Z1232⟩,⟨(R Z2056 u48 48),(R (R Z5679 u100 100) u127 127),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3019 57),Z6814,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z631,Z4519,Z7633,Z631⟩,⟨(R u12 Z1411 12),(R (R Z5317 u90 90) u106 106),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),Z5814,(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3427,Z6901,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,Z7097,(R u65 Z34 65)⟩,⟨Z941,(R Z4979 u100 100),Z941,Z941⟩,⟨Z1757,(R Z5451 u100 100),Z1757,Z1757⟩,⟨Z2651,Z6534,Z2651,Z2651⟩⟩,⟨⟨Z293,(R Z4052 u84 84),Z7253,Z293⟩,⟨Z1118,(R Z5091 u84 84),Z1118,Z1118⟩,⟨Z1937,Z5600,Z1937,Z1937⟩,⟨Z2843,Z6756,Z2843,Z2843⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4332 u106 106),Z7494,(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5193 u90 90),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R (R Z5716 u106 106) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3069 u127 127),Z6839,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4620 u127 127),Z7750,(R (R Z676 u30 30) u46 46)⟩,⟨Z1487,(R Z5346 u90 90),Z1487,Z1487⟩,⟨(R Z2346 u125 125),(R Z5862 u127 127),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3475,(R Z6937 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R Z7150 u116 116),(R u65 Z68 65)⟩,⟨Z978,(R Z5002 u106 106),Z978,Z978⟩,⟨Z1805,(R Z5480 u127 127),Z1805,Z1805⟩,⟨Z2670,Z6630,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z322 71),Z4102,(R Z7295 u80 80),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5118 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1972,(R Z5624 u127 127),Z1972,Z1972⟩,⟨(R u64 Z2895 64),Z6774,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4422 u100 100),(R Z7537 u116 116),(R u12 Z547 12)⟩,⟨Z1375,Z5239,Z1375,Z1375⟩,⟨Z2219,Z5750,Z2219,Z2219⟩,⟨(R Z3237 u61 61),Z6857,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z716 7),Z4704,(R Z7792 u116 116),(R u7 Z716 7)⟩,⟨Z1579,(R Z5368 u90 90),Z1579,Z1579⟩,⟨(R u112 Z2428 112),(R Z6022 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3530,Z6988,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3775,(R Z7188 u80 80),(R u12 Z158 12)⟩,⟨Z1023,Z5045,Z1023,Z1023⟩,⟨Z1829,Z5516,Z1829,Z1829⟩,⟨Z2686,Z6720,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z339 7),(R Z4179 u84 84),(R Z7368 u116 116),(R u7 Z339 7)⟩,⟨Z1195,(R (R Z5138 u84 84) u106 106),Z1195,Z1195⟩,⟨(R u71 Z2007 71),(R Z5654 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6795,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4475 u100 100) u106 106),Z7588,(R u12 Z564 12)⟩,⟨Z1394,(R Z5275 u106 106),Z1394,Z1394⟩,⟨Z2238,(R (R Z5778 u106 106) u127 127),Z2238,Z2238⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4911 u84 84) u106 106),(R Z7846 u116 116),(R u1 Z817 1)⟩,⟨Z1614,(R Z5392 u90 90),Z1614,Z1614⟩,⟨Z2507,Z6158,Z2507,Z2507⟩,⟨Z3572,Z7055,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z7084,(R u65 Z22 65)⟩,⟨Z887,(R (R Z4951 u90 90) u127 127),Z887,Z887⟩,⟨(R u65 Z1703 65),(R Z5431 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z6366,Z2596,Z2596⟩⟩,⟨⟨Z267,Z3841,Z7216,Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5077 u84 84) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u117 Z1900 117),Z5584,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2809 126),Z6744,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4276 u90 90) u106 106),(R Z7450 u80 80),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5170 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2070 112),(R Z5695 u100 100),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3029 57),Z6820,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z644,Z4543,Z7701,Z644⟩,⟨Z1427,(R Z5322 u90 90),Z1427,Z1427⟩,⟨(R (R Z2319 u46 46) u61 61),Z5826,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3439,Z6906,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,Z7123,(R u1 Z39 1)⟩,⟨(R Z964 u84 84),Z4983,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5458,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2657,(R Z6562 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z297,(R Z4060 u90 90),Z7261,Z297⟩,⟨(R Z1126 u94 94),(R Z5096 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5607 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2851 u53 53),Z6760,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4364,Z7501,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1341,(R Z5200 u90 90),Z1341,Z1341⟩,⟨(R (R Z2159 u46 46) u58 58),Z5722,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z6844,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z687,(R Z4646 u127 127),(R Z7761 u116 116),Z687⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5351 u90 90) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),(R Z5872 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,Z6946,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z87,Z3737,(R Z7156 u116 116),Z87⟩,⟨Z982,(R Z5016 u106 106),Z982,Z982⟩,⟨(R Z1816 u100 100),(R Z5487 u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2674,(R Z6666 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z327 71),Z4116,(R Z7303 u80 80),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z5124 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1976,Z5630,Z1976,Z1976⟩,⟨Z2914,(R Z6781 u80 80),Z2914,Z2914⟩⟩,⟨⟨(R u12 Z551 12),Z4435,Z7549,(R u12 Z551 12)⟩,⟨Z1379,(R Z5246 u127 127),Z1379,Z1379⟩,⟨Z2223,(R Z5755 u106 106),Z2223,Z2223⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6861 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4724,(R Z7801 u116 116),(R u7 Z723 7)⟩,⟨Z1584,(R (R Z5374 u90 90) u106 106),Z1584,Z1584⟩,⟨(R u112 Z2434 112),Z6070,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3545,(R Z7038 u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3782,(R Z7194 u80 80),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1049 u53 53),Z5054,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1833,(R Z5523 u100 100),Z1833,Z1833⟩,⟨(R u117 Z2749 117),Z6727,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4187 u84 84) u127 127),(R Z7400 u80 80),(R u7 Z343 7)⟩,⟨Z1205,(R Z5146 u84 84),Z1205,Z1205⟩,⟨(R u71 Z2016 71),(R Z5661 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),Z6799,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4482 u100 100),Z7592,(R u12 Z570 12)⟩,⟨Z1398,Z5290,Z1398,Z1398⟩,⟨Z2242,(R (R Z5787 u106 106) u127 127),Z2242,Z2242⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),(R Z4919 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5403 u90 90),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6178,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,Z7062,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32278 ok32278)
