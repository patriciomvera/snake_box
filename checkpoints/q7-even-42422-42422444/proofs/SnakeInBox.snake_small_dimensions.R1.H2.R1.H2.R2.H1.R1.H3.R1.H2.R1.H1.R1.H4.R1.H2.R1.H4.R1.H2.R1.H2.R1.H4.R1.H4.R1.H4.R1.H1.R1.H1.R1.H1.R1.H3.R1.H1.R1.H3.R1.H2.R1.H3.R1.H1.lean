import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s25266 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85767007469592) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 1053962166686400556) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531272257522401300) (lf 6493929530858903093260) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16711876792) (lf 8781587036667273412678) (lf 16711876792) (lf 16711876792))) (node (node (lf 1663115) (lf 1035944469373550616) (lf 1663115) (lf 1663115)) (node (lf 1466515) (lf 1035947767908483124) (lf 1466515) (lf 1466515)) (node (lf 15101305051) (lf 7969741118750436147220) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 46732801122309) (lf 9371810766343270563868) (lf 46732801122309) (lf 46732801122309)) (node (lf 17114325151) (lf 1117012562409111628) (lf 17114325151) (lf 17114325151)) (node (lf 15772442787) (lf 108861718052886) (lf 15772442787) (lf 15772442787)) (lf 3252619)) (node (node (lf 990879889489035404) (lf 1117015860944044072) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 981897982089117834) (lf 7674521149379438624776) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773485231) (lf 7674728331454972461094) (lf 140203773485231) (lf 140203773485231)) (lf 119852807585803))) (node (node (node (lf 1597579) (lf 131948911853592) (lf 1597579) (lf 1597579)) (node (lf 10994466657705893576714) (lf 1144046255204073516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 52232641372183) (lf 828752500785184780) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 1302667) (lf 1035951066443415576) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 1144042956669141044) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424395685918) (lf 7674728321559367811092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3195211)) (node (node (lf 84023517546408279781031942) (lf 9371954881531346681884) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115221553312) (lf 1035947767908483158) (lf 106115221553312) (lf 106115221553312)) (node (lf 135805726941383) (lf 7231916398394055458848) (lf 135805726941383) (lf 135805726941383)) (lf 9059893259)) (node (node (lf 12819095703) (lf 136347495333932) (lf 12819095703) (lf 12819095703)) (node (lf 7449747535) (lf 7969732104954111623176) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107217) (lf 891813893100847152) (lf 132507192107217) (lf 132507192107217)) (lf 123154362794036))) (node (node (node (lf 10000375941) (lf 5100699672) (lf 10000375941) (lf 10000375941)) (node (lf 11879702699) (lf 981890277923356724) (lf 11879702699) (lf 11879702699)) (node (lf 6510288981) (lf 108861046964236) (lf 6510288981) (lf 6510288981)) (lf 3211535)) (node (node (lf 5435957257) (lf 819740897712635932) (lf 5435957257) (lf 5435957257)) (node (lf 136352328261814) (lf 981884780365398070) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 6125039690877872898070) (lf 53332690018337) (lf 53332690018337)) (lf 3359067)) (node (node (lf 84628054144109948558278664) (lf 5100699688) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 5704884293) (lf 9150666050922397696102) (lf 5704884293) (lf 5704884293)) (node (lf 131407411962027) (lf 118757993938976) (lf 131407411962027) (lf 131407411962027)) (lf 119855827861528)) (node (node (lf 106113677893777) (lf 1008911876090232876) (lf 106113677893777) (lf 106113677893777)) (node (lf 1712209) (lf 891813890416492552) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 1071964475802632260) (lf 2023635) (lf 2023635)) (lf 1008906378532012043))) (node (node (node (lf 2751537157) (lf 1008911876090232856) (lf 2751537157) (lf 2751537157)) (node (lf 62125695639569) (lf 116554004594740) (lf 62125695639569) (lf 62125695639569)) (node (lf 1794139) (lf 7674539170375017906196) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 1812111379) (lf 85767678754844) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956087) (lf 1008911876090413120) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709622460577) (lf 7674638250666331865110) (lf 123709622460577) (lf 123709622460577)) (lf 3391851)) (node (node (lf 18143888236557) (lf 105558888153128) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973270597) (lf 6493920521460625080328) (lf 5973270597) (lf 5973270597)) (node (lf 69826572574799) (lf 107763145932836) (lf 69826572574799) (lf 69826572574799)) (lf 1116978477548142603)) (node (node (lf 11476983971) (lf 981901273039798316) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 108860778528776) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 114361960628286) (lf 7986667575) (lf 7986667575)) (lf 123154362794070)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913683047514136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1035951066443415596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510330785989) (lf 6272586616372495335436) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826438225983) (lf 130855172161606) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81000834017446539126980612) (lf 1144030862041055256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 1144034160575987764) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 96766955749396) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 117108525670533) (lf 1144000075715411996) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592305) (lf 1080990361923141708) (lf 4362592305) (lf 4362592305)) (node (lf 15839543492) (lf 7969930271034297679894) (lf 15839543492) (lf 15839543492)) (lf 3449251)) (node (node (lf 6375612447) (lf 1144046255204073512) (lf 6375612447) (lf 6375612447)) (node (lf 8634058124478159274122) (lf 6125039683181291503624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762366017710) (lf 8191246172719034187814) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 128649974349835))) (node (node (node (lf 7158066364012550996100) (lf 5100634136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 954863182198259764) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511405016791359471638) (lf 91268860657676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3514795)) (node (node (lf 1433735) (lf 1053968763756265496) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 864791189114060854) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862863) (lf 7969885233938512265236) (lf 140202833862863) (lf 140202833862863)) (lf 3490125)) (node (node (lf 100066162565254) (lf 105557411594280) (lf 100066162565254) (lf 100066162565254)) (node (lf 6644359235) (lf 1117015860944044118) (lf 6644359235) (lf 6644359235)) (node (lf 1071983720075411622) (lf 891813892027105312) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9060024344)) (node (node (lf 53328528793629) (lf 954863182198259756) (lf 53328528793629) (lf 53328528793629)) (node (lf 6375989319) (lf 7305658325498614562824) (lf 6375989319) (lf 6375989319)) (node (lf 132507124990160) (lf 7674737344151785357360) (lf 132507124990160) (lf 132507124990160)) (lf 128649974415371))) (node (node (node (lf 13221666949) (lf 123151745187864) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 1080969471201902644) (lf 11745452199) (lf 11745452199)) (node (lf 5973385241) (lf 122055186694156) (lf 5973385241) (lf 5973385241)) (lf 3326223)) (node (node (lf 9731940489) (lf 85767678689308) (lf 9731940489) (lf 9731940489)) (node (lf 12013887643) (lf 9150566945342316298294) (lf 12013887643) (lf 12013887643)) (node (lf 1585320401457315872) (lf 7969714098252183502870) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490139)) (node (node (lf 10330573015638421438472) (lf 123151745187880) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1630279) (lf 9372063014101892137072) (lf 1630279) (lf 1630279)) (node (lf 1071986469458493610) (lf 7969741127546529169444) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 126452897726488)) (node (node (lf 864779649745649808) (lf 1116998268757737516) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436448785) (lf 999900281473581064) (lf 5436448785) (lf 5436448785)) (node (lf 1728691) (lf 13289062470) (lf 1728691) (lf 1728691)) (lf 119855827861580))) (node (node (node (lf 79174032212100) (lf 1116998268757737496) (lf 79174032212100) (lf 79174032212100)) (node (lf 105564995960976) (lf 1053958868151468084) (lf 105564995960976) (lf 105564995960976)) (node (lf 1558297154224209946) (lf 7305631310497920057364) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211553)) (node (node (lf 14161191059) (lf 1053928081825628188) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719070564040734) (lf 8486511185782886891584) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1013431976446263456) (lf 891813891356016662) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3285391)) (node (node (lf 2214830093) (lf 119852807847976) (lf 2214830093) (lf 2214830093)) (node (lf 5973270537) (lf 7453151213295266594824) (lf 5973270537) (lf 5973270537)) (node (lf 132507192090855) (lf 8191327236412815376420) (lf 132507192090855) (lf 132507192090855)) (lf 3489988619)) (node (node (lf 15235113123) (lf 1080980466318344236) (lf 15235113123) (lf 15235113123)) (node (lf 5839151123) (lf 114358336749576) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 108864805060676) (lf 17114783975) (lf 17114783975)) (lf 136347495612427)))) (node (node (node (node (lf 1335429) (lf 1144000075715018776) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1144037459110920236) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510330671253) (lf 7674539165976971395084) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310257855) (lf 122059347443786) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85771571798154) (lf 128649974693912) (lf 85771571798154) (lf 85771571798154)) (node (lf 11437260579116744491030) (lf 1117015860944044084) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825498701915) (lf 936849887495585812) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 116558232961156) (lf 9150539909450900865052) (lf 116558232961156) (lf 116558232961156)) (node (lf 1441187619047604256) (lf 1053958868151484500) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15839297700) (lf 122055857782806) (lf 15839297700) (lf 15839297700)) (lf 3219847)) (node (node (lf 6375858207) (lf 5100699692) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 7453205256490795139080) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372022478413690945710) (lf 114360350015526) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 100059182432267))) (node (node (node (lf 1409392645) (lf 123151745122328) (lf 1409392645) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 1035927976698888244) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426882133) (lf 828759097855049740) (lf 66526426882133) (lf 66526426882133)) (lf 3227913)) (node (node (lf 1695919) (lf 864776894657396764) (lf 1695919) (lf 1695919)) (node (lf 9076626847213796245654) (lf 8633941017687197483062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621479630) (lf 8191264177221939052564) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3424597)) (node (node (lf 48929945346069) (lf 119852807585832) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235326147) (lf 8486511200076538052698) (lf 15235326147) (lf 15235326147)) (node (lf 1925227) (lf 1071957877122252832) (lf 1925227) (lf 1925227)) (lf 9328558104)) (node (node (lf 53330676293661) (lf 1053942375476805676) (lf 53330676293661) (lf 53330676293661)) (node (lf 14966989007) (lf 6494019600652427411464) (lf 14966989007) (lf 14966989007)) (node (lf 132506990543024) (lf 891817192172601406) (lf 132506990543024) (lf 132506990543024)) (lf 136347495333899))) (node (node (node (lf 73735) (lf 136347495333912) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 5771984948) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769369) (lf 828744804740546580) (lf 66526963769369) (lf 66526963769369)) (lf 3227927)) (node (node (lf 10805715081) (lf 1053928081825562652) (lf 10805715081) (lf 10805715081)) (node (lf 11946770586) (lf 9371999931821271629878) (lf 11946770586) (lf 11946770586)) (node (lf 123710025212113) (lf 6493992586751244533782) (lf 123710025212113) (lf 123710025212113)) (lf 3408225)) (node (node (lf 10537361555) (lf 136347495333928) (lf 10537361555) (lf 10537361555)) (node (lf 6912925767) (lf 828739306377019400) (lf 6912925767) (lf 6912925767)) (node (lf 1941739) (lf 93469494558756) (lf 1941739) (lf 1941739)) (lf 139647037456408)) (node (node (lf 1008911880453062800) (lf 119852807847980) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 132506252353743) (lf 7305793433487435923464) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 972891881070067792) (lf 8121147495) (lf 8121147495)) (lf 126452897726540))) (node (node (node (lf 9664798852) (lf 123151745384472) (lf 9664798852) (lf 9664798852)) (node (lf 1080969475564880016) (lf 119852807929908) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610245066907) (lf 6125057704176870785044) (lf 122610245066907) (lf 122610245066907)) (lf 3260709)) (node (node (lf 12013756563) (lf 7822239228152575868956) (lf 12013756563) (lf 12013756563)) (node (lf 17114341567) (lf 8855491103254022799424) (lf 17114341567) (lf 17114341567)) (node (lf 1892579) (lf 12349259798) (lf 1892579) (lf 1892579)) (lf 3441009)) (node (node (lf 88521223397517) (lf 136347495530536) (lf 88521223397517) (lf 88521223397517)) (node (lf 5973352457) (lf 81372987424776) (lf 5973352457) (lf 5973352457)) (node (lf 140203907735783) (lf 7305703377987562766374) (lf 140203907735783) (lf 140203907735783)) (lf 9060401192)) (node (node (lf 10773096719422698307588) (lf 123151745466412) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698569923) (lf 130851011411976) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 114362363281476) (lf 206716307161176) (lf 206716307161176)) (lf 1080987064931844192)))) (node (node (node (node (lf 1335431) (lf 5100601368) (lf 1335431) (lf 1335431)) (node (lf 1333088032240467976) (lf 1080992560946429996) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 990909030104334484) (lf 7305631306099873546252) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204243140798) (lf 122059750096976) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1187975) (lf 1008926169741606936) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503480342) (lf 1117019159478976564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701855) (lf 7453340371076686266388) (lf 69825498701855) (lf 69825498701855)) (lf 3227975)) (node (node (lf 30238650343447) (lf 9150566931048665137180) (lf 30238650343447) (lf 30238650343447)) (node (lf 869299194036617376) (lf 8486484175180238897236) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13208400242012121219142) (lf 87971265249306) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408255)) (node (node (lf 14966595743) (lf 123151745187884) (lf 14966595743) (lf 14966595743)) (node (lf 1495239061920055308) (lf 6272631650169745866760) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 202317723713584) (lf 7969786166841337839658) (lf 202317723713584) (lf 202317723713584)) (lf 5100699659))) (node (node (node (lf 9463472261) (lf 136347495268376) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 1144014369366392884) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 909828289194442764) (lf 53332287348761) (lf 53332287348761)) (lf 3195149)) (node (node (lf 3288473613) (lf 1035913683047612444) (lf 3288473613) (lf 3288473613)) (node (lf 12886417590) (lf 1008906378532192310) (lf 12886417590) (lf 12886417590)) (node (lf 1144037465621381278) (lf 114359142055956) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3359063)) (node (node (lf 18143619751945) (lf 136347495268392) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161633475) (lf 9150621011627589025888) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545428901930) (lf 7969885240535582031904) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 116553869885451)) (node (node (lf 87046201075363972919820304) (lf 105558217064492) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 16040714443) (lf 7969786148149640167432) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 909834889216999492) (lf 811091) (lf 811091)) (lf 100064618528822))) (node (node (node (lf 1122439) (lf 981884780365135896) (lf 1122439) (lf 1122439)) (node (lf 35737416605737) (lf 128649974612020) (lf 35737416605737) (lf 35737416605737)) (node (lf 15034163412) (lf 7969669061156398088212) (lf 15034163412) (lf 15034163412)) (lf 3408153)) (node (node (lf 14027071633) (lf 819740897712701468) (lf 14027071633) (lf 14027071633)) (node (lf 434221) (lf 1080969471202000960) (lf 434221) (lf 434221)) (node (lf 123710025113761) (lf 91269531746326) (lf 123710025113761) (lf 123710025113761)) (lf 3359079)) (node (node (lf 14698111123) (lf 981884780365135912) (lf 14698111123) (lf 14698111123)) (node (lf 126457193447558) (lf 5682263782215928414216) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826572574827) (lf 96768029491236) (lf 69826572574827) (lf 69826572574827)) (lf 954848888546885643)) (node (node (lf 11208532131) (lf 131948912148524) (lf 11208532131) (lf 11208532131)) (node (lf 131955422773392) (lf 107761266884616) (lf 131955422773392) (lf 131955422773392)) (node (lf 8523800663) (lf 1071975470918910040) (lf 8523800663) (lf 8523800663)) (lf 981901273039798283))) (node (node (node (lf 614411) (lf 139646433067032) (lf 614411) (lf 614411)) (node (lf 1499315) (lf 131948912230452) (lf 1499315) (lf 1499315)) (node (lf 999920078253867162) (lf 7969732111551181389844) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424553)) (node (node (lf 29139004497941) (lf 8486367050803601473564) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200686117039) (lf 123151745466444) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772475619) (lf 7969876227838769135638) (lf 15772475619) (lf 15772475619)) (lf 3359091)) (node (node (lf 720662262378037388) (lf 136347495612456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 6493929528659879837704) (lf 1663051) (lf 1663051)) (node (lf 140203773485287) (lf 936849888703545382) (lf 140203773485287) (lf 140203773485287)) (lf 3490021387)) (node (node (lf 30239724199971) (lf 136347495612460) (lf 30239724199971) (lf 30239724199971)) (node (lf 46734814781461) (lf 7674512144379207122956) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 111063962566726) (lf 136905775325369) (lf 136905775325369)) (lf 85764859985944))))) (node (node (node (node (node (lf 286725) (lf 954848888546885656) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 1080983764853276716) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510599237843) (lf 7969669056758351577100) (lf 121510599237843) (lf 121510599237843)) (node (lf 1941725) (lf 8191327255104513048646) (lf 1941725) (lf 1941725))) (node (node (lf 1155085) (lf 1053958868151468056) (lf 1155085) (lf 1155085)) (node (lf 3557187605) (lf 1053962166686400564) (lf 3557187605) (lf 3557187605)) (node (lf 14832853205) (lf 91269397528596) (lf 14832853205) (lf 14832853205)) (lf 3391797)) (node (node (lf 83417800140907063963435012) (lf 1008892084881031196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 140200551833759) (lf 1035951066443415628) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906660549) (lf 7674755344256643710998) (lf 15906660549) (lf 15906660549)) (lf 3375481)) (node (node (lf 2214846491) (lf 1080990361923141672) (lf 2214846491) (lf 2214846491)) (node (lf 1053955576127045770) (lf 7969669054559328321544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203773452495) (lf 7969876236634862157862) (lf 140203773452495) (lf 140203773452495)) (lf 123151745122315))) (node (node (node (lf 1335443) (lf 136347495235608) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 1144050653250650156) (lf 11745452195) (lf 11745452195)) (node (lf 65426780905495) (lf 7969732107153134878732) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 1433739) (lf 1080987063388209176) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 1117024657037197364) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195727) (lf 7969876226739257507860) (lf 123710025195727) (lf 123710025195727)) (lf 3391821)) (node (node (lf 819742003734659206) (lf 9150638988642703196188) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 1117012562409111638) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 7674638256163890004000) (lf 135805726941351) (lf 135805726941351)) (lf 9060024331)) (node (node (lf 14966579351) (lf 139646432870444) (lf 14966579351) (lf 14966579351)) (node (lf 5302214727) (lf 90169080578056) (lf 5302214727) (lf 5302214727)) (node (lf 132507192107185) (lf 972878686393663536) (lf 132507192107185) (lf 132507192107185)) (lf 123154631229492))) (node (node (node (lf 11074117765) (lf 116553870114840) (lf 11074117765) (lf 11074117765)) (node (lf 11879702695) (lf 1008911876090232884) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 111060070252556) (lf 66526963769429) (lf 66526963769429)) (lf 3244303)) (node (node (lf 3288604689) (lf 864776894657429532) (lf 3288604689) (lf 3288604689)) (node (lf 16644571321) (lf 1008906378532274230) (lf 16644571321) (lf 16644571321)) (node (lf 53332689952801) (lf 828750302432985110) (lf 53332689952801) (lf 53332689952801)) (lf 3391835)) (node (node (lf 10330573015638421454868) (lf 116553870114856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14295802051) (lf 9372063008604333998182) (lf 14295802051) (lf 14295802051)) (node (lf 131407411765419) (lf 122056528871456) (lf 131407411765419) (lf 131407411765419)) (lf 119852807421963)) (node (node (lf 123705863938193) (lf 1035933474257109036) (lf 123705863938193) (lf 123705863938193)) (node (lf 7583965263) (lf 909828288926007304) (lf 7583965263) (lf 7583965263)) (node (lf 2023603) (lf 936857586492899398) (lf 2023603) (lf 2023603)) (lf 105562176667712))) (node (node (node (lf 2751602697) (lf 1035933474257109016) (lf 2751602697) (lf 2751602697)) (node (lf 91880723694654925561987088) (lf 981901273039798324) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909840411) (lf 84672327663636) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 10134659219) (lf 981870486713958428) (lf 10134659219) (lf 10134659219)) (node (lf 69823216672815) (lf 1080969471202082880) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714764496) (lf 7969786155846221561878) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3441003)) (node (node (lf 15944730714125) (lf 981890277923356712) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294601) (lf 828743704423596040) (lf 4765294601) (lf 4765294601)) (node (lf 69826572574767) (lf 108862657576996) (lf 69826572574767) (lf 69826572574767)) (lf 2953117703)) (node (node (lf 12013854883) (lf 1008922871206674476) (lf 12013854883) (lf 12013854883)) (node (lf 6107603027) (lf 111059801817096) (lf 6107603027) (lf 6107603027)) (node (lf 17114800375) (lf 7674737355146901635140) (lf 17114800375) (lf 17114800375)) (lf 123151745466379)))) (node (node (node (node (lf 1106053) (lf 1053928081825431576) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 1053965465221333036) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510599237829) (lf 7231817308207136849932) (lf 121510599237829) (lf 121510599237829)) (node (lf 1720444884563640414) (lf 7969930299621600002122) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 702640716170477700) (lf 119852807929880) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 30239992635415) (lf 1035951066443415604) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832803997) (lf 855785094202769428) (lf 14832803997) (lf 14832803997)) (lf 3424567)) (node (node (lf 85771907383428) (lf 8486457122796149047324) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592289) (lf 1117024657037197388) (lf 4362592289) (lf 4362592289)) (node (lf 15839543460) (lf 8191291199919214952470) (lf 15839543460) (lf 15839543460)) (lf 3473785)) (node (node (lf 4228112411) (lf 1144050653250650152) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921925) (lf 828750301493461000) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855513644349823500462) (lf 108862791794726) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 131948911886347))) (node (node (node (lf 1089541) (lf 116553870049304) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 100061329932340) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777753) (lf 828755799320117260) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 1695879) (lf 1117021358502264856) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 864791189785149494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862815) (lf 108861583835156) (lf 140202833862815) (lf 140202833862815)) (lf 3342673)) (node (node (lf 819742003734659206) (lf 5100634152) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13356277955) (lf 1144040757645852758) (lf 13356277955) (lf 13356277955)) (node (lf 1108012517094375590) (lf 936849888300892192) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9060057112)) (node (node (lf 35736342732825) (lf 100061329932332) (lf 35736342732825) (lf 35736342732825)) (node (lf 7449862223) (lf 7674593206973476683784) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990128) (lf 108863462883376) (lf 132507124990128) (lf 132507124990128)) (lf 128652189450292))) (node (node (node (lf 13221798021) (lf 126450682724376) (lf 13221798021) (lf 13221798021)) (node (lf 12819226795) (lf 1116998268757737524) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865689) (lf 5903633724897170210836) (lf 66526426865689) (lf 66526426865689)) (lf 3195157)) (node (node (lf 10805715085) (lf 981870486713892892) (lf 10805715085) (lf 10805715085)) (node (lf 12752142506) (lf 8855446061760190873654) (lf 12752142506) (lf 12752142506)) (node (lf 1585320401457250336) (lf 87970996813846) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3318163)) (node (node (lf 1269787) (lf 126450682724392) (lf 1269787) (lf 1269787)) (node (lf 5839052867) (lf 6051162634893771505672) (lf 5839052867) (lf 5839052867)) (node (lf 1062978719843958954) (lf 91270471270436) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 131950455947288)) (node (node (lf 1008894837821505680) (lf 1144019866924613676) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 62128917192781) (lf 12349145096) (lf 62128917192781) (lf 62128917192781)) (node (lf 135255098540210) (lf 936859785516154954) (lf 135255098540210) (lf 135255098540210)) (lf 119852807847947))) (node (node (node (lf 79174032212100) (lf 1144019866924613656) (lf 79174032212100) (lf 79174032212100)) (node (lf 131954281685166) (lf 1080980466318344244) (lf 131954281685166) (lf 131954281685166)) (node (lf 1558295504352788506) (lf 7674566191972782178324) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244321)) (node (node (lf 10403111059) (lf 1080949679992504348) (lf 10403111059) (lf 10403111059)) (node (lf 12953575607) (lf 8855446067257749012544) (lf 12953575607) (lf 12953575607)) (node (lf 1013430876934635680) (lf 936849887629803542) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309935)) (node (node (lf 1946329101) (lf 123151745384488) (lf 1946329101) (lf 1946329101)) (node (lf 5973352517) (lf 7674512142180183867400) (lf 5973352517) (lf 5973352517)) (node (lf 140203907735787) (lf 122056797306916) (lf 140203907735787) (lf 140203907735787)) (lf 100064618266664)) (node (node (lf 8338730055520019054755) (lf 1117009263874179116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698586323) (lf 8191327221019652587528) (lf 14698586323) (lf 14698586323)) (node (lf 17114783927) (lf 111063828348996) (lf 17114783927) (lf 17114783927)) (lf 1008926169741606923)))) (node (node (node (node (lf 1597573) (lf 2953117720) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 1053968763756265516) (lf 26940786663433) (lf 26940786663433)) (node (lf 990910679573217476) (lf 84671790792716) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140203773386943) (lf 130855440597066) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85771370446980) (lf 131948912230424) (lf 85771370446980) (lf 85771370446980)) (node (lf 11437512784544503578662) (lf 1144037459110920244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690001999) (lf 972878684514615316) (lf 53332690001999) (lf 53332690001999)) (lf 3506497)) (node (node (lf 954848892909928580) (lf 9371900838335818137628) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 1080980466318360660) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 7231844337501482516506) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 10805829787) (lf 116553870114860) (lf 10805829787) (lf 10805829787)) (node (lf 1495239061920104516) (lf 7674566185375712411656) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 8191327237512327004198) (lf 1974385) (lf 1974385)) (lf 105557411659783))) (node (node (node (lf 2483134469) (lf 126450682658840) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1053942375476805684) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 7969786150348663422988) (lf 48934106603545) (lf 48934106603545)) (lf 3260681)) (node (node (lf 7600842271574581133446) (lf 85767007567900) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651826838) (lf 8855301946572114755638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 111060607123476) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3473749)) (node (node (lf 18143619768329) (lf 123151745122344) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 9150621008329054142554) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801099) (lf 104464342564896) (lf 61030076801099) (lf 61030076801099)) (lf 100064618266648)) (node (node (lf 53330676293657) (lf 1080963973643681836) (lf 53330676293657) (lf 53330676293657)) (node (lf 16040730831) (lf 828755799051681800) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 936853188446388286) (lf 974947) (lf 974947)) (lf 139646432870411))) (node (node (node (lf 188423) (lf 139646432870424) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 119852807847988) (lf 16040583343) (lf 16040583343)) (node (lf 8120901657) (lf 7231799298206673846292) (lf 8120901657) (lf 8120901657)) (lf 3277079)) (node (node (lf 11879456905) (lf 1080949679992438812) (lf 11879456905) (lf 11879456905)) (node (lf 532533) (lf 9372026953419035902006) (lf 532533) (lf 532533)) (node (lf 123710025212065) (lf 90170020102166) (lf 123710025212065) (lf 123710025212065)) (lf 3440993)) (node (node (lf 120407060603027) (lf 139646432870440) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821735768159698950) (lf 7453115184498247565320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974509) (lf 828759099465662500) (lf 1974509) (lf 1974509)) (lf 85765396856843)) (node (node (lf 1335331) (lf 123151745384492) (lf 1335331) (lf 1335331)) (node (lf 132506252353681) (lf 7674728314962298044424) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147479) (lf 999913478834339920) (lf 8121147479) (lf 8121147479)) (lf 131950455947340))) (node (node (node (lf 106507) (lf 126450682920984) (lf 106507) (lf 106507)) (node (lf 131954281685136) (lf 123151745466420) (lf 131954281685136) (lf 131954281685136)) (node (lf 122610245001371) (lf 6272631656766815633428) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 14161240211) (lf 819740899860201500) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372719) (lf 981901273039798348) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925347) (lf 1071957876451164182) (lf 1925347) (lf 1925347)) (lf 3457393)) (node (node (lf 121506840682651) (lf 981901273039798312) (lf 121506840682651) (lf 121506840682651)) (node (lf 1477229061658427460) (lf 5903633718300100444168) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 132507192058063) (lf 7969786164642314584102) (lf 132507192058063) (lf 132507192058063)) (lf 123154362794024)) (node (node (lf 11074289796) (lf 126450683002924) (lf 11074289796) (lf 11074289796)) (node (lf 14698569875) (lf 7231790286609372577804) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 8191327254005001420868) (lf 25233924214) (lf 25233924214)) (lf 1117015861950873696)))) (node (node (node (node (lf 1597575) (lf 116553870016536) (lf 1597575) (lf 1597575)) (node (lf 1333091880732508168) (lf 1117021358502264876) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 990910679573102740) (lf 7453205258689818394636) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140203706269886) (lf 8781650092559614853200) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1302673) (lf 1035947767908483096) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 1144040757645852724) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451415) (lf 104463537258516) (lf 69825364451415) (lf 69825364451415)) (lf 3408201)) (node (node (lf 47832447000599) (lf 8486511165991677591580) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115624272048) (lf 9150566961834990714964) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 882806692369694746) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441023)) (node (node (lf 10671579287) (lf 126450682724396) (lf 10671579287) (lf 10671579287)) (node (lf 1695823) (lf 6493992579054663139336) (lf 1695823) (lf 1695823)) (node (lf 1657386792661942320) (lf 96768432144426) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 116553870114827))) (node (node (node (lf 10000343173) (lf 139646432804888) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 105558217064500) (lf 4228243495) (lf 4228243495)) (node (lf 8120901719) (lf 936849886958714892) (lf 8120901719) (lf 8120901719)) (lf 3244301)) (node (node (lf 5435957261) (lf 1053928081825529884) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 1080963973643862070) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144036915530023070) (lf 118757188632596) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408215)) (node (node (lf 48930482233365) (lf 139646432804904) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235375299) (lf 9371981940512506298464) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164155175485482) (lf 108862389141536) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 9060401176)) (node (node (lf 106113677910173) (lf 954868679756480556) (lf 106113677910173) (lf 106113677910173)) (node (lf 14966972615) (lf 96766150443016) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 936856486981271620) (lf 679987) (lf 679987)) (lf 100061329932299))) (node (node (node (lf 1237127) (lf 1008906378532012056) (lf 1237127) (lf 1237127)) (node (lf 62125695672361) (lf 131948912148532) (lf 62125695672361) (lf 62125695672361)) (node (lf 16644776148) (lf 82473304375316) (lf 16644776148) (lf 16644776148)) (lf 3424537)) (node (node (lf 14027202705) (lf 864776894657495068) (lf 14027202705) (lf 14027202705)) (node (lf 434205) (lf 954868679890862144) (lf 434205) (lf 434205)) (node (lf 123709890961617) (lf 6494019608349008805910) (lf 123709890961617) (lf 123709890961617)) (lf 3408231)) (node (node (lf 8043492070650799079562) (lf 1008906378532012072) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 126457663250566) (lf 5903624711100845686792) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856929871) (lf 891813892295540772) (lf 62129856929871) (lf 62129856929871)) (lf 85767678558219)) (node (node (lf 11476967587) (lf 136347495530540) (lf 11476967587) (lf 11476967587)) (node (lf 1080987069898670224) (lf 7674737322161552801800) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800631) (lf 14899675230) (lf 8523800631) (lf 8523800631)) (lf 1008922873824018516))) (node (node (node (lf 1155211) (lf 116554004594712) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 136347495612468) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253801626) (lf 6494001592850987663380) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457321)) (node (node (lf 46731190542357) (lf 8633941003393546321948) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200686117023) (lf 139646433149004) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007363) (lf 107762206408726) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 990879889489084564) (lf 1035947767908483112) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 58829979623499) (lf 828744803935240200) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994831) (lf 972878685722574886) (lf 131407411994831) (lf 131407411994831)) (lf 105557411594251)) (node (node (lf 56628003266595) (lf 139646433148972) (lf 56628003266595) (lf 56628003266595)) (node (lf 1531272257522516036) (lf 81373255860236) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712122584) (lf 7969930297422576746566) (lf 16712122584) (lf 16712122584)) (lf 85765396856856))))) (node (node (node (node (node (lf 286739) (lf 85767678558232) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 1117012562409111596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307530437) (lf 82472767504396) (lf 119311307530437) (lf 119311307530437)) (node (lf 1933532) (lf 118760544075846) (lf 1933532) (lf 1933532))) (node (node (lf 42334217805837) (lf 1080980466318344216) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557072917) (lf 1080983764853276724) (lf 3557072917) (lf 3557072917)) (node (lf 14832853149) (lf 6494019607249497178132) (lf 14832853149) (lf 14832853149)) (lf 3473717)) (node (node (lf 83418980732527781374738436) (lf 1080949679992700956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9371810785588483047582) (lf 1117015860944044108) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15235326117) (lf 7969903249436533407766) (lf 15235326117) (lf 15235326117)) (lf 3408249)) (node (node (lf 2214846487) (lf 1080992560946429992) (lf 2214846487) (lf 2214846487)) (node (lf 1053962173398212746) (lf 82472499068936) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203773452463) (lf 7674737338654227218470) (lf 140203773452463) (lf 140203773452463)) (lf 123154631229484))) (node (node (node (lf 1597587) (lf 3490021400) (lf 1597587) (lf 1597587)) (node (lf 15771984035) (lf 864791188308672564) (lf 15771984035) (lf 15771984035)) (node (lf 103367511432038939215151174) (lf 90169349013516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3449251)) (node (node (lf 1695883) (lf 1117015860944044056) (lf 1695883) (lf 1695883)) (node (lf 101717107859607) (lf 1144046255204073524) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 107762072190996) (lf 140202833862875) (lf 140202833862875)) (lf 3440973)) (node (node (lf 86871553228934) (lf 3490021416) (lf 86871553228934) (lf 86871553228934)) (node (lf 5033746499) (lf 1035951066443415638) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 7969786161343779700768) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 85770966892568)) (node (node (lf 14966841503) (lf 864791188308672556) (lf 14966841503) (lf 14966841503)) (node (lf 6375989323) (lf 828753600028393480) (lf 6375989323) (lf 6375989323)) (node (lf 132507191877809) (lf 12349472816) (lf 132507191877809) (lf 132507191877809)) (lf 126450682724363))) (node (node (node (lf 13221601413) (lf 5771788312) (lf 13221601413) (lf 13221601413)) (node (lf 12819243183) (lf 1035933474257109044) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332377) (lf 7969930265536739541004) (lf 53332287332377) (lf 53332287332377)) (lf 3260687)) (node (node (lf 5436088337) (lf 85767007600668) (lf 5436088337) (lf 5436088337)) (node (lf 12819259547) (lf 1116992771199778870) (lf 12819259547) (lf 12819259547)) (node (lf 53332287299617) (lf 7231844335302459260950) (lf 53332287299617) (lf 53332287299617)) (lf 3440987)) (node (node (lf 10330573011789929414664) (lf 5771788328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 14295801989) (lf 9150666053121420951658) (lf 14295801989) (lf 14295801989)) (node (lf 1071986469458690250) (lf 828753601907441700) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 123154362794008)) (node (node (lf 123708011454621) (lf 1053947873035026476) (lf 123708011454621) (lf 123708011454621)) (node (lf 6510223437) (lf 936849886690279432) (lf 6510223437) (lf 6510223437)) (node (lf 1859795) (lf 972886383511928902) (lf 1859795) (lf 1859795)) (lf 1035933476472012864))) (node (node (node (lf 2751668233) (lf 1053947873035026456) (lf 2751668233) (lf 2751668233)) (node (lf 132504104607919) (lf 1008922871206674484) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224275530) (lf 828750302298767380) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440925)) (node (node (lf 10403094675) (lf 1008892084880834588) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672799) (lf 8486484164185122619456) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976714764448) (lf 855785094336987158) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457387)) (node (node (lf 18143888187405) (lf 1008911876090232872) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973352519) (lf 7231790284410349322248) (lf 5973352519) (lf 5973352519)) (node (lf 69826438324327) (lf 7969930278730879074340) (lf 69826438324327) (lf 69826438324327)) (lf 3489988615)) (node (node (lf 15235080355) (lf 1035944469373550636) (lf 15235080355) (lf 15235080355)) (node (lf 5704933395) (lf 7969930263337716285448) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 7969885260326791331908) (lf 16712130791) (lf 16712130791)) (lf 131950455947350)))) (node (node (node (node (lf 1138821) (lf 1080949679992307736) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1080987063388209196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510599237781) (lf 7305604284502109274124) (lf 121510599237781) (lf 121510599237781)) (node (lf 1720444884563640382) (lf 8191291228506517274698) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 702640716170477700) (lf 123151745466392) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 34638307581975) (lf 1053965465221333044) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 882806691967041556) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 954848892909928580) (lf 8634031075386093895708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356162593) (lf 981901273039814740) (lf 35738356162593) (lf 35738356162593)) (node (lf 15168209060) (lf 114359276273686) (lf 15168209060) (lf 15168209060)) (lf 3506553)) (node (node (lf 4228112407) (lf 100059182432300) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921869) (lf 7231844327605877866504) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762365821102) (lf 111061815083046) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 136347495268363))) (node (node (node (lf 1409359877) (lf 5771722776) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 981884780365135924) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348821) (lf 7969759128750899150860) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 1433759) (lf 85764860084252) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925158) (lf 8043645207327418089526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612367) (lf 7674755343157132083220) (lf 140202699612367) (lf 140202699612367)) (lf 3375445)) (node (node (lf 18143619768341) (lf 116553870049320) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624713411) (lf 1117024657037197398) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720617126) (lf 972878685319921696) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3489857543)) (node (node (lf 53328528777241) (lf 981884780365135916) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027448523) (lf 7969741112153366380552) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 114361021104176) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 131948911951883))) (node (node (node (lf 7231862348606289805445) (lf 128649974415384) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452267) (lf 1144019866924613684) (lf 16040452267) (lf 16040452267)) (node (lf 8120967257) (lf 6051207677487115059220) (lf 8120967257) (lf 8120967257)) (lf 3227925)) (node (node (lf 11879456909) (lf 1008892084880769052) (lf 11879456909) (lf 11879456909)) (node (lf 12752142490) (lf 9150593966940080570422) (lf 12752142490) (lf 12752142490)) (node (lf 1585320401054597152) (lf 6125057705276382412822) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342687)) (node (node (lf 10404098780955983101962) (lf 128649974415400) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5839118407) (lf 6272523563778688778248) (lf 5839118407) (lf 5839118407)) (node (lf 1071985919098699946) (lf 828755800930730020) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 136348502523928)) (node (node (lf 1008911880453079196) (lf 116553870311468) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7584096337) (lf 1071957875511640072) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 972888582535184458) (lf 2023543) (lf 2023543)) (lf 119856096297036))) (node (node (node (lf 9195012228) (lf 5771984920) (lf 9195012228) (lf 9195012228)) (node (lf 131953275027600) (lf 1117009263874179124) (lf 131953275027600) (lf 131953275027600)) (node (lf 121510733439131) (lf 7969714097152671875092) (lf 121510733439131) (lf 121510733439131)) (lf 3277089)) (node (node (lf 12013723795) (lf 1116978477548339228) (lf 12013723795) (lf 12013723795)) (node (lf 12953575599) (lf 9150593972437638709312) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 972878684648833046) (lf 1859683) (lf 1859683)) (lf 3375473)) (node (node (lf 10477894764999764770828) (lf 126450682921000) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5436383241) (lf 7969660047360073564168) (lf 5436383241) (lf 5436383241)) (node (lf 132507192090831) (lf 130852890460196) (lf 132507192090831) (lf 132507192090831)) (lf 105562176487464)) (node (node (lf 1351717) (lf 1144030862041055276) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 118756383326216) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 7969930296323065118788) (lf 16577781943) (lf 16577781943)) (lf 1117012562409111563)))) (node (node (node (node (lf 1138823) (lf 3489988632) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 1080990361923141676) (lf 26940786647049) (lf 26940786647049)) (node (lf 990910679573217428) (lf 8781343810401557757964) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140204243271902) (lf 8191327260602071187536) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 81605370723245044590002182) (lf 136347495612440) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 1053968763756265524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 999900282278887444) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 116558702747780) (lf 1008892084881113116) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115691389089) (lf 1117009263874195540) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808365639) (lf 7305631313796454940698) (lf 61029808365639) (lf 61029808365639)) (lf 3359103)) (node (node (lf 10805829783) (lf 5771788332) (lf 10805829783) (lf 10805829783)) (node (lf 12248998395249496195084) (lf 7969714090555602108424) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856716849) (lf 122056931524646) (lf 62129856716849) (lf 62129856716849)) (lf 105557411659787))) (node (node (node (lf 2483200005) (lf 128649974349848) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 1080963973643681844) (lf 3288719399) (lf 3288719399)) (node (lf 6510288983) (lf 96766418878476) (lf 6510288983) (lf 6510288983)) (lf 3293449)) (node (node (lf 1140957193) (lf 954848888546983964) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 9371810780636921724982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1144037465621479582) (lf 8781559987581718446100) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3490133)) (node (node (lf 48930482233367) (lf 128649974349864) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161600707) (lf 9371981937213971415130) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098570) (lf 107762877497376) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060319256)) (node (node (lf 87045020344130017658339344) (lf 1116992771199516716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13893198023) (lf 828759097586614280) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 972881985465417790) (lf 974931) (lf 974931)) (lf 864791188308672519))) (node (node (node (lf 319495) (lf 100060658843672) (lf 319495) (lf 319495)) (node (lf 1450033) (lf 123151745384500) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 7305586274501646270484) (lf 136904298930389) (lf 136904298930389)) (lf 3293463)) (node (node (lf 14026940553) (lf 1116978477548273692) (lf 14026940553) (lf 14026940553)) (node (lf 532525) (lf 105558888251456) (lf 532525) (lf 532525)) (node (lf 123710025179345) (lf 6494001593950499291158) (lf 123710025179345) (lf 123710025179345)) (lf 3490145)) (node (node (lf 14698127515) (lf 100060658843688) (lf 14698127515) (lf 14698127515)) (node (lf 113263053914246) (lf 76974940848136) (lf 113263053914246) (lf 113263053914246)) (node (lf 1957999) (lf 7305703376888051138596) (lf 1957999) (lf 1957999)) (lf 819740897712504843)) (node (node (lf 2617548835) (lf 126450682921004) (lf 2617548835) (lf 2617548835)) (node (lf 131956429430990) (lf 7969876220142187741192) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121147447) (lf 13960151120) (lf 8121147447) (lf 8121147447)) (lf 116557292945492))) (node (node (node (lf 221195) (lf 131948912148504) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 126450683002932) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 6493992585651732906004) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 7822284264148849655836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372703) (lf 1144030862041055308) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859779) (lf 7305793441184017317910) (lf 1859779) (lf 1859779)) (lf 3482023)) (node (node (lf 86322065875085) (lf 119852807929896) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477229061658427400) (lf 6051207670890045292552) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 140203907735759) (lf 96768163708966) (lf 140203907735759) (lf 140203907735759)) (lf 126452897726504)) (node (node (lf 1368103) (lf 128649974693932) (lf 1368103) (lf 1368103)) (node (lf 981901281160872082) (lf 7305577262904345001996) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161176) (lf 118760409858116) (lf 206716307161176) (lf 206716307161176)) (lf 1117015860944044043)))) (node (node (node (node (lf 1204363) (lf 5771690008) (lf 1204363) (lf 1204363)) (node (lf 1333091880732491784) (lf 1144042956669141036) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 52232775720983) (lf 7674566187574735667212) (lf 52232775720983) (lf 52232775720983)) (node (lf 1148553160883421374) (lf 130855843250256) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1433745) (lf 1117012562409111576) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 1080992560946430004) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364418639) (lf 7305793440084505690132) (lf 69825364418639) (lf 69825364418639)) (lf 3457353)) (node (node (lf 84022336846697872777953286) (lf 8855446047466539712540) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115624272032) (lf 8486511196778003169364) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400238163494748198) (lf 107762474844186) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473791)) (node (node (lf 12819095707) (lf 128649974415404) (lf 12819095707) (lf 12819095707)) (node (lf 5436465223) (lf 828752500516749320) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792661942320) (lf 111062083518506) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 5771788299))) (node (node (node (lf 11074084997) (lf 100059182432280) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 954868679756480564) (lf 7449468967) (lf 7449468967)) (node (lf 5973401625) (lf 12349177868) (lf 5973401625) (lf 5973401625)) (lf 3293453)) (node (node (lf 2214731785) (lf 1144000075715117084) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261814) (lf 1144014369366573110) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 122055723565076) (lf 1843297) (lf 1843297)) (lf 3424599)) (node (node (lf 48929945329673) (lf 100059182432296) (lf 48929945329673) (lf 48929945329673)) (node (lf 8338874188302428700867) (lf 9150666047623862812768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407546245323) (lf 111061412429856) (lf 131407546245323) (lf 131407546245323)) (lf 5771558923)) (node (node (lf 123705863954589) (lf 105558888153132) (lf 123705863954589) (lf 123705863954589)) (node (lf 16040714439) (lf 855785093397463048) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 999906881764573252) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981884780365135883))) (node (node (node (lf 1368199) (lf 105558888153112) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 136347495530548) (lf 62126769446957) (lf 62126769446957)) (node (lf 16644833497) (lf 7231817312605183361044) (lf 16644833497) (lf 16644833497)) (lf 3490073)) (node (node (lf 7674638256168252833928) (lf 85767007666204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 368669) (lf 8043735284817523802176) (lf 368669) (lf 368669)) (node (lf 123709890961569) (lf 828759098526138390) (lf 123709890961569) (lf 123709890961569)) (lf 3424615)) (node (node (lf 1286173) (lf 1035927976698888232) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 6051198663690790535176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929839) (lf 972878685588357156) (lf 62129856929839) (lf 62129856929839)) (lf 981870486713761803)) (node (node (lf 12013838499) (lf 139646433067052) (lf 12013838499) (lf 12013838499)) (node (lf 131956429430928) (lf 7969885227341442498568) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986798679) (lf 15973417070) (lf 7986798679) (lf 7986798679)) (lf 1117009263874179083))) (node (node (node (lf 1269899) (lf 981901273039798296) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 139646433148980) (lf 12282388627) (lf 12282388627)) (node (lf 990912328639266970) (lf 7231871355800711905300) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309867)) (node (node (lf 46732801155093) (lf 8855301932278463594524) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325175) (lf 1008926169741606988) (lf 17114325175) (lf 17114325175)) (node (lf 15504007331) (lf 7674737329858134196246) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 990879889489084556) (lf 1117012562409111592) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233317385788735498) (lf 7231799291609604079624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 12349390886) (lf 131407411994799) (lf 131407411994799)) (lf 5100634123)) (node (node (lf 88858040197222780681601030) (lf 1008926169741606956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1531272257522515988) (lf 6051207673089068548108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712122552) (lf 8191291226307494019142) (lf 16712122552) (lf 16712122552)) (lf 819740897712504856))))) (node (node (node (node (node (lf 548883) (lf 1008892084880637976) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 1144034160575987756) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530389) (lf 6125012663782550487052) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089087) (lf 122059079008326) (lf 2089087) (lf 2089087))) (node (node (lf 80999653353768227677749252) (lf 1117009263874179096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387137825643986964) (lf 1117012562409111604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305045) (lf 7969786154746709934100) (lf 15101305045) (lf 15101305045)) (lf 3522869)) (node (node (lf 117108525670547) (lf 1116978477548535836) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 1144037459110920268) (lf 1581121) (lf 1581121)) (node (lf 15906414757) (lf 111060741341206) (lf 15906414757) (lf 15906414757)) (lf 3424633)) (node (node (lf 4228128799) (lf 1117021358502264872) (lf 4228128799) (lf 4228128799)) (node (lf 1053962173196812426) (lf 84671522357256) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9372026984762366017742) (lf 7969885243834116915238) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 126450682658827))) (node (node (node (lf 1597603) (lf 105557411594264) (lf 1597603) (lf 1597603)) (node (lf 1053937981793255562) (lf 100060658843700) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 103367511432038939215151126) (lf 828753600296828940) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3482023)) (node (node (lf 1302663) (lf 1144037459110920216) (lf 1302663) (lf 1302663)) (node (lf 135802102669479) (lf 1144050653250650164) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195679) (lf 7674737328758622568468) (lf 123710025195679) (lf 123710025195679)) (lf 3457357)) (node (node (lf 100065692762246) (lf 100059182366760) (lf 100065692762246) (lf 100065692762246)) (node (lf 5570617411) (lf 1080987063388209238) (lf 5570617411) (lf 5570617411)) (node (lf 1108016365720846502) (lf 855785095008075808) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 85763786211339)) (node (node (lf 1318945) (lf 100060658843692) (lf 1318945) (lf 1318945)) (node (lf 7449731147) (lf 7231871349203642138632) (lf 7449731147) (lf 7449731147)) (node (lf 132507057660081) (lf 107763951239216) (lf 132507057660081) (lf 132507057660081)) (lf 128651921014836))) (node (node (node (lf 11074183301) (lf 119852807651352) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 1053947873035026484) (lf 16040468655) (lf 16040468655)) (node (lf 8120901717) (lf 114358605185036) (lf 8120901717) (lf 8120901717)) (lf 3293455)) (node (node (lf 5436219409) (lf 954848888547016732) (lf 5436219409) (lf 5436219409)) (node (lf 12819194011) (lf 8486484158687564480566) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401457315920) (lf 7674566193072293806102) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473755)) (node (node (lf 10330573015638421454856) (lf 119852807651368) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 116561454579844) (lf 9372063010803357253738) (lf 116561454579844) (lf 116561454579844)) (node (lf 1071986469458690218) (lf 7305658340891777351716) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 123151744958475)) (node (node (lf 123708011454609) (lf 1080969471201902636) (lf 123708011454609) (lf 123708011454609)) (node (lf 7583965261) (lf 972878683709308936) (lf 7583965261) (lf 7583965261)) (node (lf 1859763) (lf 999907981276201030) (lf 1859763) (lf 1859763)) (lf 9060401228))) (node (node (node (lf 79790579942186610048679940) (lf 1080969471201902616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 132504104607889) (lf 1035944469373550644) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275482) (lf 7231844334202947633172) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178785)) (node (node (lf 12013707411) (lf 1035913683047710748) (lf 12013707411) (lf 12013707411)) (node (lf 11732417495893667069982) (lf 8855419045659984740416) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1013431976714698912) (lf 882806692101259286) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506539)) (node (node (lf 2214830101) (lf 116553870311464) (lf 2214830101) (lf 2214830101)) (node (lf 5436399625) (lf 7305577260705321746440) (lf 5436399625) (lf 5436399625)) (node (lf 110621361578709332299202606) (lf 114360215797796) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 9060122664)) (node (node (lf 12013887651) (lf 1053958868151468076) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 8191291192222633558024) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 8191246189211708604484) (lf 16712130743) (lf 16712130743)) (lf 136348502523990)))) (node (node (node (node (lf 1204357) (lf 1116978477548142616) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 1117015860944044076) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307415701) (lf 7453178237092054122508) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563509310) (lf 114362765934666) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 79174300680324) (lf 126450683002904) (lf 79174300680324) (lf 79174300680324)) (node (lf 65424633159703) (lf 1080987063388209204) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034775) (lf 891813891221798932) (lf 53332690034775) (lf 53332690034775)) (lf 3326271)) (node (node (lf 116558702747794) (lf 8855392004271011168284) (lf 116558702747794) (lf 116558702747794)) (node (lf 4362477601) (lf 1008922871206690900) (lf 4362477601) (lf 4362477601)) (node (lf 129757540286628) (lf 118757322850326) (lf 129757540286628) (lf 129757540286628)) (lf 3187075)) (node (node (lf 6375596055) (lf 105557411659820) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 7305631303900850290696) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762097385646) (lf 7969930279830390702118) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 139646432804875))) (node (node (node (lf 2483101701) (lf 119852807585816) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1008906378532012084) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973401685) (lf 93467883945996) (lf 5973401685) (lf 5973401685)) (lf 3211529)) (node (node (lf 1695903) (lf 85765396955164) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612319) (lf 7969903248337021779988) (lf 140202699612319) (lf 140202699612319)) (lf 3391829)) (node (node (lf 13745439023113) (lf 5771722792) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161584323) (lf 1144046255204073558) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 999900283084193824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060122648)) (node (node (lf 53328528777233) (lf 1008906378532012076) (lf 53328528777233) (lf 53328528777233)) (node (lf 14027448519) (lf 91268592222216) (lf 14027448519) (lf 14027448519)) (node (lf 132507124760752) (lf 882809992917844030) (lf 132507124760752) (lf 132507124760752)) (lf 131950724382772))) (node (node (node (lf 1105927) (lf 131948911951896) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 116553870311476) (lf 12819226791) (lf 12819226791)) (node (lf 6510288921) (lf 6124994653782087483412) (lf 6510288921) (lf 6510288921)) (lf 3162391)) (node (node (lf 14026940557) (lf 1035913683047645212) (lf 14026940557) (lf 14026940557)) (node (lf 12752076954) (lf 9371981917422762115126) (lf 12752076954) (lf 12752076954)) (node (lf 123710025212121) (lf 6272631657866327261206) (lf 123710025212121) (lf 123710025212121)) (lf 3375457)) (node (node (lf 10671595675) (lf 131948911951912) (lf 10671595675) (lf 10671595675)) (node (lf 6912860231) (lf 6493884492663606050824) (lf 6912860231) (lf 6912860231)) (node (lf 16175177963) (lf 7969759141945038684196) (lf 16175177963) (lf 16175177963)) (lf 136347495104523)) (node (node (lf 1008911880453079184) (lf 5771984940) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 101553901350691461298487312) (lf 104462731952136) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523817079) (lf 999910180299456586) (lf 8523817079) (lf 8523817079)) (lf 123154362794060))) (node (node (node (lf 9664798854) (lf 119852807847960) (lf 9664798854) (lf 9664798854)) (node (lf 1080969475564880016) (lf 1144030862041055284) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510733373595) (lf 87970862596116) (lf 121510733373595) (lf 121510733373595)) (lf 3227941)) (node (node (lf 14161207443) (lf 1144000075715215388) (lf 14161207443) (lf 14161207443)) (node (lf 12953575583) (lf 9371954901322555981888) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 999900282413105174) (lf 7181492323) (lf 7181492323)) (lf 3408241)) (node (node (lf 88521223397525) (lf 131948912148520) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973254153) (lf 8191020976244990836744) (lf 5973254153) (lf 5973254153)) (node (lf 132507192090799) (lf 828759099599880230) (lf 132507192090799) (lf 132507192090799)) (lf 5100601351)) (node (node (lf 29140078370853) (lf 119852807929900) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295916691) (lf 122054918258696) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 8191291225207982391364) (lf 2039929) (lf 2039929)) (lf 1035951068658057312)))) (node (node (node (node (lf 1204359) (lf 100059182333976) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508196) (lf 1117019159478976556) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 972894631594852500) (lf 7231844329804901122060) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204243271870) (lf 118761215164496) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1187979) (lf 139646433148952) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 1080990361923141684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701903) (lf 12349243412) (lf 69825498701903) (lf 69825498701903)) (lf 3211591)) (node (node (lf 1237015) (lf 1035913683047989276) (lf 1237015) (lf 1237015)) (node (lf 106115288670369) (lf 1144030862041071700) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 7674566195271317061658) (lf 61029808136231) (lf 61029808136231)) (lf 3383707)) (node (node (lf 12819112095) (lf 119852807651372) (lf 12819112095) (lf 12819112095)) (node (lf 1495239061920104460) (lf 87970057289736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723713616) (lf 828759099868315690) (lf 202317723713616) (lf 202317723713616)) (lf 105562444922932))) (node (node (node (lf 4630683653) (lf 131948911886360) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 1116992771199516724) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 882806691430170636) (lf 66526963769431) (lf 66526963769431)) (lf 3178765)) (node (node (lf 2214731789) (lf 1008892084880736284) (lf 2214731789) (lf 2214731789)) (node (lf 136902151184567) (lf 981884780365316150) (lf 136902151184567) (lf 136902151184567)) (node (lf 9371954918371161129118) (lf 7969930269934786052116) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3539285)) (node (node (lf 48929945346057) (lf 131948911886376) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235342531) (lf 8855473106447699329120) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098538) (lf 7674737335355692335136) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 5100470283)) (node (node (lf 87046200935750735069642768) (lf 1144014369366392876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14966972619) (lf 7305703361494888349704) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 891820490707484740) (lf 974899) (lf 974899)) (lf 864791193073483830))) (node (node (node (lf 581639) (lf 954863182198259736) (lf 581639) (lf 581639)) (node (lf 62125695688745) (lf 126450682921012) (lf 62125695688745) (lf 62125695688745)) (node (lf 136354476007636) (lf 7674521155976508391444) (lf 136354476007636) (lf 136354476007636)) (lf 3326231)) (node (node (lf 11879587985) (lf 1144000075715149852) (lf 11879587985) (lf 11879587985)) (node (lf 532509) (lf 1008911876090331200) (lf 532509) (lf 532509)) (node (lf 123710025179297) (lf 7305658333195195957270) (lf 123710025179297) (lf 123710025179297)) (lf 3514795)) (node (node (lf 14698143899) (lf 100061329932328) (lf 14698143899) (lf 14698143899)) (node (lf 1035941177349128326) (lf 5534689829625983565832) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929895) (lf 7969786163542802956324) (lf 62129856929895) (lf 62129856929895)) (lf 85767007469579)) (node (node (lf 6644080675) (lf 128649974612012) (lf 6644080675) (lf 6644080675)) (node (lf 123159329751184) (lf 8191237149027105013768) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523800679) (lf 14497022040) (lf 8523800679) (lf 8523800679)) (lf 116554004594699))) (node (node (node (lf 352267) (lf 136347495530520) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 128649974693940) (lf 3691421747) (lf 3691421747)) (node (lf 999920078253867210) (lf 7305649324896429572116) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375401)) (node (node (lf 1220629) (lf 864776896133988380) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 119852807929932) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859747) (lf 7674728322658879438870) (lf 1859747) (lf 1859747)) (lf 3506545)) (node (node (lf 121506840682645) (lf 131948912230440) (lf 121506840682645) (lf 121506840682645)) (node (lf 1477229061658411016) (lf 6124994647185017716744) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 140203907735727) (lf 891813892429758502) (lf 140203907735727) (lf 140203907735727)) (lf 3490021383)) (node (node (lf 56628540153895) (lf 131948912230444) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 7453151215494289850380) (lf 1744981) (lf 1744981)) (node (lf 25233924184) (lf 122058944790596) (lf 25233924184) (lf 25233924184)) (lf 1144037459110920203)))) (node (node (node (node (lf 1335435) (lf 119852807553048) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1117024657037197356) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 87970325725196) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 122060286967896) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 1144034160575987736) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 1117021358502264884) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658228184424664121374) (lf 7453367392674450538516) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490121)) (node (node (lf 84023517438318590189256710) (lf 9150593952646429409308) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115624206496) (lf 9150593983432754987092) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143526567) (lf 114359544709146) (lf 131407143526567) (lf 131407143526567)) (lf 3506559)) (node (node (lf 14966579355) (lf 131948911951916) (lf 14966579355) (lf 14966579355)) (node (lf 6376005711) (lf 7305649318299359805448) (lf 6376005711) (lf 6376005711)) (node (lf 202317723467824) (lf 882806693846089776) (lf 202317723467824) (lf 202317723467824)) (lf 119852807651339))) (node (node (node (lf 13221568645) (lf 105557411659800) (lf 13221568645) (lf 13221568645)) (node (lf 7449600047) (lf 105558888153140) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882073) (lf 107761535320076) (lf 66526426882073) (lf 66526426882073)) (lf 3162383)) (node (node (lf 3288473609) (lf 85765396987932) (lf 3288473609) (lf 3288473609)) (node (lf 16644513974) (lf 8043735279319965663286) (lf 16644513974) (lf 16644513974)) (node (lf 53332690018385) (lf 130851816718356) (lf 53332690018385) (lf 53332690018385)) (lf 3490135)) (node (node (lf 48930482233353) (lf 105557411659816) (lf 48930482233353) (lf 48930482233353)) (node (lf 1613893) (lf 9150639029324633423974) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 114359947362336) (lf 131407411962059) (lf 131407411962059)) (lf 9328836632)) (node (node (lf 123708011454623) (lf 981890277923356716) (lf 123708011454623) (lf 123708011454623)) (node (lf 16040845519) (lf 882806691161735176) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 13154844740) (lf 2023651) (lf 2023651)) (lf 1008906381149601846))) (node (node (node (lf 1630343) (lf 981890277923356696) (lf 1630343) (lf 1630343)) (node (lf 62126769446953) (lf 139646433067060) (lf 62126769446953) (lf 62126769446953)) (node (lf 136354476007636) (lf 7305604288900155785236) (lf 136354476007636) (lf 136354476007636)) (lf 3522841)) (node (node (lf 1543675923) (lf 954848888547082268) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 981890277923536960) (lf 1564735) (lf 1564735)) (node (lf 123709890896033) (lf 7231916392896497319958) (lf 123709890896033) (lf 123709890896033)) (lf 3457383)) (node (node (lf 18143888236565) (lf 1053942375476805672) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436399685) (lf 6124985639985762959368) (lf 5436399685) (lf 5436399685)) (node (lf 69826572574823) (lf 12349374500) (lf 69826572574823) (lf 69826572574823)) (lf 1008892084880637963)) (node (node (lf 15235063971) (lf 116554004594732) (lf 15235063971) (lf 15235063971)) (node (lf 1728595) (lf 8191246156226359771144) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 108864402407486) (lf 7986798647) (lf 7986798647)) (lf 119852807929867))) (node (node (node (lf 1400971) (lf 1008922871206674456) (lf 1400971) (lf 1400971)) (node (lf 1466531) (lf 1008926169741606964) (lf 1466531) (lf 1466531)) (node (lf 999919527894007962) (lf 7674593213570546450452) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391789)) (node (node (lf 46732801187861) (lf 9150449837458353291292) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325167) (lf 1080983764853276748) (lf 17114325167) (lf 17114325167)) (node (lf 15772442819) (lf 7969885235038023893014) (lf 15772442819) (lf 15772442819)) (lf 3506547)) (node (node (lf 990878240020267148) (lf 1080987063388209192) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314768067) (lf 7305586267904576503816) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485263) (lf 7305793449980110340134) (lf 140203773485263) (lf 140203773485263)) (lf 116553870049291)) (node (node (lf 88859811084653856798556166) (lf 1035947767908483116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531270608053633044) (lf 6272568601973985820684) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708208312) (lf 114362497499206) (lf 136905708208312) (lf 136905708208312)) (lf 864776894657298456))))))
set_option maxRecDepth 524288 in
private def p25266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bd6088848b02f91bae06c83d685670f8c1a083fa85570aac2e182b28c9301cc324411d830a047233ac1850ce91ba602381f28dcb0dc472a406780a2019a0fec05503f902260398088810f01cc043435380ae0d4a0ffc05503fd047e029811e8dbb0f2c1c9437d80f20df236bc7090df91af638486dc8d471c2435e46798e1219e232dc7090cb51a5638986a28cff1c4c33f466f8e0219ba326c7010c9918fe387863e8d0f1a54343465f8d2a197a36ac6d70da91b2636b86c88d7f1b5c35f46b58dae1ad2354c6d70d511a7e36b869e8dbf1bd437246d98dea1b7a353c6f50d4d1a7637a869c8c431c5c31046cd8e2e1b62348c6910d991b2e36586ea8cdb1ba4336461f8e22187a2dec6ff0b79188637c85bc80131884004461f8c3e0022070c18301c13bbe02e8eee9cfb01fc73e4e7780fe39da71ec05f1c790e060408380812701ec049408f80f6023a102c05d04090e0e0408382870f02041c3420d80ba0832104c05d0411081e02e820684170174105422780fe089a094c05b025104ae02d812a812301ec048412780b6049a092c05b024903ce03e80f282b701f40ad435980be0d621adc05f06b53c162f285fa9ca30ccc7284e2780ba389a0a6c66b0369048e02d812281c301d4070815f02993c0e27f80289da302fc7684f018a9e16c2046c07b01193bfe27081cc86bb017c1ae4efd8ad6186a08ec0df025a0472322c07d033e3b1a04ac24d0b2101ae3228094807300e402c806a807b00f40e84e47807a391a763c0db076202ca324c64901113af6069806f80b201ba038c03f00e11a8618681b48d2f1a5c38886a0931301fc12080b2870b02041c24985812a3b1c08f438981020e224c1c983130a15944c446fb876212ea000c28d00010ba630482e88cfb103c22f467580a204cc08f4655826619f231fc63f012918d638986fb0b790016023810a80070144108802f00cd000602880010d9619d40fe800500063af2000c0510c6a1954000468d8dd21a3277dc2470b213be602d81a302493bde07186808c93192404a4ef580863bce0ed81f28c83190404a4edd808e3b72778c5ef057d24361f3848f08cd1bce02e86f291070f8c1fd422180ee088233ec051017a06140da811d0ca219aa31ec67d0d9618f2355c0cd04d1188e31186aa9017202c4268a6901f623a2405c80b01f203f4486480b910603fc4054eef8486081233dc6f50cf53bb61f1844b1d5118a631486b48de7090c3794eeb87ba1322774c5cf0be51b0e38986c29dcf13241ee85f48e0f1c2438346478c8e0252772c6bf0dae1c7a357c7130d5d3b8e0e2831e9dc3176424a860e8e2b1c5c38a8ea29dbf003472d40c9876602ca045c0c901153b760ec81f28d03016c0d086809db70b4c4e54ed9807a396a76bc05901aa01ba339c7010ce53b5633586318e0218c2768c05504263b42036c059007601b2090c053012a3b1c0904ed380760742768c02d00cd18e638886389d9f071419046498c7e1c3c31b408b80f600e40454623812a188c32446438c86025234cc7010d310006033800102393b3601e8e449d970204764c3ad0165194638086509d8f194438086429d8b15944cd464f8e1e193a761c24f00ba0a8410246638dd2198a330c7110cc13b0633381b69d73030c0da80951d72199a75fc09b04d1048e07181229d7b0474033864f0e1e18b2325c7110c953aee38c86e18e261b82340c2a30245098e13180950d023ae6387863e9d6f017412786f383b20812313c6270de53ad62e7862b0c193ace0098eb1804e07ca034c03f00d101ae064806a9d5f034c1364e338b9e38ca756c5710c2d3aae22683cd1cdd07960f181e50b953aa61fe8ea78d6a17d4314c6290e1918ae31587149d4b17442f84ea38b9e183a341c7130d0518ae31587030be93a862ee835108493a7e2f382b70bfd3a762e785f49d371ac41fe4e998bb6183a344c7170d113a5e26386af0e261b4274ac3e708cd3a4e1f183fc9d23046c14a46fd8dfa16f2358c7090d613a3e2f186168cbb18a432e4e8d80ca10f45c14e8b8d5a1b0638b86c09d131b0438b87028d17071427546258c4a1a2c14a4e878b7a1b1438486fc9d0b1094741c6ad0d731c5c35c4e81859a0b3c13f82269cff099c13280b29cfb07a412682269cf7178421c8e798236109a73bc249044d39d62df8e7388aa17ea738c60b0b2e1c5438b86ec9cdf17c4736c4c707bb1c1c38486d287ab0f5404f83dc9cd7180c2094e69885e399e1f083fa9ccb003c01283469cc707740ed82d09cc30b341688e5f80fe076c12582269cbb0bc41664e5b80b201b2721c3331c85396604083b506660e2272bc09f015e072a72ac36517c10d5602f83548ca71ba43294e53814a02ac01441df83ba077c2e54e5180be0ed41aa4e4f8bc612c2726c5a90b62091c725c3bf016539260cc84b283a3034472241cd83a2026c0e64e4780b2034c0354e4580b201aa721c081076a0e02720c4df0c0938fe2688604896b02041968e3e86af017c1958356896312d405784b080d3016406a80689c7f0eb41c04e3d875e0d5271dc5d51c7311442fa4e3786f614e271ac37b08d538ce2f9860d0e0638c638b87149c5f174c21f85f481e703cc0ad4e2d889a17da715c5d50be938a61f683ef0051389e0f08249041938962478e2387ce1192710c1f7042d2c161e383cd1609) (q (ReplayFast.packedGroup 6 0x374e8218dd2a0df04cc6a1506d80b63442835c77303661db2834cbc919de04bc64a50678abe386a832c5db20b9418e02f8dc6a0c3179c2fe505f8df2183a82ec60b0df31be438f472b8e5e0b64395505b841e2eea82cc48502aa05ea3dbc7bf03661eda82bd0371cf5315e099813918ad41563f081b30f851d9e02f805d0ae214b2399d04500b61d9c15b873320861dac686504f856e1daa399d0450ece0adc0558099209e1cca829c0590e9301945f447338bc601743999043207a36440fb87488ecf02ac04c876707ae02a404c805d209a364410982691b59414681e8748a09f01941eb904d80b22fa23b3c76d05a61d9a825c2f1063d41262428604a08f1d241a8873a8ed71ca43b8811b0ed541162f185fca08702ac820c09907ad40fe10982111aa540f602f805d207713c42954d5b80be01645e082111ab540e61f08ea1098e40de35c86cea06b0f8481a8e831cf540d607e8faea06739140088204a06309e4166502f83360492816c03f1cb5105e009801b0042009c7148416a0570ef41ae5029815e027c0e750278af613e42925025865a0e02811c5eb0c2d0ba60f282048467064411f82e8844308cc11050218676172a80fc345008e143a80ec3b90a7e0cec1c14d059ede405a363c6df0d8d31de09282b4989b31dc63c841f1899300e21f811b180634241c68d04a03715c480cc5e90c29405e24484e6a02b17ac17b8618a027065c7e045b58922404c2dc85b50a6a3aec3055013892209cc80750118c0605f40bd8041011d3e5e285850900963e5a807c49108c940362ab84ef0a69402e0228092a0131ab435c84269d5b17a47564c2b845e30aa803c0f707f940161e38596a007020403e848508f540062f285fc9fff38c43064ffd891a155430d4f218a9e3c827fdc5bd0d6a0fea7fcc11102fd3fd62a986049fe7152c2a6854f0b1d1b2e2408ff48c8f155430b407b80f601f47f945678ace1b2c3234ff78902072a7fac08100fa129423d4ff3891207140be4ff186f611927f7c4451d253fae040807d09063faa748c5e11d213fb61f0843307f91bd62f0811b086603ec2138e8307f9007603d801d001a01f437a81789fd70fac23e4fe9801a007c0f944cb8e3e1b542654fe78c4e165a790c08100fe3c82312c6250e353f9635a8fe38e1a38aa7f0c49108cd30460b2815f18213f7e12481e1040d131612184c49fbb011404741e98b6616e421241e783ce07a42e54fdb891e1a5e36186d1099113160ec820686fb0e8c19283530d2e0df21d2c079074a18fa260c4c1098a2f9a7ecc5d70c193f5e0cb80b29fab035c7e9c19901653f461de835a8e2b1c543814fcf87c6119a5f9c38d07162fca7e6c5991f97189c3854fc9857217fa14cc3bd0c290a4614885b70531088611582209f8f0dc41b68cf88c7b011c0884221810e18f41104fc5848a09a27e1c4d907ad3f0603f824b01653efe1278204930b014c4c24fbd809600a227dc4fb1f7717b42e5412b833603ac0954f9b876a3e6a7dcc53705be087c16542738d921c7c36386df0ab214d42d9860a84d709cc04e826a9f6f0bac13c82ca9f633ec41904fb59f5e12543568e310c153ece1a88dfe9f633c4c2754faf87c210b41fe4fad885a3eae24a8ee109923ea636a871e9f4f121c3024115890e104a087c115001e043a7d2c5590c193e8e12583049f430fac2094f9f88aa3e427cec54f0c093e6e199835c9f33154c2d84f97865a0d1a7cac5fb0b7e142a7c9c49109913e4624183eb08293e3e1f584189f1b05540bf432f8b8a142c284804b065e0d1a7c5c5590a713e2627985449f0f071418e4f858da2131a7c1c07500f23d541f18e9b9d361b127c0c4851eff055423c4f7d836613327bdc4f709ea00a27bcc3eb08ed3dde2e084769eeb01e403b85389ee70f4c2734f718aee02ca7b7c1c3037a02ca7b6c6e70d523da27b5c5510c093da61e383969ecf162c29e86049ecb13cc2854f638d4e1b1a7b0c1db044d1e9603c80731ebd1e1e3c382d90f493d7e1e583968c2318441664f5d921a3d6e3628f598e0e17d27abc2f10c2d3d561f1846a9ea701ec06580b29ea3003c0f94f0986560d520dac1b51e12021a31bc03100a602dc796811d0c9e18da796c165010d306e27c8544972312240c04035806a3cb25a9cb53172202d460d4b53817a02dc5a94f4f848e16947a6c3b30b153d2e23880f29e93021c78481b69e8f034c0384f458656194a76ac5511da93d0e13680b107b13d0626e86049e7f136c3024f038a023c0a79ec07b02fd3cee24586049e73065c0e44f37866e0cd42e54f358dfe0d1a799c3af06b93cc62ba861483fb19cc0fe4f2f819a1bf2796c1ef02053cae1dd835c9e5318b41cf863e9e4f0cac71e4f25801e3912760c64f1d813c8e27985089e4315ac2a44f1f848e09a278ec5a70c093c6e05883d69e33035c1eb83d90b4e390278bc3050cd309e416846618cc219a40da4f1585de02ca789c245034a3b1a725c1a51c953c462c7858d09f2152a787c56d01653c3602583469e17049401283549e1318e43344e4b84a6392a783c3bb06b53b56279854a9cab3b540db465387760d52004c11f0ca6002238bc32b068d1c4e73181f28ccf199c0dc4357877a0d5a388c28905711c3e309825306091c26067808e8e0303640e546ff86620cbc2e546fd8086023a37cc6d5098d) (ReplayFast.packedGroup 6 0x34ec09980a90132017c39482131b56169c1364089845e02223e7c4e120851dce2a9869f89e2142232bc3290c46017c6f4462386ce0d8c090832902ee02ac04c805b1be233ec1eb842109c234d4099873a865305dc09080ab0132016c00d800b06520d1c207862306ce316c65c842107ae138439d813318dd188e02c801b00160d1c2078b70879f188c1e7432980be32ac19481768c1f410c25fc4db0fdd128634f8372847b195c34884a082ef12fc00d8017001605dc2448487068e183c089823c8d0b174c2fa460f802e002c089805f00b2183c5b3836f1939183e1b4836116c905de8218176847b017c02c8b6d19520d8c6514177897e048402f860f0d0a05dc296823c82ef029c04c817703951a1600b800b0912121c08644bf82421fbc342852d00be0164246805b17b62f745bf84bf083a138c3f046858fe2017c147460f80be183c3428ca906e2329a342c36906ce32da307c05f00b21a145b3452d80b21fc43b944c19bd20dbc702428b86c60da46fa42718aa609c211ec28f091a017c02d8059171e2f742608b7f083a1f82090c28b024208f429687cf06ce0d8c1b48d370c1e37cc2688dec9a6f14b43e7823d0fde1fc61b483671c2d1f3e11e852d00be0a3c09086730f9d1fbe30287db815602642a983d88f9f017c7034001831a0002296c23d00be01642968be100b21dce5f6805906ca2fa23a0c7151dd114b609086730a591cce5f0836117b119ce04c80ab07b213447fa464980161c220ffc23503aa08bc3248089069e18ec33981fe8e5f178c2fd46998d3a0dda33ec5790c2d183e00d800b08220d1a296c05917dd08f60908059047a14b426a8bee84e302a404c82708a5b0a2c11e852d0c1e0d7c02c832917b1183e11e904c8b6f055481841e983d21462296c23d07b7016402f8be086a70bac771423d88560484145805f00ba016c11e836d06c641c422a83531bfa361467e84d71a6e02f409981850e9a1cec2e985f10e0a1c0c3418e310d7216dc21283e70e8212943a8860f0476000410882870e5d0d4e02f84d51c0d08f61458121047a1354838840f1be2017c1b38de88653103c838423da0e2103c6fb40039caa000a090c7ef047a04841b3867c824301640908bec864f006c0058346847b14b439587f300be08f43ed844720c6381211ec23d05160c9c296805f00b202ac04c832907b61fc45ed83c70f9d0ca62068ff4864f017c02c832702422f72193c3270156026402f81211bca0db484643278a5a1cac3f9832705150486296872b02410c9e193843b0fc10c9e055809907ae006c0058347081e017c02c8bdd051f37fc1b88e04847b14b411e428b8516017c655428b81560264399836706d232ec65c8cbd09aa0f5a11ec74500ca1dca090c74508a61fca003c517047a190c34c8353000e0ca41938121051e0a2c2f886218c421c0a847c41f0e751a165b6836516d514b625e852c84331a1433d8218a0a31d342fa8ea50b9a4142845c4f10a15416e82d8bae8a5b14b4821908a8d3f1a7c386508b80b21f4c5f4467d815602641b4908a8a5b1f4c296867ca11b0f5c6fd467d80be410c6ff452d8fa602ac04c83630a5a0f5c6f8452d86d21cac296867d015602643e9908b87ae385a296c7d3015602641eb8cb88a5314b42df8528a113029c04c81cea10f375c83ec3691b9141566df83631b9134561b18dba9833415468a8163183141560b2815f18191f4e82a83710fa61cac02f845d1c0916de2dd85b7084941ae2e7860aa0ab1cac82a844d089e1d3282ac05f0fa601643f78bdc8fa70f3482a83c50fa5418e395845ea0ab0d9c1b2872b00b22fb422f805906ca0d9c5f6835f17b2102c7fa47678bd21d9a3f7c72b08b91f0e24186048f6f102c30247718daa13223b6c7bf17811dae02c8bca8e6701645b8472b814e1dac04c9063039e1cac055805f00ba016c83e873309721dc43e290550eea046c3db876d0a5614b42e3861305691dd602d805917091dc602f805b06ce34040998d3a8edb029c04c81cf00be1db43e187710eea41ac1a88d3a8f87029c04c81cf00ca1f140d990550f861fba3e2c059172d1f0e02f8059210d1db602f80590eda1f0c3e28065210f0d445f0476b8ed6418e3a290630e5542162a98508a1070f84750508186a2323a83ac74520c70f1439a504f80be413c1b3836d1939413e02f80591ae32d9c1af8b648fa3016c02c90748f7f0d9c1b68db68ed71dac3dcc5e7056e17f23b5cd710e56016c02c9063209e0d9c5c2876b0bf240f402c904f00ba0d9c5d787bf078a1f440fb83510f71413e02f805917c2017c02d8065209e340283ec05f00b241b470350638e5601642fe873320c641b61b38bee9c0703f42004d71a0da1cac83e805f00b22fac1b38e02999b107c6664d479a8e08546b8507f841e08445dc507d8e6617ea83dc213027a31d283ccb7902622d82836d06d087a113c3f0506d8e8a10d439d47bf8f7e07dc3f747338156029c2f184b88e571ccc836872aa0eb330c83a8b6300b6016483bc12d16f541d602d8cc300b22e2a661ccc3026604e46284cc398ca04bc6615073970204b45b55071802e002c088506d8156029c25c50538aa20e0a6e9c12f19d51cae39580a70132016c6e9906d039e0adc8218d0b20a61daa836c72b00b241b48218be6a0df1034302506da0de41b2697c1331a5d))) (q (q (ReplayFast.packedGroup 6 0x172c37f84fd005102262e780888233078473b40a79a8e084c053410d81a201ba082c3b708e612da060c1731fee056a05dc0d704d1018e2c380b10b11016e022808c802f10cc21c843f163d002e0378e5b013e004c1aa40078c4217ca000c00b000e000402d877506d20d8c67c8367020a3422005c00b000e000400b836700b602ac04c83d71a19005e0038774801712fc00387750002001c02d83671a19001e000801706c60d9c00580071be1013e2678604800f018c3e780ab01320f5c0038017025e00041b1800b00c6037c25e84d51a6a02f41a6834a802f001c00080630016013c096801680bf0d7c5f3401780b204341e08016809f018c000804f01761172027c00b00c6000402c810d0e7613542108bee8017013c031800700be002c097801780b22fa43e78b968017005c031800b0bf2000481e90468017017c02780630856002c3a29051064a1c3202fc05f00c6030425e845c8183017c25e8007025a000405dc0c10e55017e003812d0e8a001c096800b80c610ac000805f00ba006c005834708aa1cec823874d0842108c294903d0aaa17a43a880898c56182a027c007009e04b4311874509b60ca2027c00106ce013c04c80590016023c5aa404f80020d9c0318007002e00c41938119009e1f1426b836700b22f8c836838d08421f1a027c40b03aa422418b860520ea02ec1b3805d00b2013c2838baf17c62eec5d1838d011107561b387c48233046403187b7064d0466055801b20a502260ea8235041e02240ff863b023207f21fbc46109650f6e0c0815a874b06140618984874707cc28741b5816e06d21a5c18501be0d2c328866b036e059461f434d897a061405e8099001604141a586510cd606dc0ae808c869702fc6fb427187ea172a031c0010a5a00041a5800704e204bc060867300020da41b18df30fb6018a1a5c0ab01320f5c2968000864b1b542664271800e09c40008131211d09c602c8bec83f31b54349411d8b82172415a4017800e016400b811d03f204bc0988bc683f30474000805b00b22dec1b48cec823b001c07b80170fa20164000805b023a2dec1b387cf1ba5047600b8007025e1daa00bc0170ed504163ed80ab01320f5c031c4db0c09005e00b80630e51005e00083671baa005c00080070156026402f805d1afa3b446d283d90b4a14a4823401780020d9c055809900be41548438dd504e2005a060c4210e75005e316864f0c5e001c016800106d203dc02e805b009e1c84060860f1a5a33b46bd83a5023a061406f8dcd07460c9400b40c1800e016c390862d0c9e18bc0008367005a01740278d2b19d635e408e818501be047c1a5834d002f005c30f40bf831e108408f401783f218fa000c05f1b92005c1ed805f020a36ac00083f7002e001c1ed864b025e02fc07b80ab0132017c02e804f051e0e946c58df9046a3b443168fc30182381a1d2c01b001612d47c883468183063c1d24001800e0f6c00b87cf020a192c097872100020c5484484d7025e017c02e804f1b1637fc6d58e07046a0304768818f1e510006325805f00ba362c6ff8dab1bbe08d4060821300010fde00b83db00be13043e7812084e313841eb4105820a0c5c13841219bd20db46ff410580be02ac0828f19051d041618b8f412111005e00b805f1a75005e02f805b002e1cd41fb8105030a3402082c3db000e04e405e802d00be017402d84931b0a33f46d480df1da2084c11a862d00ce193c25e8675024237ec391810489270f6c0038139017a017c02e8623036e19ac31884931da2362a249c05f1b550fde39a83db017a001c016805f01ee026402e805b07ee124c31186331aee33a4324818500ce2e4437e8d5a8c67124c31183db0e6a001c09c80bd009e192c0c28633062606dc33586510e220472311c4bd0c4518ce1fb83db0caa001c32580df0e6a03dc0548633060e1c9424586ab03011c961ed849306da017c00d800b068e37a232ac05f00ba362a325c05f00b63402319c05f0caa0a346ef4493802e017c6ff43f78e6a0f6c00381390e4904160c280df027202f4016804f0c5a18bc319864f0c7e192c3368675020a06dc1fb84bd0926418a39ac00702ba059402f87351881192600b83db000e04e402f8dc30c461d1200bc0ab0132005c1eb40a78422355200bc64907b6001c09c80f717221c94053815d002e017c003874b1832056c24087ee8e97057439ac09900160232311c4c30fa5136e00d800b090e0d1a194c6050e6a0f1c2a9874a8243107421a843b0e561fca003c00720860ca43118120881b2e345c9817786be2e3a090c05f00b22f84086cbd906be2fa2003c623065205dc02f8059000e2f8402c8bd900b204342708b96821b0d7c82640078c46017c02c8be102ee188c194810d024212340d384e70c92062402d8059170a2d5405b8006821b005c00584db090e1224086840c8caf0d7c5c0440d80b2413c5b5400780e605dc1948623024210843ea83a90cae10ac02c804f16e22f64206835f17d218143f3800717e216843f285f70fc33f2c2cb47d580b211545ec87d506821f1a32bc62300ba01645d7462380be01743118d8b02ee1f8432b8f3f0156410432bc7e10cae0db4311817700be2d94653406782663954033440d802e002c206810d0912117a5b2c017001641bc08847e18cae0db4311817700be016c6808dff0f9e) (ReplayFast.packedGroup 6 0xb744d150cd81fa0ff25aac4f716a9432e16c8a0aa1930b6450e50b385b2286a29dc3e309de15942eb90750a761b8c38c86d7216618324e4c2d31391237e16c88ca8a7713bc1f186c30dc218d47aa88df0a7542ee38f90c6948742ec52150c78aca175c30546a59eb21a941c950c585b22812861c2d913f9430616c8a10a17f0b6450349c985b2272285ec2d5134142ee16a8998a173290416a8996a16f42d44e5c2d305b2272a85ac9a305aa2932859c2df04ea0b2a858c44b109142be1698aeea15b02c4013822691bf087c46f4e4580263912855c9b713f6046c41d508781f6214a46fc14b04ea0b4239dc99305ba237a260c0d309811c962a990868e43180c390873b07721c92854c2d51495429e1788672a14b09e47db82eb0bce0adc08c82aca1470b7446c50a185aa28ea84fc4950c15427616e88e69df71b3438146bf9df616c2212c6d50d7e1ad42ec83e1092a109284dc5c71cc111d623a85caa13302b40e4509785aa291a84ac1190c41424e12682ca9d8b3b144d150918bc61852847c2d91185423645f82d511b5422616c88d48e231214388502186724082843ced120870e0c1dc9042a0eb13bc2b28534a09f036c1344ff985ba264239ac2d7209d1ca639487350dce3fe2838c2d913cd41be16c88c6a0c70b4c82ac2d913753fe60aa8ff8a0a70b744ce505185b22712827c2dd131d1ca601180250e5141361a3850ea08f0eb42715043875a16a2820c4810c0940ce7688382a05f170c72e4ff7875a0e0a7f6c2fd1f8717ac30c44fb84f213ea743ce8715410cce19983b507053ed62e482cc8ce719cc30c4f8985b61d62603c07500e6301c3c34f7f81fe3e0a603cfdf0a2e301a7b6c43b0be13da60408e29082610541968f5b820e00a272ac49b08c937ce72a8df29e9702bc1824f49891e3aaa7a0c0e502153cb63618f849e530f342cb4f1981fa02ae13b82868037006c0554389804a004c08840ab81560e22776c2fd1dd9001e27785d1000d3bb62f5861c8fcf13bc2eb87e69da30cec19685089aef298c6bb8a689d6b173c2218f5b19f11fbe3f7871a8337066c74cc0eb02b53a1e1708a329cfb13bc7434e778b760ff23e8c2f10fa1395616d82d311fd37ce47682d71495351e6a387f29ba7052c6e6c2eb206135de6bb8a6e9b531c1c2fb4d8585be052c1664d7b89e21f526bcc5d70abe182a6adc7b91ab535de53585b514c9356e10285288fab179429247c58f8a1f526a3c2db05a623f269bc11b1d1934b607f80fd102134ae2ac8565152d33e61f1900e884b0fec212835f098d33ae220842f14e533a61f18f551d160fea592c49b164932de2b280888fff03fc07e87fe994f1b043674ca381f63bb264ec193063d2e3e221840096cf13341ee85f68fcf1f9c29d47158e2a17d228cc3510a3114ee27785650a752d9624a84c896ab076c28748fb8d6a1c3474e48f58ab23ad23f9c8eb05ae29223f7c7071dd11f9e36b86e28fcb064c05947db8fb60b6c16988f48fb7237c16b8a3c8fab23a416b8a468fa709342d547d18c3618642f483288f9f0afc18e47c78bc618623e2c2d305b623ea3d9c24d0b191ea62e785d51471019e05e8066844302dc7a440b9817208823c5c5d91f691e262e382cc82430f0409040c183260302260c24320650a2e14584c08b6b15642da46f587c21bd2391c0311e5919262428722897f120c32441e383c612fa082c19f02091dd6075902e8ed70b8474c470f834a1c3a3a8c5531ec91d362a88f888e97067c7a545418a8239f2373c6e70e6a023a3a2c38507060fac19684188e770e141c183391efd1cd600880130e53089c05883828e4b180c30a861b0b820b1c23c472382aa11ea390c6030e23055423c85c905a11b9e04e809f0d57089c01383828a7314e4355852c8dcb0efc12680b28d570b642a9878a8d530b7c77146938796131a29cc52d05b214e4316467585a60b643bd46738b860b2a32ac255063d18b62a887888a7318b416c853900f201cc03b878f1eda3e2a29cc2d30c5a0b6403c80770ef60bc432a86750e1a1b9c33986470a7119d6246807500f21aa436487a508d21e0c25287808ce717342f185f30f19195603c80770c3618642aa85cd0bc614e43c686e30c9f1c1c2f9464b838a405a324c15503f918ce2fe85270a4a093c15083bb1e121434318c1d9040918be16c878a8c5b0b643be462184f20ab230fc0fd1fd914b62a987ad0a5a1de412d87688a5b14b42a987ac8c1f104c2c4c5c10bf514b630f85890f62183c3c385e50ef214b42fe460f8c1e1b8437785570b31183e2c487b100f201dc7c587b3208a14b43bc45898b12183c31085550aa21ea42ac85570f661e1c311c5e91ead188603c80770a72187e2a887a88c1f1b8c383860f0be617543c845898f2a0b543bc452d8a5a1ec403c807705860afc30785391f161622307c6e30dc21c1c3778ee90b3216263d985550b0f0bdc811452d80f201cc29685870dce1aa47b487988b0f01e403b8539201a3e2c2aa87870f6617947ab452d85aa1e5226dc243041512fe14e820889270764104442389e61544285434d8b3e3f2c2fb434b819e0242194c3b9049a150c2c54113808e044a193c2db05ba2682192c48708290a3e2ee85d30bb22d0a090c367024108d62f684f10a4907fe0ff8be90dca2fb20ffc7f1051d07f61f5847883ab)) (q (ReplayFast.packedGroup 6 0x43d6448837b10d9436600d85c11c2a272400d8c770b8238542458ff50f0a0b4c85fcaa9086e114442e4ab182f605fc06581ce95532aa42ea90be95532ab45548aab15663bb455850bf85b2414487a89bf06f626e2776c3cd06f6075263bc27905fa17ac3e882cb029e3bb411381e718ee3fb2776c2fd04f20b2c058824d09663bb23c2c48b003642fc3c24e378aaa35ea3c2ce370f0a4362887c241044d1e1600d82d91caa1e1450782f11d1e0efc88384b2a21b3924259801d220f067c19d50d99c6e006c16c8e55141e43262f18e149c6f006c2458e37217f0fac7f584bf02aa12b423e8383004e43dc2e18e5520cb0bc474082cf20bb093430b4e898ba617545614e379c6e123486582d913fa274c41889f106f60f9c7178e8908c93f6613c82fd0bd643e415a4edb8b921704166819f1cdb12cc71dc3bf0c2d31de1f785c90b820bf43e882cb033e046463b4e378036432c16c8e5513fa274c41889f105e238bc339861b0e0a087c2aa86e11c6d386e16585410b95385617886188037122c00d8e0d87d63fac25f815508fa0edc19d84b89b9f15648324a158ab20f2c50a4b019366288641b8e3b078a39b2509c32d07051f362ac906a803712c400d47c985b2287a307c27f09ee172a1d1c2d9141d006e00d8edb217e0e8c16c89fb087220ea1d1d0fd05b2287451089dd07960dec4fd81d5891e3cb4712401b8c1e3b6c00d8a131b9e43f41ea8e0d03aa0f1416982d9137e281450190a50ab226b44f785db092a3f620eac34506862c0457f87c90f9a15641e68af7092a10d470d8e1500c6101427885e507460752706c49105b238342da855906f60f344e785d91fb310d482e4dcf9db643f485384911b9d3ee675589d89c7313bc2b28fb91fb1183e5098edb091638e416982d9140226fc50290a51fea26b44f78a030bb6274424a85590c160f2c38f86d5098e10ac3074e3994263b6c00d849121fa0b4c16c8dcf1c1a15642da837b13b626e485289cf134e17641f3860b0e361a8c73d88289c1b12444ec837b1c19373e16c8a1913ae0f2c1ea8e189427006c76d90fd14260b645008a0313a215641e589ef092a10dc50ac6f920d5284e2e7849105a60b6450990c9142a15642da906b06f61c6c3838e391051285616c849113b20dec50a90d91de2373a706c3d5078a3832864c9b906f6441a509c2d90922414450c89d70796432450990d9136220d42288e6d1c75442e0e0831ea1b337347db85ed029e054408c8f68a193173c85ec55f1ce1426e16c8a029db7430476d90c2a0e3170420285fa9ed30bac13c8c769eb7122c2e284f709ea3d6c20c4edba19643f416c8a0d13a60dec86445b38ab20dec71b85b30a6a087c16f85b9059e052c71a4e598a12426c28849ff893641aa25bcfcd1dd10e8e14085ca820b14ac29383bd06a9006e040801b076e041425b833b815a06947404339879a1f84774401b87461c941bc848b097e396486c82d900360e141c380af075a0ee419c833b065a35ec20c90e1024627fc5108a0713f642ac4ee848f0796342a4ffca1513de42f44ff4a15892216d475d8a1480370b6486c84bf0036122c1bc910b1446281c76d9071136e17541c3802700263da421585f50e0a1b0c71289faa2170b6486c84bf0036122c1d187252216281450185cf0ab20e1c4e8802700260f2c7b4842b0fc217d2885c4bf0036122c1bc85b5143e173c1c3802700263da421585f50e0a1b0c71289f6a20f16d416989c6a1b312fc1d1872506f20b644fe8a0d142243264f8827387ce126c1398464a15b126c305509583be07ca838cfb7070a42b41c34e5585b20b4c4e0460d87ce39522d9c5590a6a16cc3064dfd81ee069c0bd47d184f20bf4166472984f20bf416543a3a1b21c943e883a28a2b0cec28443a387461454388c4850e521c4228ac72507460de472c90cb212a0e141c380b1075a0ee4013822720a23edc88590c920e2434c1e582d91402286c4d883e3092233e46bd82770bb637f470d86c51426145436b50958746432c1bc82d913ce280475a8a1c8747441c1d141d5805209fc0ea4d5b9f6e0bac84a43a38e4a0e8c6ad5067865a0e1a6adce5921960e141c380b1075a0ee401387d1214e442c16c905113ae286c50e8d5b079612448338a12a2170b6450c47d18fa24142853c2d9140137be35186c48fa31f448534ad18b9e175456843a3a1960de48288385070e02c4013801306720cec19682271f6e0e8c301841308560b6450089b10baa17d438286c31c4a27d25f3cdef1bfa0d8c5f3505185a64142884d0d920a7414c4745107897e4362882c2d913fd440e16c8a08a203090c2d550bd892a3aea525d0bd149543fe2f684fd89fa172a87ec48b1fe9427684e899aa1f7268c16e88eea1f3046416550f785a20b341258226a1eb17d438282d90d8627044df8e25137943ce1e284c6a1e30b644e150ef864e23b2876c2db211143ae2418ff4a1d31b8c35e851aa1cf120c1f5804b008e10626c2cd851d4543962a98ed0a1c7154c2d450e184f2179c2e54b5596aa089a84bca6314de299484b8a66a1bf0b644f550dd87ce277a86dc2d913c1425e2488ebba0ea3aec863508fa12e2672846c15b05a12c8e1f08b228e6b423c39a908ca11f0b4c16d908ea1b30b6486bc2db11a1435622d84e2a1a70b644eb50d1948a0b544cd50cf85b6) (ReplayFast.packedGroup 6 0x44a62ac8596a24f2d5411391258022009c1a351239b9a052c22382d913a627f48908a0aa2333d6c6e6814f02a244647b4cfb7023217ac7b4511980363d6c6e6814b18ee0b644f389e113da2734248837b078a11342344f5ba2321f440a58f5b05b20b4c72a9051137226fc221912186f6447e1a08ce8a23b0bf47f690230aea12ca730cacf1cc2142a7ddc4f11f7544667ad89cb05b20b4c72a9051137226fc886c37b1d69419624690c69fc30f8c7f04f5b8036418a139c44904e538364e48a4a9c03418c3d04ca784b612da63bc2d913c52ca613f82ca963f09dc2ea8292959f171c27b90f69553044438747a193260b5451e46e786762a442208a6c867711342238a6484e72294220888683d7028419d401580fa005470541418f0a0b2a00cc01903d6088c0594017828211042268887002e2c520a0c273088e0502139cb0f08762c7a0a0c42f1651048e2e785d50ba22b3a00dc48b02823fd409183430dce0d1400d82730bc6441c30285030e5e41c4870842b0c1e38343d187a11eb50506091848b0dce3fd41ea833f00362aa422e8141221a0f3470b4aa994fe29cc52a8a8d15222a3c1bd85d308760f1c35246e789160fac25f815508fa0edc509465b954212445414141889a329a091c2731552122c7fa83d51c02178c00d8c7707d63fac25f8155095e104c20c848d08fa4194091842b01ee0de419986e70c2635ec88e89f522320f2c26386d10da61a54370865b0dba0e5c041817d034e447c8908141023629dc8068a748283050467ec36319f94486426900d1095447e519900d146144665288841144e295c1e6811b223144761ea8a7314aa2a3c51788491516046c1e3911986a233f263bc27309162aa47008ff50036436463b91071f923832883c5e305e2385474783bf096602848834e0da21a42841e590b32172123c0ea84c706f61b4c3518e0ca21b29e452d8a85153a0dec1e281d49e5b24342478f2c9a070dec1e2846898ef0f542458a7f14e629545468a8f145e21241bd811b078e340c63b8127020e106286cc385217f0edc1dc909098ef0fb41f78387024e340a554c48b18ee0fac5544edb85aa263263bc48b00363b6c63b8aa89c1b29dc4268a331c1a0f9c73d50a1a1422642580c14b16013b6e4e78a91194f29ec21c885098ef122c1398ff50036329c63b8edb14853bb627785570a6d3b6e76d8a9f150e2a8c52e8eed14f53b6e76d89f5217e3aaa76dc5d50ba628aa653c5c105e23b6c70a4469898e329c23450bfa166123c85c50b3932a0b5451f4e0d9506123c53b427389163834139503d876e12e27e4c44f086a2112139c01b09163fd41398fd909620f547e483cd1c313f667a48a89091e29f27e4ca7914b62a14552849b078a38627a4c495092229c2744c3c70fc109ce53f8a7314aa2a345498a8f06f609ca729c93f05aa2492554c45d0825273e4e78849087e29ca4fac99f05aa29224e7c451086e21123f8d0f702f605fc00881c1011d1c3e55882cd032e05ea19ec2410153033413640998d86026416a8a47147638d45204099933a264471a89968037122c00d833d01320fac25f8155095a284c23e4099867a0d141a1848b00363fd43f885e30c0a140c39790710b96103c30782810e1e02647298f5b1c9202a484847f18fe20b4c19e8343070e122c00d8ff508ba380485f8aa9020e049c4e7844d05b227d2705c2cd059e01fc3c249f5907210e44fc49cf9c0211741ea89cf21660b644fa4b01891a40ba4faca0513b6382c50f49cf85b22c044e789ad13de20bc4e8811b078a34224e7c9f5139e382e1bd83cb1c15273e4d389cf0baa3d224fac9f50ba63d22580c9d913ee280c2478b008fe30cf4245801b1fea1fc24f8c07d00fe0b3a054c0a9207a162a3f8c33f1c020e8c79e8e8908ba0f542fa870b0e061a7435c82d913fa28344e989af106227c408d83e708520f1c3f8837695530bc424584150b82385430b8aa9077e392204bc0cd1fb9007604b80a1039e00727adc7850052054487b4e018fa205447004f3d88a610ec4464e018fa23f640a78124955306040bd8fdd029e027c25940998e1e06040bd8fdd02a20264014478584fe0a04014470f80fa3cf219ec48b00363fd43c2833d07d63fac25f8155095a12bc209848d08fa1f441c18333004e43dc2e190650dce1c3c55483d51af60b4c16c90511372271c4de89c307960d442ab8e00955310ac3e88ff505a62aa44e48aab8bea17542e98aaa95531c3436a82d9098e26e41e589c68dcf3a04167809d0dce073c0be433da1b212345548e4f0e563f24307910d091610640848107014a0edc1dd8e531eb60cf27e4c48b00362aa486c8e4f18ee171476d81a505e212cc7e4809f080e073c0c0808f2223010c2864aa9a222436400d8c770f0a122c7fa841915520bc488c911b859e0b3403f85c320c944660a7816f09660c7c889c0b1013e09b2888d0d9003631dc3c2848b1fea3b6c17882d3217f42fc4e450d980361e142458ff521b2104c21591130bc6385488851138916006c7fa90d918ee1e14889902f1553104c21582d3155140be8178e14a22f0b1430c511585e20c72889c2d30916436420c816f082610ac00d8c770f0a3fd455487cf85e21f3a554caa91391436600d8c770f0a122c7fa85c11c2a43647e4842b22230b4c16c9051137e26e44e38eed1379)))) (q (q (q (ReplayFast.packedGroup 6 0x1c6615082ca8da3196c364c5c9050211f41db83830026044488c465b85a23e8c166464f8d9242ea199c24b00360ccc72a8dfd02960554397842b05b2274c50589e3224227f2315c3f321ee004455445338c7a1432199d0c104960ccc72a84cb214a2b3c00d90cb05b2274c4f18a0d135e09dc2ed853313fa1214388848d142a1c6438d86830d5e18ac50485e50bf610ac41880fd08020a1c19f865a8c5713bc75d86d706f218aa299c3e306f614cc50485e50bf610ac41880fd07fa1acc35686df1c621b042d9462b87be11f22cdc6cd0dd9132e56785531cb2142c02587128667092c00d814b02aa395485290cb18ee0b644e98a1113fa26bc1bd83e304ee3d5429986c514121ac42f285fb08564334418424b800e05541d1824b13420ccc6fe90a88667001c0aa801b1d4e0e8c1258aa3152229741e58a9f13422a9c3888559091a0ccc6e68a37142a1c74313859b04b62542199c3a31496092e00d800702aa3a9c1d18acf090a193c1998dfd0f42110c125848d13ea42841e584c721661b441f086af07fa0fec07b833f223244440bf424b82aa121423c847b0b921c8412543338c9e006c00381551d4e0e8c2428711091a132c6e68a2108860ccc568862b14be28e41e585d51cdd18ae2e7862b0f992b466e68a5915a23e12199c155159e121455285cf0c562a7475190c720d60b7c1998a96944312345278a6914de3d6453544cb891a181451081a7216a423c85089f50796132c3e64a2183d640444e4c09f0971193e00d83a314ca42c40038155139237f4327871b0e0e0e8c6e68e2b145d27261d18a428c9f006c0038ea707462a3c5468711196e2a4a1d1c01b000e3a9c0aa89c91b9a37f4388848d0c9e0e8c16c89eb1436276c5118a1f136a0f2c50a871f0daa131c21689f8942b15642ed860a86670b3c1668555023217242e1852f066611f2327c01b000e05544e48dfd0e2212346e68ea70c9e0b647b484431f72288450a85d50bea1c0c3868e310daa1f3426383cb13b928564d38a15136d28864d98a2113b13ee65688a1913ae3e161e58e6e9ed312344f389ed139a27a47acc5cf0ab20f2c738464f8036001c0aa89c91bfa1c442468ea705b228445058a0d0b9e1f34327871a9bfb0bc488d49c99bfa2722753c4851fe93a2e1db838284970b44166824b224d37f60038155090a006c7fa8e5520c6110c16982d91372271c4de83cb0ba617d47ac87050da61abc2668dfd1f5d39861a08e688e230554242871108f532de24687cc971f156412e84b6960303f47f747e784a20812352c1db221d196e0f6850c8a7713c4286453387c614ec10f87e684e709dc14a41d58aa6422a04cc5530a2100c652a8a7f151a0d041f1837b11063a2c23540078062006c373809904e6001c52e8a6d150e2a7c1f18ea6800f00c400d809904e61b9c0ea800714a628b41a08e2b0e0a1abc7348a70800f001c1f18341171e220c1bd86b51fc628ca234c3e306820f145c7888306f61abc32d8f84800f0f8c52c8a270baa42842348a5f05e217d43858627000e296c1e68eab1ffa165a003c2f114b2154c7fa8ead14ae001c13a82cd059605cc8938241063d11ae2328b0108d511a62ea84911d56296c7f28883067e1dcc65b8a5683ab00c400d809904e61b9c5278a63078a29a41bd81d514c109ce3738a55145e2a44532853314fd00c604c815d04e611a435282d90062281450d89db1a070f8c1bd8441171f0d041e28e6080630b4c16c84431a0627444d685d506820f142fa87050e1a1a5435786d507322e3c26384cd006203f47b1c1890369340e22182d305b20f8c681853307c626c4753c341078a0dec730c3fb0726374e35386b29a07269c4dc89d704ee175417885f50e0a18d427789d50bd23ab470a848d1f711a9616c8a0f13a626bc4fe84470a670d042ea8d0288d3006c63b82d913ce27844e689eb06f611341e281d513bd09ce00d815d08d2374c16c8273140a286c4ed8f63144509ce16982d9088609cc4d689d1140e17541a083c50bea1c1438686950d5e1b541cc8b8f098e133401880fd093206d2139c44305b214cc13989b7143a17541a083c506f61a92139c4430b9e1244139453387c6110c16c89a713ba275c13b85d51d6a12447ac85f50e361c1430585330c69374e00d846905b2283c4e98a1113fa173c22383411a073a9c441446998ee436c16c89ed139a27ac2e78491089a09ce1e28e6e813309cc00d86e708d21f440a5814f02a244747f68f69091a340c6e990b907c6026436884c7079a27d2681ca4f14c629a46818a6488d3006c13986e704f211a46e98e6114ba2a9c5438a9f1ec70dec1a083c519f23d6e7b183929cc339845298a8906820f142e785f5108e251c38580650d3139866d486c51cc2052c6e690b5211e42841bd8cf89cc33f847aa8a5f06f62a826e9ca5514fe2a341bd834119d2374c52144698036293c5378a6314d229941bd8491078a35dc730846884e73d6c13987d1029e05447b489c884e7006c86f89c91b9a052c13983a305b2288c5028a1b13b61244681511982f605fc065808e9cc3052c2a98e609eb73d6c88c801b1b9a053c0a88f6902963edc89182d92262154c896513185b2449c04e80b1048209341eb85ad225b110c2fb87050e161b0c313912d143a2774503912f87c638d2896cfe11402280c4e8912b8796) (ReplayFast.packedGroup 6 0x4b40978b94a2370d041cc4e9b81363a6a888c24f040d441e81e847ca1f3094c2c850df86fe1d3273ece8b08f92c8e73e8b231635041e08381510e1d42c62b4874ca07f42c42d84d458bda431c2e54ba5974a2e7481f8d449e7b113479e50dd8562436e07785caa0db381c8368e18a1a713cc2a58ef30a15431e13d90c6a19701143844d6f813a027c2c84ba5974a35ba863c27d005143062c885aea1772e142108be0a16b094410350b187ae0ecc2d550afa15e2a4a854c1b3214941468288ab0a14b0f142664ba5842a083c5d250978bce0ae2546cbcb1b4a084c6be4899908e126c4224533951a226424d888c88831104299489f913e423e24788969adf35bc81f8bb4a0bb012408840e781ce03a42e5505784fa0ab282ac199097141460cc817a967326040fb8b38a0130fcc23c50078ba22caa7ffc3c514b51fbe3f7906a9e2b0bb478a4cf78912181258accf7086233dc225885c8c933e04324838387e20e0a390c721137d225658a844911293ff622988429fdf111c229887a93bf111c21d89de9623111c21d8b1099ef10ec56d4b15962a10f44434895885e225267accf716fa0d9c67a4ad38b9e17545694fe582aa11f21e7c595079d3f8e04e809b06093f3e19583589f730b6449a4e79893639e27d1c01102222e42676c11b19d93e16122830493eb27d44e34f6991ea42da7aec3e307c22b7a7acc5591f9a3a7273cc3e71cf13b9615c85fc9d770b1419945198aae1462758c5d91caa182a50ec3e10bc2046c50e842702961aec0bd86af200d3a9e16c89369d470f9c50e4e9b813e12ea180c301029e0b3274bc4a90c351f3e0e287ce9d030f8c86e4e7d87c60f9c58a4e7b85fe417416546c78d8e38d2738c2d9126539660aa82cc9b0b126c6c2476b8bb2046c3b58e559dca109a494c2d305b224a2712c3e31b0b1c1438186c31c62361423347158b9e1c526e7c237018e098a502cdcf1409188617e85eb0c41277621b89dc9c43254c6f7c2d91275373e16c8a869aef15c480d85ab1e2616a230ec48d0aaa1872532c2d914c9340e16c89f895571c145554a1d8bc2046c50e4cf98bc209dc2de4a1d943a119a675cfff0dd92c1e032821c8c4309e487c86208c1b0dec3064af995f2126c5834cb78f8e289c2594a439caa290a63bc2b9208919860708183018a1982568c14b02f52a2684d8a84940f281c16c8a88959f10e434b8e2493eb0b4c4fa49c7938e2922554c2d914812a362488495111529fe69585571535271e16c89c694c703440c04a3d89de177c2ab851b83ee146a513ce8f077e1f1a50ecdef084d28361db84b294031b1c29a47a1804e0fd2390c2d3132d1c468288a468da7030418f46d1a0a2423a315d055147917fe12d859c87270f1c1c9433382f605f402081108497094417441eb8a12012c0f9401b87c24022003c24b000e0ccc00d81eb02aa37f43d0424b800e07ac1258007066605546fe8a428497001c19981eb08821b4a0f5c155090a006c38881eb049618ac368424b80361c4412584850c0a05540f5801b09720294058809f076e3a04808847d062a170422c85fe8da712147fa81550fa237f43028721091a280416a898d1322267c4ca83cb07c2131c36986a31cf62092500ca3b1492289451f83cb07c2131c36986a31cf620fa390c48502aa1c8423d49dd8ba63d724eac0af07ad00c62618396800f006c0038333049627545328a431092112401849d5a20e423c3d089d5217118ce278863293ab340c85049a784be0d324b1c4b30c351fc607781268e47415c26346df8bd2185a364cdef1c49132e12e825b12c511a62cc86ef09961bb2003c469000d1b0612d85988d33096c1a6464f8ab212da31cc14b225d132e3708e311c7111a623484cb06664282234c4cb0666006c23445b3885e11244464533886a113c43d4469948642e423487a089970ccc00d8533152629545328a7f068233ac546837b110633a435986ad02961b7c71886c1099616cc54745338f7214cc52f8a2714a6293c52c8491088218e452d83cd1b9d18e62488a59149e132c506814b14ae193c7f045338a6611a4534837b1aee283484b4469888211a2299ca8914c60d041e2844114e23d2474b8e68874711643004333803614cc1998155090a1c441d190f70fe216d6008802302210e8e24281550d910cce1d18533220e269c00d833305b216d450089e7143a12441a083c508823a5c44145b5934e006c1d185b5066502de05b86390e4516d616c869913da2784248837b0b6a3aec4f48a0d13c91a666818341078a0b64220882f126203f403284010d321aca4d3c01b074614cc19989a70bc61cbc6fe8e150856052c24682d9139a274441483e31f9e03f474d49a7a1a627543dc82d9134e27744e889d90bb612442ac83cd1ce12756265814b141a1ee416c89cd134e27744e88fe107c6176c13b8e7d13a928362a985e50ee6283484545338496006c2998aa788b21cba525c25f1261288688c8a11808a05fa4e5c3e7091e39ea4e1c25b1c4114ce00d89c3090a05543888acf03d618ac32d85c9050211f41db838300260cb429991188c570554125848500362b3c13c862b21c1270e199824b00360b6416989cb20c641444df849113720dec67c85b51d761b144e389c30d623c143b9842b067e220a506c04b065e4252505c04b14133ac41a3471d8232)) (q (ReplayFast.packedGroup 6 0x275425c4f218a9e18142d48f210bf6170c2b6872b2392120461684baa393153c79085fb0b8616a42b6872b185a12e2790c54f009e153c39584b10f861162789c36706be2f62395c54f0e5e3c842b58f13212216a424684d50e55349e27885710bd2349c29251c7879613327f9c3e108620ff25ccc07f1a9e27c400382f10b8e365c5cc4a0186f628042324f11845a08ac63a4d27814a00841aa4c198b86171c2924bf5810a0e625d8cf110a912e6e693813319c92d3e0978c8a969b30645fa4b4b969a2e6c5a58229169d2e6e115822d173519a603f807d0cd12e6605280a3010201fc7f94b4d969a2e641178bb0a38b184c4f8421984320a1a653c559194d13f62f484fca38700a40ac8e0aa38301fc0408ed4a37f0b242e551bd907a46ee42b80ff0ff946e60aa8dcc963b0eb41ec4ae1838a1392539ca7305a62b82228cb1d08a22202488c4430896228244fc91101fa23b243dc845100a03fc43d45338a66227c45351b78bda0ad22efc4f90a8d146e2ef851a9e27153c2b58f12a297154c789d0e31e2616aa819d0bf206543760cc8193205d0ab61788a270f8e0ab474742b185921d2c70d42ada29644520d0c2ad0562068486e8124a36b0bc418d51b3849e0a8417451498af2161a319ce8f0c66424282dc3c70b3d406e2b88553203616a26bac3bf229130b60cf8c2c9a9717a42bc85269747352c82d8ba29a97352c10982111ab1352e6a582151ae9130e028805300ae2dfa0dcc4c303713c4e8488f131d1d41ae248906aa363174c2478e6e9cab0f842ec8ee1092a10b472a51af890212240ad51ad80861c228d5c04908253a1673383e11d0946a61f38ff08a6f156429b447588ea0b428d3c5d50be5365e27c8d9681d3039407484789cf7122c20c4e1380fe093473d4d8d80c6162c1df86189a270ebc1ad4c5f89c603642724c179b1a37e428b8e129817302c0b1815f182d302e60581651a252fd662f8bf498bb31740b08c6698bf31a40b08c5e98c731bc5fd816118c534660b281631a3146968b1859ea323139427583b123220c7a8d1c2530b1946867a8810a854f082c10382a703c944e6011810a9d8f13cc2a891391d8d467e0718124a33b141c302519b99720d9c65551998eea37348c45197890e13540d1841507de049265eccbd084232aa8cac46102b5464e1b48d00a3233c748c7c0db07b108ee11d863ea31b026c05783d8a3170eb4509498993123edc15f5189834604a28c3c04b068600a2792c07700ea302248dd0ab010a2af443c811b15f523e648d8809036623e2124c849108a125442941e183c209241024ab195622bbe0ca817a807700ec08841cf81a2073a490c129024e026c79248f7892a217642e81b30362201242ec85d035a23da480c92115de21ac0d689009243461c49081ab114d461e0d981b1102146161d583a1098d45ae2a8916aa307014c02a82968ac312042528478892f158424b860aa303038c093517f84a2082a8bec1a1025145ee357861ea08f128c8238476a2f309542cf44c9891e1322314ce670c521a128bbc20103e538ce07d840091f70f8421888fb07f9047e1498297031a047a25bce3322ba12da8bacfa522bb0b7c8ae4dcf873e06446e744a1894217c28b9c37f08ed45c6167831f032639ea8b7c0c7073e098a88ec559223a0c7c12a84b69867012c6194ec9832601f406c8ec8a2db0344275516b89e6151a8b4c56b0b5507f624181fc9a5f1abc34d46258bb2189477046118b8617040aa86111f010fa606f83e9084d33be6778d2f1791459e1bc8544a2cb0d8c6f84ee788863b9a712c4911c49458e7e585f2a2c304bc0968b96a2bf15ac3a6515d84aa0c6a890c12d2241365e2a78d969fcb12147f24153890a054a7d0c4831f41000e05e8002a0f7084483d46338bca18ca890c1852241456e67b8006a28712048a151598bc6185412987c6a2af0d440328bdca2ab165c7e58e2ea2a713942438489021d45460998cfea29f17a42c28616a037406c2b88ead1e2616aa8a6c049068d39ee06c80c881e3185c1268e7b059e03c40ad4f718aea3dc28a5c31b2293091c7ea514785f60be4059514585f2185c1238ee2a287129427346bf8d7e16a28a0c045009205e289fc0ad015e163278bc28b17d9005603e807f0142028c78b8014a27b13d41a18508a277144428584f5068d148e29185caa0ef07145c847858bda14aa083c7850916041c0145007830205f4072863c9a9b13dc6a64cc380520544705428f851e401a5c5ccc3171641dc5b1512392860d044a04f658aa633da6ccc34307da10626cbc5690a8d353e03e807f05a135362a98f649857365c6158d4c986702048914c2d834a0b32611cc231b3230cc1168d569847308c114822f1859308e611822b1a9d4026728852882a7054c8044269816209a289cc241048e151a89bc5530ee6282c845513585a63b6a4eac09b13a944ce6b785aaa26335bc81f511d85be38ca869c4f30a16449c8694ebf815a3afa78fcd6f1e3d33262a9850a84d3027c13441eb8aa633dc2a98cc90c0907762e381dd03d53d460118f509993001c27984851992154c88e912d9de6449e0258508a2470cb4014504d800202ca7b2c011004e4132664c5531eca001a636ccc918da2db40998c58a243037c08f511d89e6154c2a3854b0ada43941c04cc9972a2e0c09c8cc8972b) (ReplayFast.packedGroup 6 0x1b440608375094a2a0c53b8655153e178c25484ab15a2122424687a70f5621348a280b3055a0bc415b831f1466036c275842b08aa28721bac71b152a195454f85e501820dd426a85fa86eb3f5c54e894d0caa2a7c568848909d611544268a6914ee038c1c28375154228cc5dc8a4704be167a5dcc2b705652a8608d8d0c8e372a8456884890caa2a7c060848d1fae2a746bc871b0d462ee41e084eb08561154534908314ed2ee67eb8a9d0182123455085d721792b460e28a47109a070c06084d71fae2a744a6825f14ee01bc032843d04d62ee250eca1d14d1038e06081a3024a03b40778ad10182068c07181290caa2a7c06081a317fe29a453b8fbb109a049454a8433001e0094795894d1cb6455a071c4890182135c3ba8ef901c605ea568cad10f892ffe22a812501c603bc1924ad1a332030252cc7751b9926762448fb11f0d1c1e0cd82cc8cab195455080c1094a2a0c53b83e7091a1b446fe814b08ce1b143838e2f10991f867e685f28d171224345469b877e163232ac0c1091a1d0416f8ee90c0e19545238e8717fe09e4166815519e62a0a32acfd7153a03042468ee90e16189c3a082df20a612240e286550b3e0f0434d478b81ee2b4234dc4eb14b210ac3c58a9c81833f5c54e80c1153e0e143f0842b133a1a644a640c18fc229dc22a8a6901820dd669886ee81833f5c54e87e114ee1154534842b109a0e140608aa106ea34c434d43758b2e15542af8a95129a01941ba83491af51f863f08a4715c2414a679cd8514ed2b862448ae09807180484b85fa8fc30c1c36842b3a2f20c82148c447056503060608fd7153a0a4454f8455212229a42aa8a77070a29647308fe70d650a4614883859fae2a741e38a5885230a447f68a3285233f5c54e80c108560a442aa87e11c550a46060842b0c36406454a8ea50e061a2435c884d14ee0b7c2ea82890bde046c8be82911d2216ec214851705e20af467940c19fae030427183c1070a291c4268a7705e22a743e3861b153e15548aa43858182138c1e08fd7070a030427184e518be1e9c3d58ced1806424454f4c038f561e9c0608c5f09ca138c6018ced8766366a601c5ef018213940cb83070c2a17ac53b8a33109a0af4094843f19d90e1654e87c70c32186c54f85cd0aaa458a060c489018213a43e282f10c3647547a7831e818321342438a6909022a0c1f1848911d203ec06090d9070a2a7c66d844b152a174475440c189123fbc601808d001e030481787c49807122447484df090229647f68a3305ae291c70a902f037e178c74c8a7718062a7a7f7c489038e1f127ebc99d05ba07ac4744dfb890e3fd2698c6af1cc22962675c1f71b152ffe16b88e896933f5c6fd4b47933a0b7400388e8968b317c1ec84e2968303fc2004b3f967e2d042b28b44967f15642af8b3e96872d0c5a48557168d2e6e5cd8bbc97fb34c4679813317992c5e58b844b112d2c3e2a58545049a163a43fcceb0b2d16ce21d8fee888311042d9887f087a2c3a041c08317fa2ffa089cf51022547960f091e38416093c16541118092103c7328110a3c3154400351df849e08328eec4550c011b1e12f8da48a6b0dec3638534a3b70b4c4124ccf85e2333c70a4f318aa23cc28b1d1630b2d47662458180a133055474d4f3785b227626bac1550975168e2d1860499b717a425485830c2907a62ee86b90d9a07a2667c31d063635d430b408381062ff4667822f19b508ae041822b1855299e79b83549217027484c4067830a019a440c90b110203ec07f884a9103220407c8a668197032c04851d780963bca8eac5e90c31474e1d68380a3a305f4020817a82ff011c021817ea39f03940ad51c981ca064c0ad4eb19e6e0d6234bc4910d2e119a57fc3cd078a2bfa3c5c3c706991dc62ec909f1d621e2c38f812d0ee13dee7bd850ca1d30f2c2cb4fd38a9e1d440258f229e1f0bc45134d518ad6185a075cdcd1f6e0bac0758fdf056915be2b78f0e986b01945e54a1f823246da507c0250026042a487c90f01f603f4475490f921e03e45354911943e283c1e589da88a324442284c2f81020edc7e94acf891e2b3a612cd51186a30941148c2ea07b072c06b831a964f12445934b31964212545984a0d833e2832804d0b50a8d3f9683a84ef21d13f5e5ea836d17b93d6e3ba82ae99430dec7ad91a880bb01746504d8587ce36127c0c1e1201126be4d782d9145d30b67c08fe5185a40f26cdc2531fad35660878b8a9aa335446cd822d1ab13546117822b1aa109be12385a504dd436e031858f0772152a650c1d919413ef60f282069e6313cc2874e138002384a064c0db0191148e07682cc8a3f147c2914643874208fc32140c9848e03226f6c4870831034e07690da80b3016406980b28c7f061c11b863e995b3cdc71e4ca18dfe3ef2355c24d0772150c3554c4b81663dc479883b10b592f566258bd506ce37b2625c35f06c62f92600c44708a6113443f413f826e04f409f8c4a97fb2ff4116822918012ff65fe822b19a12fe6696888893272fe44c988c701fa22fa4c9c0f901f6264a5fcc82b0ff203fc4124bf397e632825fbcbf7195a0e3c5fc4bf787220e2c5fb50879abe35f41088bca9e430b440ce82ca9217202448580fd11cd38fe2a7872b1e4238fc8e44d2d9a5a421c47751cd9dae2e8a8e5cc8916e2084c64151c98762))) (q (q (ReplayFast.packedGroup 6 0x26c4e44a1f84f20bac6e68fb70336287a7fece291a893fce1698a70903b10ec229881c9fdf180c26885a89fcf1dd41664e5984f239627b9d04d235e3dca7c7d1ab08293dc62e784911cdd3d6e30185aa962f3ff4444c4310896211221fcb17086210fc4444ee786f2283201bc495006d1c1e38382b49cb33d6c1664dcb84f2372c1664e4984f21f4417e8dcb8eea0ad217ac2f5209910de24a8437011136ee12a86a89b1b0b6c0594c1b88ba375a4cec2bf1bad189608d86248afb071403d899d15c115ee2bd857d2099019e0178066876b15ec81383b5183514be2978c1a8d9f1b3c7454d5185e2354470a8e6d033e37f263dc19b05690ac617885eb202a0ac42c3476d8ad6153c6a88efd0b8616fc3b682cc85630ac47db4c3b891631ea1c2c437070930e66c68616986f03a438d41c9832a04a20e0cdc91baa0d7c6df41bb813e02bc0e44097812e0602000c1c1037639240008ee6872303747c7438d98760e441c6838b186d0e466dc8391187130ee61d8dcb071e36ea65bc4ab0c310c0613c82fd0602396465b4ab18eea2ac26fbc0a1015a37da74bc2671cfe3dc474b4e6d85e239b470a4e1b8e96056c1408e1a8d5712943554fd7819a0242372c0070e69000600086e48fcb00043f243f180020fc2667c001199d2676000899c9ef700047bd4c2f800230ba682c0011a0915be000856e9d9700047654c33800230ca064c0010191312e0008c4a9a8b00046a24fd58002470a4c4c00113113f36000901a9f8300048a54ec780023b1a7d8c001230d050600081409f1f00048a34ec980023b227b8c0011ee13de600091709987000466141078002041a78ac0011e293dde00090c69c1700047054f6f8002404a7a9c0011fa93d3e0008fc09e5700047a94f2580023dba725c0011c95191600086449cff000473f4e4d80023932014c001005138a60008e289e471b8436d4649894a1922789c1550fa10e162478384870712942b0838308f514be728852e9e233ddc7524cbd997a316a781c2a322f937de00080af231a34126f5c48d20311e8601187a08cfb17a433e4d1d9bee37ac2318d1c81270d1480f84188083024c805804108313bae049900b00863cc2773c155059d3ab600083f122e600a229fc481094a17142df84770a7e3a9206cc5e30906115406c4ea980023c0a06cc001094a1b2c06c8ea5894a18523b6c76d0a893a662a791688d5738542e082f10c3619cc24086ab08ed3a3625284e49d1315e480c4e879d1217c2069c0d30249146627785189b27145c6ec4d69886e46c25f5cd6917d608446c94c7b9f3a001a63acc7b16c2084463a4e7989023e72717c4831f1d38ae5bb820f16e933561088cd49bc739cc22a85c10649370e23083809b37023c0bc47e18ba21f826c2c55701651f862ab87e0862310dc1c241f983f20c42314c4310c5135de207905c9a97121c2714d318aae165a697c215175934b611282d0942301245084d1987d603ca469c8d305b6267a667c2f113e2333a60cc12117d245946ff424b8b8e170c2e4852b04963062090c1211e262f82679c5790c6533b6728874c8787156c1e1859698df122c20d4c21983a082258fc1f7163d307627b81d90a15058e17e8d5082c330740b1816118d530765fd815f18391f9603e87e48c6f34fc62386371971304e21d892e981f03441904229845230825fccdf51c0a0d7c70b4bdb80e601e46074add890e106a1f9c3e715b90fc61f983f100512f56275819909c5036630c84e501b2138a449c4530876224a5e9cbbb0b2a2fa25e8d0bb17dd2d3e5a78bbc8dcb01fc3724bb987660f625ccc2f105952e5677c82b4831f06240c78cca96cf243c40680ff109d2d5e16d88c896873c445fd4b3f967e2d0a3a2c5c30b8e149a367ca0f0e890dce2178e691a5e0dca0f4c1e90d9e131a5a4c5eb094a18625a3c3cb0b3d2b462bc8c1a95433cc40594a9f9a32307c0af8c12953b13bc28d4a9587720e02489c13516ad227e6968bf9122603e45374887910e227c07d80f914d9221e443880f01fe2142541cc6f22c2332a53bd01d08ed10961e683c715f9036606c8cec84fb10bc21240eb84fa03aa534c5d9213d291e24090468ecf1d9c756426f81b609ba519c07b1731287627c8d4a802b008400a428f8bde0a3a506c4831ef125360b791c891d31544791489580e63c92078c2ff01e1006613f801890ff176473c47678ece35da426c131172900560068014851f173c14747c58b6622523d5c27b21fd1e9e195833508311db62398a0c8e37042c08780491f41159e0c886090acd1bd637a8bd506d20d941b08bd28deb1bd438d836f06d62f6a38dcde306e22f4237acb491bc91a6e3b68dc28d0b16fc2e38eb08cab093c105430f861e2d9a2b8c49520bd11c62e485c11c2a11c472e44c5879a1332213c207098a13dc28543e98ae2161a1c2ceeb0d090dd62af887e829b17946bd903b21160944318410383ee086a01bc3e10ba6110c2fa8ee70e0a1c0c38686af0d721b547f98e67084e0fa42638037030a04b408180c50c9a0532059c0b3168d0306278903b01821492071c2790b950306128869a816702cc1ba8a330f8a195454f884d0166030415b8e9f09ae1154071810f17163af4190437594ee038c4a680b311d2195454f80c1091a213437a811b14d2121c22a8e8d055b01b4816841a8167) (ReplayFast.packedGroup 6 0x2c47a54b25813a027c2c74365964a2cea1b0cbf906c237c41b28de886c30dac1b08dfe9ae32f3c6f083671bbd2cd68c38db495db11e423f8603208522960d681ab15d9218e45281b110d1216e21a885a8a9b417c43143758bae0dd227fc4ff0a992cae8838478964b2c9459a848f16552cee5928b3a95f7123c57d4ce5824617ca5f8c5530a1d25a6437806512d12d3e5a78ce4978b38245e28bf09aaf17547434c9f90aa07dc4394bab975647aa634c4eb09ca036c78e8bed87620f6256dccbb15b62fb262ac46317c52fde69f83671a752a0e54181390266316a451c1ff0e2e27aa145c28b1e2d195e4518b84881b103432b4b6b83ee2022206cbf7081a04b45b54bf7825e31546344b6b9ae22daa5f9cbf717e6327a634cc6706c631a262ac1390266314c1b18c5496bb2d741078b5e93d7355c4f5836f06d62fa24f5cbd906e237c24bfc9df13d6112441c496f92fe0f141e6896e92ff25fc4b5c3c712d533ee69a8bd9026633ea684c1a51bed2e0e6848fc71705355e6fa8e1706da2fb267ad161170915a62b490b11f02365a451cd0d06da33ea146cb85051a2eba43acf431bad21c63ba82aa8e6721d445183c710e1195e67a87330cad3526122826c8caf195c5bf4875878a0f3443a4ba797520d845d34bab9a922eac1b78d809a930dc41b58ba697bf361c6c1835f1b1d2f5e86d854680bf2f5c02f8bde8a93151c2a480811d5134be7778fbf063d2e86697907f1742084c6ab4d2f9ae634bc6a447019c821c028f5cbad1b060db46c74eb7a3d62eb2379c6f31d6e0c6a8f5cd8306c6361a67ec09d015a072a399c36d19f90a2e1458732a0fb0ec42724f43a0fa2f2a68ac0db1e852f4e5e98bf0978b0d9c70e47bf9baa2f2c1b68dbe8d371a6c3df8d15178947a65e58dd506ce37228f3cf071fa242428edd17d2312186289ac97106f625f288bc06502890e0e240838296170f1458547bf8f7e0d7c5df5037840206827aed03713953ae60b483989c5b0f1c1b9c34106e51cfe229843b0e7d2d2617e8b4887870fac1e1832d08f90f7622690a507ba38b2748c2510c2d3a362408e8c934f0f1c4d34e7d879643a48e386930b3e461411c81891d71337627785650a35271e7f285ca934b156480243f39eba0fca436c5591d0d0f0e1f58e7d03f9051e0a3863f07851e5e51f82d913791c4621d886c828f114c0a380b305a6051c388477b85b202ca0a3c147226a26945124147828e1cd2363c2d3115d19761e686988b0b06b44e04147828e161431fc2d523b516160a383c3904e0b6441f42c184b227da142c25b1379051e6e785ef0582051c494828504d61b1a142cdcf13e9051e6e785ef05821b944e385d50be21c2c36c8929147a051c3cb8a4504d6263c34c8ca704b628fc1e08a4d023616148c48cdc828f17542f8870b0c4e1c0c3728dcf138e24a425e815d0e1a1974344867b04ee0b648c1877b137a046c74883c300ca05140a38285030e0874130863f0ccd298e037803900da298a6e7cdcf0e691ffe10480111cb51f6e3ff87da9b9f3d943724b678ab23d6447a87cd1b9e165a487c08521a522165b3890f1109434e1e383989a630f346984d9b86c62f2a291c127025645f4291490b92163caa577c129025646045774d4199762fb409c8d40832b04a40959181013606546cd41b9818a06e27f2c5c3222d3e362428f8c9a4f349c7e64bdb80ea2f6a7bcc9f11ef103c62b28fe4803f02b40784019803e0062213c243084d08ae12a822a8c7f030c31f4fd593e23f520dcc1890371301e2a890d2912b301c44a4ec7a3823b1a0a0c9f1028114662ee8518934b0b644d251d593be0b5458a51c988a610ec44851178b92445c2b050f187b207fa729c44708a6221256dc12f1a1d0fce1f98ada925324a472950d185e230e284cd0990c95407e80f90f121a103867498f9301c23f828e1c55914d102a612280a8a033055432d458599b640642c28d04a363049c8c083ef064941be16d906ea3570b744cd516385b6458c460471b81ca1c6a598cb3115c54666547844314d5461e672813717792cc61698a788e8b17242e182e90e892c96598849116493fc61f18ff0915b0b6c16c88aca2f345c48b9c8ad05b222ba8b8c2db0acd45a6457856785ba24921d5c3ab0acd459645682db1249458e16c90a294ef12042df8a76a20344048a34ee78f9a3e2c2468ee6a22f129488b4e1b9d36139a6fec5e905e237f43558e150c2e067c70d50cb8d16432c83b514b91062a12469c8d322960b744754f278b523c9c2945157838a001a204c4091fe9414e282905294ef17142528a771d494556021804703010cae278903b065604122c6c3430b19452e16c88d2a28f266c16e800711cd440616c82db000e233a87fca5b01660dec54250d985b227a2863c2d9106d39de2fa87050d5e1a0c73b82868183422c301853b084603042734e6b8a1a14442e28e6aa13f02b404d826c9ffb09ac06e40c19e8a03022c6c4f1068a3ff2101c2030b19425e14f8f34a0133f7c804456d8ada40924b2c96505a62522841c207216a44027f9cff315bd417e47c81ab03622282829c4050b9522e616d88b8a08f104430250278b8e409a817ced9205a1442813c1dd0a1532de2f5872902323922181c5eb060632da80fc2d321a1406e38d8f90a02709e41758dcd1f6e04643ba91b69393)) (q (ReplayFast.packedGroup 6 0x21419d85530ace02cc8d581b50baa17c438186890e161b6438286af0d2a07dc277851b0a3a155402b811f1cce04044ca41b5816617542f8870b0db20b748a38cdd13450216030808511ba175444485f10e0a1abc45f4085806601842ea816b010a3cc419f8f170be21c1435788831cf20dda042c0610baa05ac2a988890be21c14357808512820d0415940858e6a05ac0308033111217542f887050d5e1c2c36c87030d121a5405981d5010a0a4c0da89911cc22652149ca570682220420041b58aa607dc2778a9d0a3a155402b8101023f0cfc28785bf1ead040673383fb080229443ce85bb07ca03ec5fa82970526047c1e4818d0ca2190a042c16b00c200cc6a6888903aa08242a985d50be21c2c36c80b30bde0d2c0428cdd2355021652f89a3153602140fb82bf184d01860da85d50e6a0c1c22385f10e0a1c3434a86af0daa0b6c03088b3116e0d041e28e0308024294879839905b204047b14061860e0b6416d88cd118a0d0403041b5888e00cc0b585d50be21c1416d86af0aa60b6434e8341118905ae469816b036906be2f7855903530afc25b416b82d617542f9870505b20b6c3578033118d018616c806082d717542f9870b0c4e108c39a8307016621b431481a91b1e05ac46e88e511ce0f2c874912b088639bc2aa8deb11dd05ae2ea886d0c5217cc01985ef0dce05ac1a08ff882d71c3436a87050d5e1a54200816702d6434c2628a54835302cc38686d50e16189c3b28769115e022c4a082dd088643a45a391c70ab615740d781a904c518a64368423016617542f987050d5e18a46c788ad1197237445fc341117d18a64a083410c5122fe73488e0915b108c16e899b132217cc16e870b0c4e1cd40598dfd134a268a314c629128921b6019873a8d3b1cec16d82d920821a723f0ccdb0af217a45688ea520491a7644188ca86ef265c16e88e2856741045a041b5a2c605a6851898c8117022c4a440618bee1c3436a870b0d3a1c1434a83dd078a43cc1bb83990312018403282db0369022e16d88b6806700cc7488169011600cc15989091236154c1e282db0f86377a159c03302d2022c39a82b3115905a616c808a820715ac8b5408b8fc23f5c01991790206266445f898d13220f7404581d51336136c0fb81691851040e85180330fc245e42fb870b0cf6095404581d505ba239c08180651ddd022e436808a8fc300cc748890f0fc2246e6fa88c48fc31f844878735006645e42a9891b121217dc381868903aa0f740d382db063e230446782df163d246e4cc8991078a0f740d387c3063e265c1788f711345243e16c890f1bed1db6178876c921f1cd401987e10aa617dc487870d0daa0f1485281a705ba1f0c18f88e305e23dc4477490f85ba23923f0d1790066243c3f08e91115b0f5416c88d30bde22b41e682bf1ba11f86748808b87aa17dc385870d11a6189c36a87e1079a167c6b28699099a085445f816917ca022c622490f806645e439a886d05b20ace48488d3085617dc38686d50e16189c2f783cd099a069c15f82b2921300cc456c2db119921b621585f70e1a1b5446987e1079a133434c88bf035a3bba3f0ca8f133229543d4c3c70d310d366ae8bc7042a368a019c4871fea00cc46940b9915a243a019cefb0bde164c15f80b92226345412a834d0f5200cc791873504aa0d346fe910905b60f1c7ac89088f530d6c6e4835f1b7e40b48f440b9806617bc15f87350172357c6d28bcb042a22b2019cf230e6a02cc3f08dfd006609547ac834d03a70f1c52f40338bde0afc39a80330173303c03740338e6a3c8c3f08dfd0f5202cc2fb87031c6217bc15f830710da3bbc18d8321174a019416f82ed22fa032c0f08205173a2d445da8bb316f63e940e98033123602e23f0cf23016617bc15f8a7f1e8609547eb87e1187a266c473808514ad29fe059859300c629fc6ee4f438bde0afc8da87349e4715447d3490f9282249448788ae9e43385c4724f179dde112c39dd06f0e7537de6fa88dc90db44246fb82db05b2235c46285cf10d937de3d485f11e2e37dc46e4f17a21217c47438df70ab223ba77dc4531ddf3aa416d82d90ff13aa641282dd0ff53a462268e17119a0b644724e1785ba385a6fbc7031c621c2c31390cf05ba0b6c3bc87771bed385e16d89989bef2d9c0594df585ba0b6c4c84905878a24125a0c8831682251a6f4c6dd21d20de42aa874c8e333f7c38c434b812235bc1a54bb7a21e0c4c1654877913a0dec43b428d851a2f3a5d4c0a71752083c5db452f89f214ba463c8c7118a39844644de184b608c26efc8cd119635a44644db582fe44626ccc2f9229d365e1bd900d1e4628f26c7d1a71df628f26c3c4871b3130862a88c2086973f5c1a585ac9b07036c1eb439187220c7a6c0ccfd063d31ce8ac858a98bb0ee430a4903879a0f1c48142af8bd60abc77c86189817302c62e8bfa98af315c839420d841a477c748491fa3a616a237fcb4318e509c637f827090e321c416648a5836606ac4664869914a21a40d9891e91ff466c5b8486990d2229447f4d33815a089c7904cf5816208325a5c3af231d218e1df84ba8107020c0978b4a901f218c4074a83950633d45b84c9b979e34cc09c8c9a9ae73f4468985a897f316442d64b9b9d9a391c1e985b0825704ac8c481fc966b2cd42708b9a87e3400c1f884789677) (ReplayFast.packedGroup 6 0x45fc74748cb98d62e4c0978cc6918f0d6c1ac809f1c8922fe2f582f701d64052456c48709cd225e2e98f6c91130eec273487190020b6c420486d98e642420b0cc0b169a0d7c0b08d1702c2304463047e1a22242d4747405f80be2f9a3e7d03d0639017e02f836706da379a31bc6371a19105e50784168f57123c50047a99d7e09a425d47a786a238b23d0c007087d1e2e2798bd68e8317b43b981d50656012c8bb473f9d063a4a38ccf7720a51c4624a86e68e031a147e785088dcf131c7d48d788da3076480441ab83562452103c2070f423ef22b7c54f0ade16a2367cfdb12191a5e1f186968d3b097c12c899e8d232fec5a1822f19090abe50787a684f7008c13d82ae8213122c0848a111cf51a3e2248e028b3710bc2cd45198a3234c22cdc3e10bba3fea28cc59b0a310f465828b0b1679036e06d904d07a209b21a9c5eb06a5194669580b28c8b02b4057859085a3054416841539cee03f44134033890a054c019464386aa38f41dd864a8c5330bc62e46218e1a1b5438586270e0a1a543d28e7c8c2b3a743818e310b9e3e948ae8f58846741ac119900e86ef0ddc16d88df06ed15c61f58a77138d15b62308e42887f10fc87d452f8aaa14ba2b3c99505ba23822aec2f10cf90fc624283f08787120c1e140c183aa03022adc07d1ee500061df80008a3b0edc36743ab847e0eaa28dc00711a5137e183905e85630ac46e644c58bd63922019c0331d5912de2ec857081e3175c07844a3890630dc7c842fba2be3a642b5854f04ca099c2d48ecb05f6185c77e85c30c8a397224fd10f028110fe16c82db11ad0f962af900487bb096c5a343cf84720f3a1e4c2d912590e6e15f831a8733035481f42ab8416093c18d403380fa020423d4019817200cc2f680190bde0aac161835385fa3962155c019006602e41558353085617bc16185ed09e209e47dd81a10e7e3cf4100858d1c52121c20d81090e690d4e01980b9055617bc00c82c306a617b40ea8e5905be1b447b489f486a717b427891c11e62163413d9036869b3fac1f58fa10f561632184cfeb07d63512155c0b9055617bc00c82c306121884019430983aa154479887e108be0f5400b826b058640b46e8834d12dd0aae00c80b903aa0c241a982ab00650c2600c91d507310aae15586d11c0227d485b89291eb223d41a08ca7061226e21ccc03301720064798833f055717dc38286af05560f7c1a5c2791f75058e2f581628173006405c84230dc90a3e30a8f4d202d02e61478033069602e408c428f80320d2c019828f0be609e485b87031c621c1437086d11c72407a1a9cb11162a394c21f8b8f13bd02e67b280b886970a4c05c4325a0fa13aa155c3fb1c0108ce2aa9166823317ac13c82fd2046424c61c41018876114c44b40cb89e615442a5856d22d502e639a8019803210ac08c80b903d6040434580cb15c1046605c801900660d4c79e40b99df600660198423196e02e40808033017200640f591131a2a192c6e6814f237212ea065c0db17d902e62118033017209e41758fb7023221c205cc0191d7a00cc00c8317084609e46e68bb70eea0044011810b15063bba048c45b15c101362438e1a803300cc2119013084600640198353000d0066019834b084600cc065801905ee17ac2c38c390bee155404e8251049a1c2c048806f184a189c5d18937200a24aa00cc0330bde032c026801907aa08cc13c82eb1b9a1c6405c8c7a846716fc286845d036b40b47e781fe8173056422e901a803300cc026828f0be21c1434a84230196018c144827905d6373438c831f03261dd40e38d19056a01bc2df8ba30a1a0cfc7e78343068a00644a6832509c22f1405c89828033064c25e846102b23f5408580191f220e6c25184e1178a41b46b88233032218243478691093d032e21180330196154c1758dcd063e0ac40c9870119fa395c5fc40cb9bf601360268423000e00cc065834a81d7415c77c82aa81970134211803304f20bac7db8dcd0e321dd415a85bf0a1a44946c08226809b01341a98032809b00cc0da810f05d619a418f80cb038e143403785bf009a03ac7bd41b5836a108c01985ef1f9e44941758fb7063e089c22d902d038e02c487841b59cca00cc2a985ef05d6181418f84df03690d2e175831a852b114c38841b59b9a46bc0cf819308b613a2042c5511e7500ce2118033000e00cc21181470bde1f3c21181b50066051c0e28085052a0acc16c80b3223a28e2159c9b1223a26da14aca35035f0b644d94085810a00cc080c423000d021601985ef0202051c3e78101036a02140a382951d4e3ee40d78dee852b02cc4a981af129d04062a88cf7006502160198423000e00cc2118147010a040413b85d50bde071403d82bf063a3b3c2be82df048a10ac2f882d90e06444c68a86891a0a0a5424687410f9e42aa14bc3cd1ee10a4e2a88cf6836b3d9401941018066108c04280070066051c05985ef057e3e1c767857d05be3454215864b091a1d043e7810113461ea4552416ba29629aa0b4c5c32289047e897878b1d2504064c88a5b194e297a042c1eb0065018638586270e0a1a546f4403380661cec042806122c502160b48061806601842ea8085067617c438286af02023cc419f84011cce238470b8df502ce0f72080c5d500660184042833b0be21c1435788cb0e6a00cc0b581d500c2))))) (q (q (q (ReplayFast.packedGroup 6 0x184e302803d08d6154c268831f0c2616b2306c4d3014a02848e284ba809f013c39745a390720b6442844d9a09e16a2269c5531fde181225fc4a9095639fa01ec60d0aa600f426c84d30b62168c2d4403d8aa612fc01e85a8883b2f448c98369083a381a306c4dd1fe912fe2a98e4088d7301c27985531f4e3e5a177c2ef063d10c64d9835112f1076e0ed843088cb3c541654431844e443c3e943f1838e06fc6cc8cdb2099006e00d861e871f03ec07c8a28832f05f48e8870882d706946ba403b807200ea08fcefd0e4900ce08f80b30aa200cc53583f1150a0f8c2f7899f11a6065c67b91990bee1c1433f86af0d8605ac19f8f3103da296c4fa815905e211ac1bc838f1daa087c1cd82550461065e469811f016615445528cf709e615441f88a85006629ac5479199032e3a7208fc033023e466429885f70e0a1b0c2188a8f14d60fc454283e314b643fc886846b154910c6019811f233214c42fb87050d86051c13c8a8f07e22a145358e25154a296c31c87d0823f27d408f848911d614c41f890ff08622a942e7803314d62a14651884e823f14c41f890ff08622a942e78a5b006629ac54283e311a607142f987050d5e1b0c232811f091a10ac5704431806629ac1f88a8507c611ac53c86c5086236a21f8c8d3097e2a3c240803314d600640aa8e6302fe0fc453c848d094a10c455288fb0e2a03dc16f8f8d1dea0b3a25fc03314d6296c22185f70e0a1abc7308a7888e70d041e28eb92149065e1f181968067234c042851b0066114c42740338f5e1834542801921ce2b4456d8aa5011200cc0fe848d0fde155432890df22d6076c7a880288113439c2788eb3061100ce5688adb154a3a743818e310e0a1b8400c860d150a2a5c019855500c602242468159097e1fca019c0330e9a283483280b28067439c1bc847320ea02cc8b581db006623ac16e899e95b72b443068b4915092b4651a860d150a17bc53c812b109e046c15f8cf08c1b2b445528e9d0e0a1b0c4698a5b052602cc3068a7895a32b446a38a7907ce121c56d8da90d892b6e2308f6b21fe11aa568c48713ea071479d8a7907ce296c14980b30bee1c143618e352352052c246901102fa033c80b4ac983ee35f2412c0071ddd053627885091e1205322ffc8150e6218cc7e68555109e211442188411cc20f1c35988250c4e17fa54dc63f107d2a6612f881494cb1a7c845814d00961c5a4f1ca6513c529fe12e825b127d29de7928a57894a3a9412986189473082c2f482e8927324e416c8950942f0c846a4831c88a326cc440845119251a866c88e1d0a2e37fa07ac0a1033e03d40144613877e184c87c44b588c212d211ec0c30d4102fe06f8421047a02fa508cf991c8e3322500c3bf2099277e87a888a938f059476091208fcf30743f349b78bd62e543e3452b8a4e14ac1de87b28c8f0bf4323481b8bca116a3e7c2bf0f9d153645a894301f2206a26fc4df0a9926ce54c82d9142d1b3e21c86ce914717642ac90ac86af4074842403d89d20d5c00c803d1a9626cc02588a2936713a41ab8019007a27aa1abc9b3136e13a401e8f0506ae27aa4dbc4e30912266a053c0a7174126ce271860303aa16c404c8f4706af0d5c0ff47ab887a3a8237cc4950df229a207ac5c50b8e03d232bc2890236195a37fc8c71f9e0d646898025024e2e0a32bc6ff118e3f3c1ac8d13004a049c32b46ff9a0207248c089211a7632ac09c8be0885b10cc21688488da70f9c3d5408381061a4634886fe8043004489c400d801a00841a3446d88c212c20b9c00702b3301c0ac82eb070d05660ac8f6a82b745540f9415982b646e41588dcd08de0564236860305d609e42798fbb0e9a2c3c59291130da5056e1758dcd02b605cc18f911308463acc1c08c0682b7373417589b102b63d4421149b1a13e32724cdd0ed21dd260e1bc85550e9a02ca4b7c489200d22c60d28f4e8c630714244868b15c231a41d8918d0df60c7c78a8155019e05f2128c4f10bca041431880b104a20d546bd456f99da35ea1c3c0810aa625bc76888b1070e0e0404f80af0add25f615c85e7058525de5fb8b96916322c42378ff49163154c4bb850b116225de2a98ed10b8a13cc7458aec9163154c76890850096382a363c6c7116125be2a98515075a23a481284f321d63e5a4b0cdab17c2084c6c545159fee462c28a44af8aa61c9477e856b076e23a42d485ab204a12bc76348f98ee63e6a153c251054e147c14e824a807706040be80e50075137e47c84df035a2ba24a6cf012181247e5998ac903ee25f2426c84d22bd244e8158f330b51237e4f58f33051521362a78543123d1dc62a9915b1e7623a47e98a08883f10b424a83e10ee108ce4da82d9146d065e38287030d8638c411940a791be029c0cb820f1752107c5bb4197973e107c5ba40a7814e08541098ccc827b065c0cc87c6826f04f483d8137189d04fe636813f1226213409d8b72922704fc4898b5a925b24b4670836b19bd24b609a892c926f406425d48df91be107c6688cd516f124b6691836b1a41222642e888c8583299c6568888850b0a14497896104ba25da142c2c1050a2b8a48dcb6b0ff908466b58bef0422365248ad1cb15b604c409e8b84921f40841c0490980de03548b648e79a66056c87b48e5813a3c6a471c2451d1d237e5d48d548583097c16048cd8caa) (q (ReplayFast.packedGroup 6 0x55476a81bb0b15088625282210c363a942e0856104ea0bfc764427d82e2242a13ac4a50442186c3558ea50b821584163916b04fa09d414cca131c5d09f60aa81ba84eb1294110909109024352110c00309020ee41108f6684931f6c46d4221894a45642c086ab028e38320fdc45b1d1907a669d8d3506c62e5a0dbcd851545066e7ae84c8830b1b244e5416581e2201208ec2d9006903c616d803481df0eec14c40bf85e2001c8ab919080cf31bc8658006806b2a6c0338057006a213c42880190aa60bec02b81dd0133076c5cc406780ae00d442780030e5605942a987311f8215540598fcd109613bc4208849108a1b4c4239033141a12341a883c50e5e10ac0f4403580ae164c01a88510bc60264739806707aa1ccc42291e71f66212a04cc099006a21442c9884101de212c05f88490796210c420805707aa0d046f88d91224a1f82077c03500ce214204cc03510a2019c0fa803510a2212c04c819a817f015c397845510861e9c422409980ae178c17e827901320ad43ba87888133438417e8279023a03bc4db405781e2213c02b803510a1015e02b80f1017e213a02bc853108a0264078884f00ae019c424884b1f921c4205fc3c71081026642980bf030a026442080f1109e0f1c42985d706ea42f431f8eef05be123441f8ee31a2a192a0c2c85101e200d442740f1830a03c4001816481e3061442981eb01e21fea0cdc83d03ee20520c2c5531e763aa2078c8510006210c07888491d3a2104382870d0d2a1b542394165954e02fc42940f1889a000c42440bf817e210c422842d0c0e0924424845904fa1c340788e9d10a103c613e871f14d21554782884b20720f0487140bf9086211421685d90c0e0924424884f079a3aac37388510133212c033c5e51082026473980670bfe214a033c003109e179473988430682211473086b30d4e0e4c1bc8067091a2264240847b02aa3bba04cc4f10bca02644278cc90ee6154c025832b183a07ca04cc845109221047e483c50132214c679882481331be42aa85590ade02ca033c8451086210421785d91cc20d043568e851c620d2471b860a80af115402b8f051095015e42285d9090e164c85e848d11322d141f58a46809f22fc13d90b4807b0b0c1a940359dde210401e870b0c4e40142aa8034807b225c422403590820f1c2cf8a99107e00d40598557134a212c3118852806b057439683070526273c42486210bed00b6149802b838a4474059400999b6178c739904509e218cc004853b0656399414e827080133d4475983f506aa0a9c08240038aa6410403383490aa6000c268846b06ae419c19f819b0132013c01e84bd006a00ac6f18347064606140b2802d150600245e8835106ce22a444d887319420dec2108d06805b399409390610bce425a004c0571506277c44788910e7a384469e8be31a0e0d3c0c4802d017a037c4c280bf01e207ec00441659cca419c6598c970bf23cd40c78a8302c9063e14f8126830b0d5c0cd80990aa6000c26880350056378c7328067069211ac833804f007a13942fd84890bce049c09f80b51966059665e89de816b22041a8887a80cf154c00184d108d60d5c833819b0132013c01e80351ae600ac6fc8d3b17c232ac6f181391cca277c03385fb1c0a179c093841c80cf11ac1ab90670336154c00184d1013200d46b98df9007a34ec0158cab17c204e44ef8de31b920cfc2fc8f3504ea33dc440880b10e213bc1bd859b10f900d62a990011e0a179422a832b1e6a0a74532402b86ae013c01e811122a5000e1ab819b0b7e39d42fe8e6500061dd43409031024d000e1d58357033639d42e385bf1e6a011401584f5229a13c4342850509ee0264027803d08d6154c25e8a8313be2f4465e8003017a02d460f4003806a350c6248d111ad605940c280032106365201ac18f0a2a108406f8c411a76358c0b281b700ce0884335864d006914566028ccb19a60594001908319b10eae0cd85bf0bfa0d5c73a85c71e6a011473284f5229a13c4342846b20ce0264027803d0b2612f45a983ab1966384469e8df918862a0c683818f0a290eae0228b53024a1dd4340812722822f6c3e382a50c8a305c4408cb116d2326465a80510755145621089c686af066c2a985090b7e17ec79f835689a70d4432b43578aa61dcc6b980991831066e2358639007a013c0cd901706ae1c1c6c684d305b62972269c37b09a50d5e2358553033616a41ab803d009e405c31c84e7090e1d9a1abd06706ad066e7b28dfb0c72145423586fb0336183403291348c1b01944c344d385b62a1a0cdc639110e043c23585150df60264027803d16de134c5b6813f0c1a066c2318b588a2b154c23585150c7237ec3b3c8870f8a043c22d8cae8e0f248c48c837b120d1bee43b88aa8ca33fb40a34639803207ac30981eb013200f431c8dfb08b63c5c6a0463983d63bba309c0472341183644e84491635134e2a98f3e89a3449c2854099809e00f42a98b9b0a16026427a803f00d222b41a344bf84f21c1a027c60d0aa612fc268804f0ece3c143d484d50b61013e25f855308d61834268804f0f5218e432285aa89a312fc2688e0c897f134c25f886308d619146fd9136897f154c693860d097e184a268cff509121cd42a98ff509a216c47f783bf003211ac0ed860d04ce39fc725819f059d18e674d86fb1c99) (ReplayFast.packedGroup 6 0x75c00d811b124d006e16c80fd0c3e1adc34382870cbe1acc353801b0286051405e802f03e219c4337866d0c7606e4043911a855f3c141c180211d3e25044aa896d12ce03f428a428b99fa082a010c0210477251416c892e84370d04347421985b2264a010cf05004104de09f8317026d015602a823a82cb46f41c788f101fa236209dc6011d3e14fa09ac2db123504c65f98c9e80430a2c010816481f30b6c4024021855e0a2c74f8065004203e40fb8135205a01bc46389211dae0274068820b17be04ec0988cc0826b180474f81350ac22eb409d8131171207245bb40f9945603e4479402180ca0abc1458e9f0432086c095802104122ebc0fb84b71455086e75e902d00de01b476c89211dae0274068820b07a6086c0fb820f1586113c63c421b98fe32041b58c7c84330a2c10c88e10ab60abc3008e9f043228ac0fb8065026a086c5af85619c4e078c165421b80ca3a7c1578a2b03ee0a2c0878487132a000c53c825b043619dc3668a3d1ed602ca10cc065055e0a2c74f82db11e607dc13b821903de23222add02d007201bc0368e5b118e3b5c04d81c7001e05848d78908855f29d4157828b85163c142a6c54d14e904de09b8ba085df427c177454d85b227ca220c489038a2b84345832518d2065c18f82f102d50a2e289828b0e5e0d841ea807b0c610d86155902d118e0d82155c1ff1f9e27aa145c2ab0516144c7e883319a26438a145c0131cb60a2c1988eb319910aae2a686010a260d647fa848b0912110474f8ebd205a00e4155806f00da3b6406a83150caa2f7c0bc81f7058e308c4d5454d8a263fd424586031f2a3c3446f453f9c4e078c8f1451582360d4421e86ff19fe460465444c985b2249a25bc2db11e50dbe5928bb886d33adc5d3836f06d235fa252c35906b6009c67a4473806a0b6c40442af85b6245a14ac0fb0069084e21c84b6822b0abc1aa410192fa39ca05fc56705b22d5a023cf3d008e47240808213052a3ba47e589a4808f16cc2158f3d1f4e0064283811515ba0fbc023810b017e32dc0a340bf890e02fa109c003112504de109813708e604c4715421398ea2d7410a821318e111ce09b907888d7091c4714465974610be5418382885b07dc55c43d3925a3494671812d190d06c61e987f9104e06c441843d3914a1614461412f998a2e340978c66853f22cc1e288b683970bc4868904b0c2e027400081ca84fb10e4391417184fa05c40dd420589e236643dc82510a1a0a7c8928204876b0b6c40143ad84be193a1d5c54d01f603f44574383806a0b644094375892a381a1abc6b519f10d4e16d893e84e71754139427d832609f211ec18704790d3e6a784648653169c1354323889e42a20c7c1591ab503b6076818e85ff00cc5514001838a0002111c159143d036e22a84e509d63c1c8c68bdd1a722ffc8a8404d838a46e41758fb71b9a0564771910f0446053c65b80db009a09b217dcea7129d0af631285bb0ed50aae75e910b00dd09467598250854744c47ad429996722b3209ac3150caa2e245d6813b026a2d7c77b8b7684eb19546be4221825e34320a6c27509e6290c4a4827508460534545827504422a442a886d1053235f40fb87b9145d0a660a682750aa22a2c1108a91056e28bc0fb82990069053652182211522179413a82a3056e0532151c22120022a420a6c551076a053214fc5e50656143214cc065205e2eba110cf2104422a3c147c7710031088613a801903da088454585d10be61c2c33d89991486056451789c3129108861478a930b9e26641108a8f1292096c8d283c714a90a3e13a855d148508863d18fcd0ee6088413ac0071e4108867908a551526173c110916b0aaa07ac4e78e87151d08868eb801883f71c746e5416f95060a8c64d412b80ca2dc208fc25f20b5036626d82aa81933e7c22a871a812712940498e890d56194406c80c90d5637ca074c2b9200103660498cdb094a3a2432440c982564112049c6cb094a03648a180e902de024c2f187c722b203242d085a507a6312c0ce811e82571aac5a482b88193024c06c84a5228612040748f6b10d9024e5a4809322fe05ba049c0d92286024c74684a50192026c22d81fd141a38bc0ce918b1dfa2c72064c6ab057a05bc2aa80d9228603a40498e8d08561b2c06481fb209a116c1e980d502562e2c5468817104620846ab881883f705bc04980d922863a34252848114ae16042e08477231637b422d416f894a424430d8ea50b821584163848108ee03648a180e901263a348b5829908b503a62528481075a0ecc788409382de024c1f5810e8127088429f8fe50126178c2e54093890209d411084a508ee14f40b780d90a7e03a40fd8093021509d625282211d4a186c2e08561058e45aa110c16f0902129407480d9228609d475283b304420e0a13ad143094a12042e08477141e3fda110c0d9094a186452b8ea5033a156c2c5416f8c22055406c91431d4a0ecc52b84a5090211ec08f828f0a7a33da08fce790705036636584a50902088406c81c302de158423d85c114ae18a453b40d98902129413a85c108ee158406c84e31d920bfc30d811f065219ca06cc481094a09d42e084771f3608845a480d901d23b4c35584e1057a35dc34d4275844215c408740d981b2043a110c4a51fda000c35584a50902088423d84770b82186452b8ea5058e))) (q (q (ReplayFast.packedGroup 6 0x5341c28a8082db17a42f189b322060e14882412781b215346be823b03ee26ac16c8a2a81e32b145648978810f056465b40678586043c0e68067010d023618a81cc80f3121c8ce40779b26371203ac1eb11dd00c601882d505a61de2039c29d0e3900c601880730be600c42e985d50f7600c403985f701e20564023407381e2049c0b6807909e607ac2a9860500ea01cc03b8eeb180e43940c2808d08de30220c2cc07006207ac7758019044a150c7a88c330ee623e40c282c7070d061603a8073181a225460a40798062154c001872500f2006472f86a51ec20c7c058824d0dd616b203cc07900ee36720b6c62f0f59049e0788705024e00c400c81ed0dc23dd42aa80771dda1e1c03c8f8b02da188c3c7416d8dc23dd434a867f00f201cc03b82310b2a0b641cb8798824f049c316816d0f021df403c80750e0a1b0c7aa877f0d2a1e947d3878282db1c1434a877d0f4a41043c1412785b21c143b4867f0062049c0a1c1ed0031049e03980771bc100c60188126826303f44f1412781e20b5433a877881e319d43ca4031806203c40188131000a10ac09381430a5a00d43a9860501f612047c1879e8287001421585392082050c3938f7f0e85050e07e8f8305b61d72093c0310262001422a8f890f3503c629c8cf6806303c409380310e9e049c07880310fda1ec429c81430fba05b40d68f3b0ec105b6078812700621fb403c8acf0fd1050e07e84451f0500c60188539028605b40c287391e760b6c3934185828605b429c82db030a1f5c79d875a830b001403c818508b21ee479d875482db01d403c80350f3a0f9c247890d030a1b143c886a3056e1eac80087868287050c3cc8005085601e403a911e828701e403a8f550d8a1ac4002842b19d22c041a0873680631f7c3cf874300621f6416d875d0a723cea018c005085601e403980fd0c3e1acc35b86a70cbe1ee43de811b206a050c01887ca824f03c43fa87eb0fc6001421580750f7205b43e085e31c2a1234093416d8fee1ee43e087e3000a10ac03a849b024f3a8c3a340f18262049c078853920921c9a093c005085601d403981b50a72412409381b9035a03ec0b686650d6238cc16d83410f3106e603c80730ea61d5c07e83c5068210046e98394824f049c0a641b5836a14e43e141b58f3614e416d90490eb104ee0fb813787560e0a098c7b105b21e32093c2db0ebd042e2cb861d098d036e1768d8081930bcc17a407f80fe020405180a5176102f662b88ca814f2cdc0fb8aca811b151c54a854a810f221c632406790d2203a017cda11b620c3469440218332280200dc2bf000b3c140028ed706c1001600d800500cd006e00d85530bf63e542df84d11412421200dc005003600842fd85bf0bca122c66482ad00cd008600d848b0b124674209401b805e3b640469071005e17ec05384150c063a7c2f284930e5e021c251800500421c047a88127003614cc20e8e1e8037006c0eb8600814f10448ce408d882e3c1446f402f9cd63c1474f80a7017a40b4046808709463f3c064802f0fe210543018f9481933c148168005082218142818cc900cf0f54155402f800a006c01086011d3e04dc0338533005e10d4450835103ee362205ecf0509b5029e0538f050275029e8168ba3003502368648087800a021c241808c810f001404380a70b920fac72e84b0814f180404380211d3e4624002801b08263e3c20a810b017a0f0c23e83b71ea203241568f09014e3c1461040c988fa0c4c3028f9d0a7a427c7478b2a817b0014046ce4f0bf5021e3a58f8f1e821052002c087090e110400280c9017a02343a591cf082902f62208601010e121c00d80211d3e02f2002c4410c02021c24380211d3e006c00280bd89c6317c2728317090e0ab48d88f050006344c1ec80b1017900162208601010e121c15680211d3e46c400d80db062a0c5c7828f07000a078c16640db810e121c275832500060f6404e80211d3e46c41568441022a31a400d8f05017b082c002c0a71ea200146f1408d810e121c5ea80032319021e2208e9f010e04a40e49189013602bc274800307b1021e782810f0036008474f8087001639441ad84a51f9e0d64689809f0026023405e80db006a2eac0fb91bb0261036e08780db1a6e059205ec10f1102036c2394087821e006c0108e9f010e2204239843d01b6316476c8ebd0236313405e8a3081b7019421e8b6c810f006c0108e9f01b60f0404381f106a244940da820919d5021e30080db1dae043c00d8e9f027e0c5c0dc8493010d06e6300810f01b63b5c00d8e9f037107c63008ed70782006c0108e9f06a206d40fb853f06d106d642a837310ad036e0da80da83af04fc18b8914837314fc09b40db8dea2424086806f1d7a1204274831f05e23a6a05ec1ef1326321c10a820f16da1ffc640408792c2472c48a80b480cf006c01086011d3e2e8418b8beb0a660d9409f835100ca045c37f8bdc805f10f442d401ba2f20e0c010843d0706008474f8f050036122c5318f3b1fea154417d806701ee00bc08d895d12be0d4428c895b038a036a00dcf050706008474f82af003624f44a5894302360d0437f83511bca33fc73281268037006c1e4402f9a1e460465d401b80420e0c1578e9f1e0a0c1c017801b04ee1322017c5dd0bc2257200dc0fd0c3e1adc343828705b21ad41f0815d0b7a) (ReplayFast.packedGroup 6 0x154c28580031c8e0e64508405d8aa601742df850b00ee170c04c405d8aa61f0c02e40838106459202ec2f100ba000c2a9840906860d1430b86190aea12cc0d19095199213dc82380f480bb154c3e18553000601dc02e8b551732170c6a8407780ee457c872810321d6213203bc4f301a62fc43b8811300ed034e8af90e5229a01de06980030eda01da069d1c10ad63f04001845680ef000c0b191c10ad63f0415d81031f9a389c6be915f1f36034c4d9801700ed034e8e0856b1f82000c1478017020647047e6800302c6389c8af8f9b0ad617bc15d8d7d1b8a376428b845080bb02b405882f90aee258a021c527227e034a01bc03705b2010a023ceb31ea20fd2021c5ed0086011c07180f30e6a121c27880191fd217b413c85cb07de17bc16181a11db2080402e8dd70f7e13840ad40f38bda038c37285ed01c6010c2a88f3b0e69010e2f680e3006e011c27882790b960f7c13187050d5e010c4dd90cd104d038e071818e808f03cc60980f3008e17b43a0810b003207b40ac855104c61c2c313867b008e10ec142821d042e0dc40fa852f0b39042e21d89f681e70b6401b40e384f2056417581fa80870b4c01bc0370066010c07182d5147e28ec21d83c70d3224fa071c0370066010c4c8898f132a10ec0794089934626944c8405587da13ea01bc05509e200dc00c85ed0006154c3b9814d139e44f4268832b06123f642588e1f1bb60a74829404380861d04019404389e200dc00c8f511d663fa404480e30bda04141008edd03e616346f6804311d2172483b88e681c705341e689cf04c61c3436a84c7006e053402a85ef1fb211741a6405584c61c2c31380550b0e0fa42aa80330b2e038c1e6814c81c70fa4131870b0c4e161c2aa80330b32095417b80931dc6088a02ac0551a4e00ca02ac5ed00aa05344e780e280ab01542f68287008e26444c780f3934e249205fced9205a143a01bc0371a4e00cc01b80bf029a0cec2f680e384c61c3436a870b0c4e0bf41e6810a806f02fc0a682630e0638c43858627006e15442a980b300661e848e1912b14a100de13180bf0676053438286af04f600dc0198773067e13c426885ed01c610dc2aa87170469038e13187050d5e29841fd83df01c500de38686d50e0638c438586270e0a1abc01b8a5101e644ac05940379dc22d9424a86930616293c01b81671f5d03ce5308a510682018205fc00301e602fc58b803305be098c38286af038202cc47a827a838313c42f6855111d2134419582a91e6902fe0798019017e10fc0e090b6817f03cc05f800309e217b42db873504f20b2c0ac818f0e3a14aa05fc0030066098c3818e310e0a1b0c1568299017e00b485942ad800600cc85c802d06ed0a6624d89ff1146260c711427b94fa29bc7308a5e81e7000c01982630e16189c13d82fd0dbe15542cc82551f86123405980930e0a1b0c00c829901e60c7c7f483f081e7024c07942999dc6380485c8ff1214109ee66d80930bda09ec33e42878cfa336c049827b8af21d3450e82a9121d098e13d85f30ba617dc02382630ba229d48a490b284f7098c2fb80470be6174c16c827b22920b4c4de427b85b217cc2e885d313e5098e77485f30ba629f416c89fa80ab0b5453f80550be6174c51f40558bd61c2c31386470b3100c60188054849b00c41e7424780622d9a121c03122dd090601883a480d700c4035423380621902118c03104c508b65c585a2834317b427882790341080e2f6878504061492115cdbf1b363722107c3cd1ffd07761278243063106e60ee82ca81d706740cf87c6809f013c503820f0012013c075803505a6217a075c04f01d62b941698a8081d7281c8f38a89009e03ac4ba835104d606e46d540eb81d6281c8f3804f041e3fcc0328a070bc60d445f0806f1db240b472d809d1e62004461c8ec3098903ae503804f041e0bf4075420f98ee281a027ca07000a1154107803514e208145408351009e195c516420f800a1154503820f1116081444d91e706a2013c44d881f10b22334675420f800a11545038005040a479c107804f157e25645638ac101fa01941a8821597c201b4655420f940e479c21585e30512476c466820f12ea2c34590806501fa07dc641806d175d083e2f0811b041e03f41f0917b0cb21aec0a2842900ca0d444bd420f92e62c640fb835119ad07c622a800483c710941ea8d0c8233437482540f3828e17ac18182fd04f21f4481184bf01e6147c08c41d781fa39da0e0c2931dc6071424486a51652056a075c5e30c3209ec3f080ea809f0bdc2c382b7009d06e62658a4b137d06d63dc8251211506b6615822b045a354a0c2c00b00de035481681c082db17a42f189b30bd6170c15d91e51591049e2f1899a81e317ac2f182bf01af27c42e0831d0636035c078812704ca12bc0b6861b08fe15d43f24127863a049c18d416d895a3d4a078c31b01e227c418e81bf1d2e049e06b85c304da090416540f18bd617a42f180d91afa049c078831b091a186c123831d01ae09b42b58047183503c64d9891f0532123c07841278bc6061449c85e90bd6178c06c8d7d030a0c740d3812702da07dc1194185863a069c2f485eb024e0c4418e81a70bd217ac06c812702da06146be81f7135d06162f585e9063a069c0938311029a0c742f485eb034e049c1888e7082db178c2f489b302da)) (q (ReplayFast.packedGroup 6 0x30ec55b8afd10de2bdc1ea811b15fe298c4b48b8082db00ac3dc804314820b644df404f87c20d5c30f40438056010c18380e905a629c401a8043145a134c5404043805602541698a85128e097c183802b0086294c82d86f70daa04040a683230069010e0b682d3009e07d4540802b0a62010c830404f8056013c55341f585a62a140b6894704be09e42ab85990dde1b84776821f03ea1ca450341f584be155c23441c786860d147bb416d84f20b4c059855109e6142416980b309e600ac2f385cb0aa2142c19785e70b96414c2c44143935a20bc08d89ee809f181c027802a81bf07ac1bb402b80561c8416a8aa900570ddc0158293140a063c50381eb02da071c4fe8a0302b226b40a185cf0be61c0c71884970e1a1b54344870b0c4e1c1434183cd089a02ac79491a51d5613342b18609092a09cc06f812d0481071e1bb802b052607ac16c816d940a273c0a68947132e1974542402b86ee05b40e38007140a063c503802b06ed071e0b681c700062a120e3c00706ed05b61bb816d000e000c84d41b79dd21c0c718870b0c4e173c7d2864f2252285417282e3048506262e78ee90e0638c424b870d0daa11341e683391d56469426685630932030c118416d940a063c5038377000e455c156911d214d013617580071f0e3b8c8ab82791f6e37345db833d02a201347d1416383c2177a080c10123b9049e10290d081ff071422c40f1841e053206bc459000902de1da803480ef0b5c1a9403d831e00f439a40618aa213cc8968422808f09fc696403d807a008400b855109e623a421184d1204e301c7a88ef30a9211d42bf9024807b00f43948f130fa2005c27991bf008e006201ec03d031e1b9201ec03d00420a4c033403d8006024c13187050d5e1b0c17e8fed0fa212340a5803d00c201dc2338e9507c62c4a03bc2fd0fa23fb4246809304c61c1435786c3029600f403080031511018600b86170aaa052c131870b0c4e1c143618093031e0b542cc83f308ce132a01ec03d13c227bc73089d0807b3a04233401f831e17bc01e4017803e005c2a88cf700c2019e0c7873480c3005c00f855119ee049a00fc5eb003e00860c78146803f007c2f1801700061f2417f401f803e178c50d85e3002e024c00f8b230bd226cc2f585cd004228dc5438a5d1b2e2542010c4ef0126019c4da401f802e024c2f18b230bd226cc00185c305b22a1c0db80b309de297429a814b1cba383200bc01f031e38042e68017003e063c01085f50bd601840a6814721421c3436a8693238e06241e5870b0c4e1c14357869521d22d1c2aa91850472030c187874d0f2628fc1bc82331f5e3d7c53f80b680c3007c2e68017031e00842fa87030d121c1435785eb028e01841fe90cd01fe0b4c16c8283137201dc8c18621138101de16987b50c422aba030c01903da0f8473b83f914e60b4c0308ad4804317ac00f818f028e035c01083e100ee2cc206bc5eb031e051c03b80328043005c00f802105a617ac0c78aab0d5e0ff407f85eb031e051c03b8ae70c2223f2010c5eb031e051c2f185cd00ee006417f81ed0bea39dc16d87030d720b4c5758ae303ea2aca000c0012229007e2f1801f0042034c17f40218bc617ac2f489b3003e058c4a88a6d14f628dc0a680171342297412d83dd0dde1bc435786790d7a399c10b8a3d067e07b4550401f8bc617ac0108acd003e2602010c0210bc6005c16d90890bc618448628e0d0b26178c68185c31cba052c16c89111e59019e13b86d70c6a1b8c36d900d147a44d2010c0210bc61f22010c077000e03c42f18066803f03c40b640178bc6005a000c2f113e2000404981c5038e035c70a8617003e008206bc1cb05e2021c06b400183960bc4000901501ae3852000c2f1040200042f58e5904f207ea000c1cb05e2088c000861701af035c1cd422385e243743e741cb8bc6385400287b9199e135c18b82f11d1e3c3c09e8201154e39b40008471090633f408a8a39012a178c70a903b039506b661581ad045230c2110ccb904422fa2100c4f30aa20bc421184d11de606e20fac38513ba272c3308d68838302cc0898a9d1319063e0788ccf010e3bc2078c2f101e1035e18b80d6830f38ec30c411985e23de482581191c2503ee2f7899c81e700d446e80fb149d025604a818f0aa6000c0c39027000a099422c83870c0a301c0794187800a0c4c2fe83a30b7e1814205850881e7102c5aa82ca812b07040c78553012a1d04213409583821d040e085e70bf6154c813818f1d7e09a406981f51ea23acc09282b5048a3f140798d6f012a13cc4748fd3030e301c23a827083eb063c13480d30006154c3a88d830d7d07060e0818f04d2000c6c141c181d2063c75f90e301a63e1478f8387180d063e0c781a1800a300a0c7c0d30aa616c42d583b30006063c7fa81a10382102c4728a65068e3f4c2c841c19fea034c2a980030ee623a415141a18bce1d042a985b1000623940c7902701a616ac1d98591084623a47e981871e69025604a8543180d063e0098eb3227a44ea0c3d1c10e31059e1318ce482c728dc0fb89508227000c880404389e209e42f680730f0a149c1de91a3008646da085c3d51b21040e2e4865a81a7034c02e8003154e005c22b899c81eb061c11b823d0cda01aa069c00300ee001c15880d281e713642d5405d80ba034e03b8dce8133) (ReplayFast.packedGroup 6 0x98c3818e310e0a1b8408988bd11763b9c7c5802b06f622ca089c0df00321a9470b84870c0a0c7c2838613037e346420c40df81be00b4001892901f701ec149804c81d705fc38940df92ca05cc016c929031e037c0a6895300060bec016917881bf0b64494818f060e45e44938763127624cc0f5829305f606dc49a40dd9c5e00aa065d049005502de23b802a815707f401540a3838e414a049cc1909aa01c604a83d480b34164015404585a61e5a01fcdbd1b72118c68d4009819600fc00480b718323c1c3298027002607cc29d403f819612a42558edf007e11ac02c403f8e5e00e400480cb09ae12a405b845501263b64005803f1cb601b4007801301560e040bc816113262fcc462403f801a00fc1af8c411ac608bc6d5403f9b4e30fc1178d60801b36b46b3822f188d00260068039001a3f7404e8008801b00fc397811108aa399406584d7015605e2004c72f08aa00fc149800d0196025408884cf09ae12a425580b70bc64134038826b01ba011479a80a301260022051c0950bc630e41628a2080e31cbc22a803f052602542f18126807f1cbc06584551cca3be408884d7016e024c038809d007e037c8168eb30145037e805902d012a3ff201fc09d2016025408883471e1a00fc06e826b014702542f18205040e411406f842e80e31cbc22a800d019612a4255904d00e211ac051900b0e5e032c22a8e651df23d1426b84a9016e0e4407540f19aee13cc07340eb821e23fc5418993006a0b543ed40df88462e8c61c831304d5032e2f18e150bc6032a05bc72f0bc6135430c9091016e456408c80cb9fda3b9205bc2f104dd02ae04980eb235e0f6a004c00901d102665cc8d99044d02268cf812507de106203cc0750032010c2f7807901123b6415f80ab016e032c06f80fb08be026428386f30f7e08ac5a58a8c81330b6c2f782bf19ee02643fe851309262b2204cc2db007a33dc40688110bee173c38286950d5e185404c880081bf3b6461a40cb81be022205bc08901be17bc03a808900323b6415f8c35017102ae2f782bf00f201d42158453088e30042be80b68113207403c80750032010c055808881730b6441540ab85f600f40f685f70e0a1a0c05580b90b9e0e0c0eb896681732af457a8f1910f102ae0f685f70e061a2438586270e0a1abc34a86830172173c4d283e501320b644f389a90b9e0c1c13b80ab2306264c0c4829313c502661e383410522398404c837d094102e62fb87050d5e00f416c89ed043620ea044c04300ea01e42f782ff0bee1c0c718803d057e24f44a989430baa022405991750c9d02262fb870b0c4e1c1434a80890aaa1d341bc894101330d041c94089a00a250203cc04313ea01d401e80790bee1c2c33d801903da0224315813301320b6401a892914fe2c1a04cc153131d022602180790bee1c2c00c81ed0cf618fc169892900ca1a7410e40798bde01d458a82d512fd01d600c8ed9003217bc15f8eb300ea01e43df8e3d045501d62f782bf00ea010c1ea8dd5008603c416d80859206241448e4075810a00840a38075013202cc01a84530bee1c2c31380890172074c34c8952817317dc385862700863d6489488f504aa1aa40784099803200840a381ed017217542f987050d0602ac07b8099000d02e603a814700420b648ab82b28133122c0e2915520ee36d40478709213101d602185ef05fe06bc2f7804305fe00640f6802115a617cc3828683028e122c055851b05b203dc0e288371b0e41dc8aa8f3b0c86065438480390a0e103202ec7a1221238e48804043808644dc02e8043007a07ac0018c01024617c438586d9013202cc089916900ea0b7476281c080eb07ac03a8cdd11b102668bc8c01007a048c2f8870b0db20b6486b82db11ae233c66e88c080bb010c00c8a0b11d1010e02e81eb0aa6000c813804309e215a40ea877309a23fa47a88fb11de6076404c832b1e4e14842b98a130172026c4e48a0d211902e61eb87b703fd010e2a9913d0bde017405c80cb028e244c0a180431d9a141415f822a8087154c02e80b90196051c0a181db227a244c0018509207e06e418986050086102c6eb414384ce44ca065c55309e623a42688ef30f86032a021c42b008621d2099c5cf0baa2ad206fc5ef057e00d40c28c34808717bc15f8184807715443f38162805700ac01d816d01d2010c01d885f02da2ab457284d315bd00ee01d80df0402053206fc1f5078a078c015814303f6037c01d83d503960ddc00284590916298c5f481331a7d078e01580df151200ec1bb816d000a11642458aef03c5050e1bb816d03f600ac002803b08b2122c57781f5140e12c40a18a2d029a29c47a4811b078a342c107cc3b07a9050e0a182018076430a0a1c20103ea00ac0028a07092a0f1401d845906ee0b6461d83770056001401d8459091612c40b68aef07aa050c685420185b227ba01dc03b03f700d416c882e807700ac1bb848902da00145778455038a00ec1008abf12e607ec586420183ea0d04100802b01fa00142158e030d6e0b6432f816d1262050c88b420180560ddc244816d000a2bbc22a81c5007628b44a38a7103f7019408d8b8483eb00ac002842b02da07d422a8ab714a62bcc57b886f01fa046c8bd865912d205120fac0df03ea2bcc57e8a5307aa2bfc43780fd12d232e40368be883eb0ddc0b6848b15de)))) (q (q (q (ReplayFast.packedGroup 6 0x5c003409187ee061c236408f9cae0452044c089177e0d9c6db408986be0db45e0403d85f60f1c01e4081828e059c015407f82aa00aa026cdaf06c636c2014c1932329009e68f8e1908c6383a011c1eb01d5005e2a8915b09e6005c02680cb084613440f98023004e1404014407b810205ca014c029044a15242a580798772370a026c01519ee28cc03f8006808f3ed4015401781163cec00b8ccf009a0afa00ec01d0916055400f8173008e04240b68106809b034c334804d0115019e0aa816102f10176072919480630bec2af805c805b00b46e6815501d500b603c8003006200b40334031828e07140aa803102f9006e22483410801006600d801900f6000c442407b8036006403d80df000a1374302801b003204dc03d899301be002444f800509c204342a8880b0ab21b043788679011207bc01a80f300ca0f1c5f4408984b60874032811c80f7000c00c801b01be001407b88850f72264c177812900f6202c2a884f31e7e02fc16c803501e60f1c05e407b803600644c980df0012227c3dc81650bb6221409b85590d821bc437686bd1c6233747d2888105be09442f2831f1a2a030200dc0f70006006c0e2848902f6050483b84e7019e022401c808f235a0044007807b056e049468a8d2f08c901ee00d8019012100c60e282bf0111006e07b81c5091205ec83b801b013e03348858031001205aa018c1c501ee41dc00d80cd06420afc00180fa803703dc0e2848902f6000c83b803100361dd401c8119171601ec02682be8037071483b80890912006c53181c502f61dd403d8e4b20ee0c4c15b85f90dfa119432a91b3049e1d142e282c10fa900c607b8003038a12240bd9077063e0cf4889826d033e05541a7816902fd006e0e2801b063e41dc34581c5091205ec0cf8325019e15f40028988803741dc34580cf09120714192807b0192006c2be402d85b200b200cc0f703e200c400c80ea81130c840668a16803307c42439077038a00e40bd8775003100c60cb84870062139c07b81f102323b5c54181f114b20afa034cbef18aa2e1a018c0f703e204640348487060e12f426a812f1df21dd48c481a3004a0224329902d027e04e45f0811902720a9407b8be9170e05bc5d780c5073a057c0c180310ccd04fe8168976825f03dc0f8811900d21354243813f1bda17042e482c1033a02f40d4812f06da05da0d4c139025a2df41af8b7e833b03dc09f8ded0333171476c850c827f40b407b81f115060462034c487083613ac2728069232e04fa0cbc1c503e203aa0caccb91912165465f41918bca13c412590710b95063e0ac80b6831710e424a82e1057904060f881008313116c40d85fc830b06641fb417f88c212ea015c479005505e623d802a82e711f4015415782ae00aa0b6c37f0055059e253802a82c712b4015415582aa00aa0b0c48500550566241802a828f120401540998aba0262026c1590099031e063814682a70024180403b807630820a3c3a10499050e3018196828306744d8413381a62532093c2e112ad034601c806f00da03448ec412383ca083208fc28105a1006600c822c823300642d14113803210c207ac019136503ae00c899a81c300641e840df8032221a061c019167d022e00c8e0c80f30064193407780322cb203ac01914f501ae00c89da80cf006446a405d8032262a021c019144500f600c8970806f00644fc402d803223b2000c2bf0001007e1f5802a8033007c00c803d00ea0184394402183c2082432a8b28803300b4010801f0aa213cc0f5801900c21e2c8b584d104a60502019c0c301e900b639a801f005a0564021402d91a6019c016843f0042059c385862705b20b6c46783e5118900b621f80210e6a007c2f7909d0abe05640d44021806e01e200cceb30031007e03c8021003e098c38287031c6200b413c80370dc20172016c007004301e4001802d0066008400f90b6806700b400f843e805b00b40198734805b0c1c0198ee90e0638c438586270b9e000c01685ef11a601dc059864f1f4a1f348948ca704aa098412b82df03220e7c3bb806b06361a3415f828905cd01de01982db00ed00ce01980031dd21c0c718870b0c4e173c016808b01be0eb43278fa5134a36ec4dc40df80323fa4774870b0c4e1c14357802d13ae047c4e280df009a00ac03a829113cd022e653877a8067000c24480191fd2022c0198075009a27d2045c0df003100ce015803300323ba438286c305b227a44ec8a19225e052c07540778006234c0168077194e442203bcee90e16189c46889a51189008603d804c803f007c010402d805a38840c78928805b00b403b84431d3a1c14381870d0d5e1b0c71886d5011600ac248888301c23f8475a8f7120d63e4c38a866303160e9c1c5823f018a1dbc035408b803245c406f917280ef00648b8808b115e037c03b802a81bf12140aa80ea811745c403b802b0792181c01684bd00ea0fac13c8c2d22f101de016844d1d3a1c3436a84bd09220a5c7b890f305f60a7c87e8966805b037c0168003011500b6016807701be1b1a016c2fb005a05647db8dcd05d6087c0898119031e0c1c01682630e0638c4385862705ba0b6c3b289530166250c1c1844b048d04660c782fb01be00b4131870b0c4e1c1437086af117a22ec45a853722523e2c2dc88b3071604dc1ff4113843e063c17d80df005a) (ReplayFast.packedGroup 6 0x301c01d88e90196006c2b6832d096a01e43508832809f00a410c800a803706d400040058002002c16c80050856006c004804f1dde20b441d83e107fa1acc3138293106a2694414404f80020014040800900160b6415b85f90052016c8bc892f124e24ec0e28489009e021c276815502f6039c199405b80020014040800b05b20adc0148065015a0714244809714c62bbc04c8b7109aa0e2402d8bef0c86056c69790bb239a26ac189828c815b000400582db05b2020415b8029021e23044648b710236248462d409780020014014848914c62dc41c486430222048200dc00b05b2164c04b801b12660f544e983c70131006e04b8029079a006c8bc810f00ca026476b8b708037025c00582d9079a164c00383d5013224ac1a0801b0d661a9c36e8379180d02663a4806d1971025e000800b05b2164c00280810bf23bbc4188007079a0f544148cb9068203c46f8408180021ee403580810052026444081370032059404b8ac8813302b404c80810052043c035800b01522d8c05c8c8f06a222e204bc06b01020a2c04b40b99f9e344c646836d19210266000809900520204087806b0016001422c801901522d8c03280f8815b00040408029021e01ac00580a916c601943dc80d9026a35f2054d02d1dae01bc72d8c8d1922027c009835f06ba323a052c07d05f502660409178812f07741054083953e318a03fc16100fd0206000808101060c84797808f005225ba047c0010052035a041c31d0642091403e8eaf000201f418e8321015200a4002808302222e441d1408380024004190807d1a2a444c18e80a90052020c287860303020e241ae869a81070c8403e91131a2a13d41aa869a810300a407f8004809700a405c800b800200a4002803508b20064041810f001640b4095808322d1002e000808f056e00a4041810f000a116400c8009006a002c4a2894312a6012c49e80870236314c3ba81290fe20202005c001000a00a4041810f08b200646528001006a019400280290106043c22c801916e2002c76b8cab01270d7c65c408f800200a4041810f000a116400c8035011e3234025806516c6002c76b8c8f06be3242047c0010052020c087800508b2006401a902d16c64004032894b1f9e42044a24083800200d4014800508b207142448a6301063b3c7c3808f202e0694049869b0222025a049c0290776194c78583891715023e78e8d148107000404a8082811b00045318029000a04448928097012a34bc8e582fa81070004014800508b2122415b8aef14c6071401a8a830712016c8a686e90c8634bc67d8c19009634548e6407b96c60d9c647405b805216d2025c02922450106098814c8053000404982b70a4600040258029000a024c81685f9056e102c207840500f607c402d808d062e33f404789f1049602fc17485cb0a522e8c2a083830082020a02dc00100b6012c0148005012640b42fc82b7081e07c4217902d081e101404c8e511e123d1401b80a5016202b45418030815b02fc174821081330644000405b8002012c014800501260adc202805b049613f404c405b8002001404985f9005203bc784404b800200a40028405012617e402d804b056e048c8ed902d081e01ec0f880ad174610bc67e813d0189012e0259094815b016c069909f0191016e00080c900b6025484f405b800200140148405012617e406480a1205a3f3c15b80ad0416033405f807b0136016c057840f174604cc17d858f01860e0c04181c912ee2f4c09c8194819b00040f889d48193000400280290126102c30285070bf21014064831306860d14211860f093d032600080050052024c20586050a0e0adc29f807b03e2036c062c00101260adc0028129005240b42fc840f080a01ec0f88ba3070610bc72b8f2b0106030e0f38423044d02fe7a881df1f61024e0008093005240b40008029200202f67e791e881174384000405d9d9600da014c05d00da3b6401484190b8a1432014c05d1db2180c28840259ca20d54013802500510176000805d03e2008c60c808b0c0644f41aa408b82b2180c03d80af183239441dd8027232a009434f835880bf02f40188e1880bb00043dc807b011602fc60c8e51022a0eec01b80af00be009c02e8418817f0004049c1f10045017e000800503e201ec72b80af07da007c2038d1900be194c049405f8002009c72890bf0242017c05e8030811746043f8841880d337fc1b18be8804f01a468e836d004d01f604a800080f7122c302800103e2478203bc3cd12d501d60aa82cc80e329e45248aa5031628d2035d0010001018e7e78d131b5e0db46d940318062423c4534031893600c2021c3291e7d00f621c843313c500c6248888c805b0684000402380e20006000808a802f01f403d40039ca200da000c001002e00b400b8003004603ac00b81c5057e3e1c7678d09222634540bf90168047008c2f680e2802f005c0754023804600c201bc01f031d00c6000803d0846018c0618d6d00621a147e7850c806303d40188e0906a201d40f78036807b03d40008eb306b202fc018804306a201d401e807680870064655806d17c2019408c403d80023acc1ac82d9008500c607a8031022600f4062404381ea010c01b806b0abe0d441e380c59c120dbc6ff40bf81ea0f540708dff06a201d416c8036810f10cc39f887e8003022c0438000802f)) (q (ReplayFast.packedGroup 6 0x34202800f205a012c06980ef05fa042c07c80431e120a9c84f8ba2801f004c00680ef001e101420580a320a6028400b829b0085003e0008458801b000406983d5001a000422c8c19027a014402a8354801b000422c80d3051200e40868ed7004a01bc0368ebd1cb63b64068809b001e46540928083010a0032028c5830776040a021c0010085013607788e908464704051404b826645e2024c01305420a9c07c40458032004a021c09101fd00fe01f869d124900460328b61205a00e472d806f1db23cc43488011013a089a01fc25902bd00ce1e580c88027012c009402f81ce051c08e81aa8057009c0bc40138a46004a010c3cd078a037a00ac2cd00ea052c367401380d6004c03e83d51baa00540108d7c802b00540158077079a10b4581402b85f62c240fb8aba802b0f141e380a705f5004e03580150002004c463835b027e018c5de401381ea023c009802b02ca220400a802f006602d46d8813b04e900ce07a808f0026043c0008d59169e046c0b7402f81ea023c009802b02ca2204017813b1af900be01c8e271db213040d68992805703d40478013021e02a407a808f0026043c00a8c8b0002046c0b7813f06b6323c628807b1716375402b84d5192a1084022401581ea023c009810f000200240548b630172000407a808f002600240878c510152323c03d8dd509aa138464a8b8b0842011402b4009913e0594170813900120a5407240138912298c07a808f002a33dc0098189008600840a98a8c802703d40098dd50d3600ac728802f09ae019c02480330d3639446ea84bd01620ef405d803f177e2dec5da8bc3179a014c0c6838b018d00fe07a84d71baa12f4028836d19ce367c01f8dc1031a05a41c680c680930004019813f177a0db46d7403381d20d6a017c4890002405c02c817b0776067c0bf401399ee005407a848902ba023c26a84e102a6004c0178033009216d43748fbf1749012600080f509c212240bd8181029e0374384824f22aa421a019c04d1779004e71e801307121c240c0402f85be00040f484c30092019402d8da11b8e00bc01980e7093a033202dc3631b3e36f41d4803280932dec5e48bb517820c3421080e6808703d40478189017900ae07a808f071200ac044818906b100ae08880f4802b00ac00a8dd4805700ac07a83830002388426a84e1166a33bc021860919ee126c5fe806701020ecc2d0853d0f650056015800101ea023c00a805b0b6a0e246618049011201ac1ac405b805603d41c180011c4212245c58b4f09ae41a4021849b008d010e09380e68057000471080f50706023c02d813f0236010c6ea802b202e3dbc08f814320d2126c11d414381ea023c1c4905d06aa0222021c00119ee03d4047805b07063884270804319de050c5c5815102aa05d4163863d093606b4497415f84ba0bea045c3cb14bd01de03b83d51ba901c605791948053123c24d802880d301c422c816b1baa057c0798dd5197201a41ac8337066a022c00c406980da01a2038ccb900da01c4047838902ee0d64034c069022237c20bbc0711972044465c8071011e16d4374853a80e337540af80f2800b00140384043800a010a004c005049100060048000820304040004171800a137a074c001000a03a20b7c0051e7105b60028efe82d73c140004169800a05c20b3c0050361057e002897c82b715bc0004153800a0ca20a3c005111105060028ab0827f001459d413da3ce000209cc0050fb504de00289f4826b00140dd413382a60002098ce3f000104be73980008253001447b4123800a2402090c005039d0476002885c802b001400a411b800a3f8a08cc001000a3b9208ac0052051044e00290508217289c0004109800a1c3a083d0710001040e848800081ff1f1c00040bb800a02ea07dc72f000103e6747800081eb180400040f38bf60002078c5f9000103be2f3800081d7179400040e7800a1e5a072c0050c55038e0028ad681c3001451d40df800a2b6206ec0050609036e00281cc81b3001443340d7800a2182067c00510c90336002886a8197001452240c9800a2922062c005127d030e0028a4c817f001457840b7800a2892056c005131d02660028826812f00144dc4095800a2baa047c455000101160028044811b2c9c5974087800a418a040c155059d01e6002826a808f0554023405d800a18ac1708a2880570014244805b02aa139c01581bd0205016e0028b3b1fc612240d284d71162016c08f8eba80b7001459d8936809f0014494404ba0c20002006c00d0c6d00ee057809f01620ec402e40039e8a000a00ec005003a001a014c005215d0096816806d01b9006e00287348033001415c400b9e1239441aa8013066a074401280b6800b00040058005012a234a005c001012a0004047801b0076019401480810912298c15b81c500320014046800b06822f62005c0051e6e002a01dc005001601f4863402980020254002800b0052436200dc001000a025417d4005801600a400283c9000a00a400582d9139a013c2a880050052012c4f1800b05b2006c1e589e50002020402782b70076016c025859303ee042a027c04f0096001a02dc001000a00a404082b700160b644d4404f800a00a439d404b8096006402d8029000a0f24005404b80960016005800501fa0064027800b05b2000404082b7106220a41e580070aa2) (ReplayFast.packedGroup 5 0x45e40958ed91dae00cc08680c0800f00041698021000d006612f801900da004a00cc25f02563af4644401380ca2eea003c3d500d10006000801f06960112000c1010032001c0098ebd0001004e06a83d68003001c76c803900320d6c0098001005e05c41a88d63188236ac1178166800300641ad8007000234fc69d835f205a34d200cc04b000d004e06880078032007401a80131d62344c7288fcf06b23f44783835b0502009c0579195059213fc0034013803a006400080231832103c001846d20da00c4541804300263f9a00ec023055500660118019006e3e6c055801d000230644bb82ab081e1dd4017817115060d446ff802901a61cca014c2ab003200dc7cd800112ee007409180ab0eea30642078a8320da04a440382dd02cd006600e800100320eec01d8163077e25dc017812302e20d440128e08803300640ab8003097100660ac801f02e6181400e85510a39000600f8001021a00ac245802d011e0454107835b1832103c00c807f02aa044a00cc003005600b4047820f021a000408a835b030a41b42458c19081e050461d8019006200a404683c7044100ae016808f01b5007e2e085c9020e04bc07984070806007c00080db1d620424107814f0242306200fc5c1025e008c028804d003e1704097800308da03cc20183ef020e172460c8e5114ce01c40154051809a007c2e0812f000611b40798403080e30ec107814100be2a0c399404d820e0662025c09f00dd008601080e3078e0252024c1b303f23df2019c06d009a231c65540258aca155401280b300c245aa012c2d30abe02942b2855f0a261554025802501b2033c2a780490b5100960258513118e009402280650096144c7838bef0c122f3c0198eb08097012c072855f00fa032406c80fd00ca08541a880e6809b40b40368ed701263292025c55f0a26155402580d90662039c1a8855f0aca012c01680e7011e036406780d702620dd2025c0e706a2144c2aa806500960cc45f08ed71d7a16ba025c02d008a15942af804d017d01261d78f9b06ba0cdc2a24041888a0102001c0030089006600c8af8802703b400940439e06004a01ac0f1002500ce14d8012804b03bc022401989222bea005c0350c7e0092000c01302d600640018001022a13c403e800b009a080c78483551d661432005c16b08b20006009800109e203ac08c81bd0386002c039834b0f0a0cd4082400ba38215ec0ad400189e201f40b580eb01b605b409a80010232135c26e800b1ed6080a012c2d90131005e0a5869702a9003e4cf82d50191003601980e0800703ec0008459001e0034816804b01a6101400b8003009201e45d140178026))) (q (q (ReplayFast.packedGroup 3 0x6cc0cd8058801b00040038003002605340068aa514d6111453c8e55025a3eaa006c0010006004c0a6800d14de030c710844504be022c024400d8026003c0a6800d0426039c024825f1289003600083cb001a294452781b31f59003e02280ef001d004e09b801b0912013c03c806514c6004c01f8bba80330584023401180020174537400f885603ca003c00f000e01e400c80ad018a004c12d806d0021006600780790032013a009c0ad018a096c009400f801e001e0008007008a03bc16980e501ce10cc00182d90c3e1adc32f801d0912298c0278065025605240a28389229a025c0d38117068233ea00ec001021e) (ReplayFast.packedGroup 2 0xcfc474401180060034009814d000e0074002800905be003e0d982790029002600082df14fa039c53081b3002e40c2002c001003a053416f80f700120044002801f001e29f417080e6801f05341f0800f018612541e6827c801f05340d9800f0336045482a8018803f3b6c05b401d8002010401e8a60801f)) (q (ReplayFast.packedGroup 1 0x740a682df0012004400780e48023000c0068013029a001c00e8005001203bc00880c90186125420f85d90aaa00942ac80cb016613e429283491d0a) (ReplayFast.packedGroup 0 0x3e800b0002000c00380fd010d000e00d80010006001c0068013000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25266 : (runProg 6 (evenMask 217) (s25266,get4 s25266 0) p25266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h86 h90 h93 h100 h102 h107 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25266 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4740 u76 76) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5288 u86 86),Z958,Z958⟩,⟨(R (R Z2162 u46 46) u58 58),Z6906,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7826,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5392 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2377 126),Z7103,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨Z460,Z4990,Z460,Z460⟩,⟨(R u93 Z1595 93),(R Z5730 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2551 121),(R (R Z7276 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3854⟩,⟨⟨(R Z704 u94 94),(R Z5176 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1919 u102 102),Z6759,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2866,Z7607,Z2866,Z2866⟩,(R Z4223 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4765 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u29 29),(R Z5311 u86 86),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2207,(R Z6949 u28 28),Z2207,Z2207⟩,Z3323⟩,⟨⟨(R u71 Z324 71),(R Z4884 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R Z5414 u90 90),Z1372,Z1372⟩,⟨Z2426,Z7147,Z2426,Z2426⟩,Z3663⟩,⟨⟨Z519,Z5041,Z519,Z519⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5791 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2656,Z7436,Z2656,Z2656⟩,(R Z3895 u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z5206 u86 86) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1987 7),Z6802,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2907,(R Z7690 u28 28),Z2907,Z2907⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4788 u76 76) u90 90) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R Z5344 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2253 36),(R (R Z7020 u52 52) u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3384⟩,⟨⟨(R u7 Z341 7),(R Z4922 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5473 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2461,Z7189,Z2461,Z2461⟩,Z3733⟩,⟨⟨Z568,(R (R (R Z5077 u84 84) u90 90) u102 102),Z568,Z568⟩,⟨(R u36 Z1723 36),Z5866,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2758,(R (R Z7484 u52 52) u116 116),Z2758,Z2758⟩,(R Z4018 u76 76)⟩,⟨⟨Z798,(R Z5240 u86 86),Z798,Z798⟩,⟨Z2030,(R Z6841 u28 28),Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z7747 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4343⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4831 u76 76),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1201,(R (R Z5373 u90 90) u107 107),Z1201,Z1201⟩,⟨Z2295,Z7063,Z2295,Z2295⟩,Z3443⟩,⟨⟨(R u1 Z392 1),(R (R Z4943 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1560,(R Z5618 u107 107),Z1560,Z1560⟩,⟨Z2498,Z7243,Z2498,Z2498⟩,Z3803⟩,⟨⟨Z654,(R (R Z5118 u84 84) u107 107),Z654,Z654⟩,⟨(R u36 Z1820 36),Z6737,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2833,(R (R Z7544 u52 52) u116 116),Z2833,Z2833⟩,Z4115⟩,⟨⟨(R u65 Z849 65),(R Z5269 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),(R (R Z6867 u52 52) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R (R Z7789 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4746 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),(R Z5293 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2167,Z6920,Z2167,Z2167⟩,⟨Z3231,(R (R Z7832 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z270,(R Z4867 u76 76),Z270,Z270⟩,⟨Z1341,(R Z5396 u90 90),Z1341,Z1341⟩,⟨(R u126 Z2390 126),(R (R Z7126 u52 52) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3572⟩,⟨⟨Z484,(R Z5011 u102 102),Z484,Z484⟩,⟨(R u30 Z1608 30),(R Z5744 u102 102),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R (R u114 Z2607 114) u116 116) u122 122),Z7283,(R (R (R u114 Z2607 114) u116 116) u122 122),(R (R (R u114 Z2607 114) u116 116) u122 122)⟩,Z3861⟩,⟨⟨(R u7 Z714 7),(R Z5191 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1923,Z6780,Z1923,Z1923⟩,⟨Z2873,Z7615,Z2873,Z2873⟩,(R Z4239 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4773 u76 76) u86 86) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5317 u90 90),Z1077,Z1077⟩,⟨Z2213,(R (R Z6969 u52 52) u116 116),Z2213,Z2213⟩,Z3337⟩,⟨⟨(R u71 Z328 71),(R Z4894 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,(R Z5432 u102 102),Z1378,Z1378⟩,⟨Z2435,Z7154,Z2435,Z2435⟩,Z3677⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5060 u84 84) u86 86),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u1 Z1675 1),(R Z5800 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2662 u116 116),(R Z7446 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z762,(R Z5212 u86 86),Z762,Z762⟩,⟨(R u7 Z1995 7),Z6811,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7713,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,(R Z4299 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4792 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R Z5349 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2257 36),(R (R Z7034 u52 52) u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3390⟩,⟨⟨(R u71 Z361 71),(R (R Z4928 u86 86) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1490 93),Z5486,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7198,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3739⟩,⟨⟨(R Z572 u28 28),(R (R Z5081 u84 84) u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨(R Z2769 u125 125),Z7497,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5245 u86 86),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z2043 36),(R Z6845 u28 28),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u121 Z2963 121),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4522 u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4836 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5378 u90 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7075,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3470⟩,⟨⟨(R u65 Z422 65),(R Z4948 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1579 u29 29),Z5633,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2505 u128 128),(R Z7250 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3823⟩,⟨⟨(R u30 Z666 30),(R (R Z5140 u84 84) u102 102),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u36 Z1827 36),Z6742,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2852,Z7561,Z2852,Z2852⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5274 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2099 57),(R (R Z6876 u52 52) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3055 121),(R (R Z7801 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4615 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4750 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z5297 u86 86),Z973,Z973⟩,⟨Z2180,Z6927,Z2180,Z2180⟩,⟨Z3256,(R (R Z7840 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4872 u76 76) u107 107),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1362 u28 28),(R Z5401 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2404,(R Z7132 u28 28),Z2404,Z2404⟩,Z3613⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5019,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5757 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R Z7290 u52 52) u116 116),(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R (R u114 Z2612 114) u116 116) u122 122)⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5197 u86 86) u90 90) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,Z6787,Z1937,Z1937⟩,⟨Z2877,(R (R Z7625 u52 52) u116 116),Z2877,Z2877⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4777 u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1099 u54 54),(R Z5322 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2245,(R Z6982 u28 28),Z2245,Z2245⟩,Z3353⟩,⟨⟨(R u71 Z332 71),(R Z4908 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1391,Z5439,Z1391,Z1391⟩,⟨(R Z2448 u107 107),Z7160,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3710⟩,⟨⟨Z550,(R (R Z5065 u84 84) u86 86),Z550,Z550⟩,⟨(R u65 Z1695 65),Z5818,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2719,(R Z7452 u28 28),Z2719,Z2719⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z774,(R Z5218 u86 86),Z774,Z774⟩,⟨(R u71 Z2012 71),Z6818,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7734 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4797 u76 76) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2261,(R Z7043 u28 28),Z2261,Z2261⟩,Z3425⟩,⟨⟨(R u71 Z365 71),(R Z4933 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5505,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2482,Z7204,Z2482,Z2482⟩,Z3759⟩,⟨⟨(R u93 Z631 93),(R (R Z5086 u84 84) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u36 Z1773 36),(R Z6721 u28 28),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u126 (R u114 Z2803 114) 126),(R (R Z7510 u52 52) u116 116),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,(R Z4046 u76 76)⟩,⟨⟨(R Z810 u76 76),(R (R Z5260 u86 86) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2064,Z6856,Z2064,Z2064⟩,⟨(R u57 Z3020 57),(R Z7759 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4534 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z4852 u76 76) u102 102),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1233 u84 84),(R (R Z5382 u90 90) u107 107),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2334,Z7082,Z2334,Z2334⟩,Z3493⟩,⟨⟨(R u65 Z430 65),Z4956,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1583 93),Z5647,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3828⟩,⟨⟨Z680,(R (R Z5146 u84 84) u102 102),Z680,Z680⟩,⟨(R u36 Z1836 36),(R (R Z6746 u52 52) u116 116),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2856,Z7581,Z2856,Z2856⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R Z887 u50 50),(R (R Z5278 u86 86) u107 107),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u121 Z2126 121),(R (R Z6883 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7810 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5307 u86 86),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2187 u122 122),Z6939,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7846 u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4876 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1366 u28 28),(R Z5410 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2411,Z7139,Z2411,Z2411⟩,Z3645⟩,⟨⟨Z499,Z5034,Z499,Z499⟩,⟨(R Z1653 u94 94),Z5763,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2634 u52 52),(R (R Z7305 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3882⟩,⟨⟨(R u71 Z740 71),(R (R Z5201 u86 86) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6794,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7639,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4271 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4782 u76 76) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),(R Z5326 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,(R Z6995 u28 28),Z2249,Z2249⟩,Z3373⟩,⟨⟨(R u7 Z337 7),(R Z4916 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5457 u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2452 u107 107),(R (R Z7165 u52 52) u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3716⟩,⟨⟨Z557,(R (R Z5071 u84 84) u86 86),Z557,Z557⟩,⟨(R u65 Z1703 65),Z5845,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7470,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4011 u76 76)⟩,⟨⟨Z782,(R (R Z5236 u86 86) u102 102),Z782,Z782⟩,⟨(R u71 Z2019 71),Z6835,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z7742 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4805 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1193,(R (R Z5369 u90 90) u102 102),Z1193,Z1193⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z7049,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3433⟩,⟨⟨(R u71 Z369 71),(R Z4937 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5605 u102 102),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2489,(R (R Z7225 u52 52) u116 116),Z2489,Z2489⟩,Z3784⟩,⟨⟨(R u93 Z644 93),(R Z5094 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6732,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2827,(R (R Z7520 u52 52) u116 116),Z2827,Z2827⟩,Z4083⟩,⟨⟨(R u65 Z840 65),(R (R Z5265 u86 86) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6861 u52 52) u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z3030 57),(R Z7765 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4858 u76 76) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5387 u90 90) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2344 u125 125),Z7091,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3510⟩,⟨⟨Z452,Z4986,Z452,Z452⟩,⟨Z1588,(R (R Z5718 u102 102) u107 107),Z1588,Z1588⟩,⟨(R u121 Z2544 121),Z7268,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3833⟩,⟨⟨(R Z699 u94 94),(R (R Z5163 u84 84) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1871,Z6753,Z1871,Z1871⟩,⟨Z2862,(R Z7592 u28 28),Z2862,Z2862⟩,(R (R Z4191 u86 86) u90 90)⟩,⟨⟨Z928,(R (R Z5283 u86 86) u107 107),Z928,Z928⟩,⟨Z2145,Z6896,Z2145,Z2145⟩,⟨Z3107,(R (R Z7821 u52 52) u116 116),Z3107,Z3107⟩,(R (R Z4734 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4741 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,(R Z5289 u86 86),Z961,Z961⟩,⟨Z2163,Z6913,Z2163,Z2163⟩,⟨(R u126 Z3207 126),Z7827,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z247,(R Z4864 u76 76),Z247,Z247⟩,⟨(R u30 Z1294 30),(R Z5393 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u126 Z2380 126),(R (R Z7105 u52 52) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3564⟩,⟨⟨Z461,(R Z5005 u102 102),Z461,Z461⟩,⟨Z1598,(R Z5733 u102 102),Z1598,Z1598⟩,⟨(R u114 Z2592 114),Z7278,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3858⟩,⟨⟨(R u7 Z707 7),(R Z5184 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1920 u102 102),Z6760,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2868,Z7608,Z2868,Z2868⟩,(R Z4227 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4766 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1060 93),(R Z5312 u86 86),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2209,Z6955,Z2209,Z2209⟩,Z3328⟩,⟨⟨(R u71 Z325 71),(R Z4886 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R Z5415 u90 90),Z1373,Z1373⟩,⟨Z2429,Z7148,Z2429,Z2429⟩,Z3672⟩,⟨⟨(R Z540 u76 76),Z5052,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1659,(R Z5794 u107 107),Z1659,Z1659⟩,⟨Z2657,Z7439,Z2657,Z2657⟩,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z5207 u86 86) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1990 7),(R (R Z6804 u52 52) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2908,(R Z7693 u28 28),Z2908,Z2908⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4789 u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R Z5345 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,(R (R Z7025 u52 52) u116 116),Z2254,Z2254⟩,Z3385⟩,⟨⟨(R u7 Z342 7),(R Z4924 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5474 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2463,(R Z7192 u28 28),Z2463,Z2463⟩,Z3735⟩,⟨⟨(R Z569 u28 28),(R (R Z5078 u84 84) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u114 Z1746 114),Z5868,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2761,(R (R Z7486 u52 52) u116 116),Z2761,Z2761⟩,(R Z4019 u76 76)⟩,⟨⟨Z799,(R Z5242 u86 86),Z799,Z799⟩,⟨(R u36 Z2036 36),(R Z6842 u28 28),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2957 121),(R Z7749 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4833 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1203,(R Z5374 u90 90),Z1203,Z1203⟩,⟨Z2310,(R (R Z7066 u52 52) u116 116),Z2310,Z2310⟩,Z3446⟩,⟨⟨(R u65 Z415 65),(R Z4944 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1571,(R Z5622 u107 107),Z1571,Z1571⟩,⟨(R Z2501 u128 128),Z7244,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3805⟩,⟨⟨Z657,(R Z5119 u84 84),Z657,Z657⟩,⟨(R u36 Z1822 36),(R Z6738 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2834,(R (R Z7550 u52 52) u116 116),Z2834,Z2834⟩,(R (R Z4121 u84 84) u86 86)⟩,⟨⟨(R u65 Z851 65),(R Z5270 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2089 57),(R (R Z6872 u52 52) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3045 121),Z7798,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4747 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z5294 u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2173,Z6924,Z2173,Z2173⟩,⟨(R (R Z3232 u61 61) u64 64),Z7833,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4868 u76 76) u107 107),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1355,(R Z5398 u90 90),Z1355,Z1355⟩,⟨(R u126 Z2393 126),(R Z7128 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3575⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5016,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1609 30),(R Z5750 u102 102),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R u114 Z2608 114) u116 116) u122 122),Z7284,(R (R (R u114 Z2608 114) u116 116) u122 122),(R (R (R u114 Z2608 114) u116 116) u122 122)⟩,Z3862⟩,⟨⟨(R u7 Z719 7),(R Z5192 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1925,(R Z6783 u28 28),Z1925,Z1925⟩,⟨Z2874,(R (R Z7616 u52 52) u116 116),Z2874,Z2874⟩,(R Z4243 u86 86)⟩⟩,⟨⟨⟨Z35,(R (R Z4774 u76 76) u86 86),Z35,Z35⟩,⟨Z1079,(R (R Z5318 u90 90) u107 107),Z1079,Z1079⟩,⟨Z2242,(R Z6972 u28 28),Z2242,Z2242⟩,Z3341⟩,⟨⟨(R u71 Z329 71),(R Z4899 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,(R Z5434 u107 107),Z1388,Z1388⟩,⟨Z2437,(R (R Z7156 u52 52) u116 116),Z2437,Z2437⟩,Z3696⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5062 u84 84) u86 86) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1689 65),(R Z5810 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2663 u116 116),(R Z7448 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z3982 u76 76) u86 86)⟩,⟨⟨Z770,(R (R Z5213 u86 86) u107 107),Z770,Z770⟩,⟨(R u7 Z1997 7),Z6813,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7716 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4794 u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R Z5350 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2258,Z7038,Z2258,Z2258⟩,Z3413⟩,⟨⟨(R u71 Z362 71),(R Z4929 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5491,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7200 u52 52) u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z599,(R (R Z5083 u84 84) u90 90),Z599,Z599⟩,⟨(R u36 Z1767 36),Z6717,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2770 u125 125),(R (R Z7499 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4038 u76 76)⟩,⟨⟨(R Z806 u76 76),(R Z5246 u86 86),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2044,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7754 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4837 u76 76),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1230 u84 84) u86 86),(R Z5379 u90 90),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7077,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R u65 Z424 65),(R Z4949 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1580 93),Z5635,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2506 u128 128),(R Z7252 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3824⟩,⟨⟨(R u30 Z669 30),(R (R Z5141 u84 84) u102 102),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u36 Z1829 36),Z6743,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2853,(R (R Z7564 u52 52) u116 116),Z2853,Z2853⟩,(R Z4130 u84 84)⟩,⟨⟨Z859,(R Z5275 u86 86),Z859,Z859⟩,⟨(R u121 Z2115 121),Z6878,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3057 121),(R (R Z7806 u52 52) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4751 u76 76) u84 84) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z5303 u86 86),Z976,Z976⟩,⟨(R Z2183 u122 122),(R (R Z6930 u52 52) u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3257,(R (R Z7842 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4873 u76 76) u107 107),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1363 u28 28),(R Z5402 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2406,(R Z7133 u28 28),Z2406,Z2406⟩,Z3618⟩,⟨⟨(R Z491 u90 90),Z5020,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1637,(R Z5758 u107 107),Z1637,Z1637⟩,⟨Z2613,Z7299,Z2613,Z2613⟩,Z3875⟩,⟨⟨(R u71 Z733 71),(R (R Z5198 u86 86) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6788,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,Z7627,Z2878,Z2878⟩,(R Z4261 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4779 u76 76) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5323 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,Z6988,Z2246,Z2246⟩,Z3355⟩,⟨⟨(R u71 Z333 71),(R (R Z4910 u84 84) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1392,Z5440,Z1392,Z1392⟩,⟨(R Z2449 u107 107),(R (R Z7161 u52 52) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3712⟩,⟨⟨Z551,(R (R Z5066 u84 84) u86 86),Z551,Z551⟩,⟨(R u65 Z1698 65),Z5830,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2731,(R (R Z7459 u52 52) u116 116),Z2731,Z2731⟩,(R Z3990 u76 76)⟩,⟨⟨Z777,(R Z5219 u86 86),Z777,Z777⟩,⟨(R u71 Z2013 71),(R Z6819 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),(R Z7736 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4798 u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5365 u90 90) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2262 36),Z7045,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3427⟩,⟨⟨(R u71 Z366 71),(R Z4934 u86 86),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5507,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2484,(R (R Z7213 u52 52) u116 116),Z2484,Z2484⟩,Z3760⟩,⟨⟨Z632,(R (R Z5087 u84 84) u90 90),Z632,Z632⟩,⟨Z1791,Z6725,Z1791,Z1791⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z7512 u28 28),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,(R Z4059 u90 90)⟩,⟨⟨Z811,(R (R Z5261 u86 86) u102 102),Z811,Z811⟩,⟨Z2076,Z6858,Z2076,Z2076⟩,⟨(R u57 Z3021 57),(R Z7760 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4542 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4854 u76 76) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z5383 u90 90) u107 107),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2336,Z7083,Z2336,Z2336⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R Z4957 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1584,(R Z5709 u102 102),Z1584,Z1584⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7256 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3829⟩,⟨⟨Z682,(R Z5149 u84 84),Z682,Z682⟩,⟨(R (R u36 Z1839 36) u52 52),Z6749,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2857,Z7584,Z2857,Z2857⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5280 u86 86) u107 107),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u121 Z2128 121),Z6893,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7812,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4758 u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5308 u86 86),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z2188 u122 122),Z6940,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7847,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4878 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,(R Z5411 u90 90),Z1368,Z1368⟩,⟨Z2413,(R (R Z7143 u52 52) u116 116),Z2413,Z2413⟩,Z3653⟩,⟨⟨Z503,Z5037,Z503,Z503⟩,⟨(R (R Z1654 u94 94) u128 128),Z5766,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),(R Z7354 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3883⟩,⟨⟨(R u71 Z742 71),(R (R Z5203 u86 86) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1977,Z6795,Z1977,Z1977⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7641 u52 52) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4783 u76 76) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R (R Z5341 u90 90) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2250 36),(R Z6996 u28 28),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3375⟩,⟨⟨(R u7 Z338 7),(R Z4917 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5461 u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2453 u107 107),(R (R Z7168 u52 52) u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3718⟩,⟨⟨Z559,(R (R Z5072 u84 84) u86 86),Z559,Z559⟩,⟨(R u65 Z1704 65),Z5846,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2745 u61 61),(R (R Z7472 u52 52) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z787,(R Z5237 u86 86),Z787,Z787⟩,⟨(R u71 Z2021 71),(R (R Z6837 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R Z7743 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4806 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1195,(R (R Z5370 u90 90) u102 102),Z1195,Z1195⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z7051 u52 52) u116 116),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3434⟩,⟨⟨(R u71 Z370 71),(R Z4939 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5608 u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2491,Z7227,Z2491,Z2491⟩,Z3786⟩,⟨⟨Z647,(R Z5095 u84 84),Z647,Z647⟩,⟨(R (R Z1816 u100 100) u107 107),Z6733,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2828,(R Z7524 u28 28),Z2828,Z2828⟩,(R Z4087 u107 107)⟩,⟨⟨(R u65 Z843 65),(R (R Z5266 u86 86) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2081 u100 100),Z6864,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3031 57),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4859 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5388 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2345 u125 125),Z7096,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3512⟩,⟨⟨Z453,Z4987,Z453,Z453⟩,⟨Z1589,(R (R Z5724 u102 102) u107 107),Z1589,Z1589⟩,⟨(R u121 Z2547 121),(R (R Z7270 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R Z701 u94 94),(R Z5167 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1879,(R Z6754 u28 28),Z1879,Z1879⟩,⟨Z2863,(R Z7593 u28 28),Z2863,Z2863⟩,(R Z4203 u86 86)⟩,⟨⟨Z930,(R (R Z5284 u86 86) u107 107),Z930,Z930⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6899 u52 52) u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7823,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,(R (R Z4735 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4742 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R Z5290 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2164,(R (R Z6915 u52 52) u116 116),Z2164,Z2164⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7828 u52 52) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z267,(R Z4865 u76 76),Z267,Z267⟩,⟨(R u30 Z1305 30),(R Z5394 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2384 126),Z7107,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3568⟩,⟨⟨Z462,(R Z5009 u102 102),Z462,Z462⟩,⟨Z1604,(R Z5736 u102 102),Z1604,Z1604⟩,⟨(R u114 Z2596 114),Z7279,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3859⟩,⟨⟨(R u7 Z710 7),(R Z5187 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1921 u102 102),(R (R Z6762 u52 52) u116 116),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2869,Z7613,Z2869,Z2869⟩,(R Z4228 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4768 u76 76) u86 86) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1067 93),(R Z5314 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2210,(R (R Z6957 u52 52) u116 116),Z2210,Z2210⟩,Z3333⟩,⟨⟨(R u71 Z326 71),(R Z4887 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1375,(R Z5416 u90 90),Z1375,Z1375⟩,⟨Z2430,(R (R Z7150 u52 52) u116 116),Z2430,Z2430⟩,Z3674⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5057 u84 84) u86 86) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1672 1),(R Z5797 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),Z7440,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5209 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1992 7),(R Z6808 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2914,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2914,Z2914⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R Z5347 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2255,Z7027,Z2255,Z2255⟩,Z3386⟩,⟨⟨(R u7 Z343 7),(R (R Z4926 u86 86) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1485 93),(R Z5479 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2472,Z7194,Z2472,Z2472⟩,Z3737⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u114 Z1758 114),Z5869,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2766 u125 125),(R Z7491 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4022 u76 76)⟩,⟨⟨Z800,(R Z5243 u86 86),Z800,Z800⟩,⟨(R u36 Z2041 36),(R Z6843 u28 28),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2961 121),(R Z7750 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4450⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4834 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1217,(R Z5375 u90 90),Z1217,Z1217⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7072 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3454⟩,⟨⟨(R u65 Z418 65),(R Z4945 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1572,Z5627,Z1572,Z1572⟩,⟨(R Z2503 u128 128),(R Z7248 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3806⟩,⟨⟨Z663,(R Z5120 u84 84),Z663,Z663⟩,⟨(R u36 Z1823 36),Z6740,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2836,Z7557,Z2836,Z2836⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5272 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2093 57),Z6874,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),Z7799,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4610 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4748 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5295 u86 86),Z969,Z969⟩,⟨Z2175,Z6925,Z2175,Z2175⟩,⟨(R (R Z3233 u61 61) u64 64),Z7834,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4869 u76 76) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1358,(R Z5399 u90 90),Z1358,Z1358⟩,⟨Z2401,(R Z7129 u28 28),Z2401,Z2401⟩,Z3610⟩,⟨⟨(R Z488 u76 76),Z5017,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1614,(R Z5753 u107 107),Z1614,Z1614⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R Z7285 u52 52) u116 116),(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩,Z3863⟩,⟨⟨(R u7 Z722 7),(R (R Z5193 u86 86) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1928,Z6785,Z1928,Z1928⟩,⟨Z2875,(R (R Z7621 u52 52) u116 116),Z2875,Z2875⟩,(R Z4247 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4775 u76 76) u86 86) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5319 u90 90),Z1082,Z1082⟩,⟨Z2243,Z6978,Z2243,Z2243⟩,Z3351⟩,⟨⟨(R u71 Z330 71),(R (R Z4904 u84 84) u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1389,Z5435,Z1389,Z1389⟩,⟨Z2441,Z7158,Z2441,Z2441⟩,Z3707⟩,⟨⟨Z547,(R (R Z5063 u84 84) u86 86),Z547,Z547⟩,⟨(R u65 Z1692 65),(R Z5814 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u116 116),(R Z7449 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z3985 u76 76) u90 90)⟩,⟨⟨Z771,(R Z5214 u86 86),Z771,Z771⟩,⟨(R u71 Z2007 71),Z6814,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2928 u128 128),(R (R Z7725 u52 52) u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4303 u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z4795 u76 76) u90 90),Z87,Z87⟩,⟨(R u71 Z1171 71),(R Z5351 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2259 36),Z7039,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3415⟩,⟨⟨(R u71 Z363 71),(R Z4930 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5492,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7202,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3757⟩,⟨⟨(R Z620 u29 29),(R (R Z5084 u84 84) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u36 Z1770 36),Z6719,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2771 u125 125),(R Z7502 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z807 u76 76),(R (R Z5258 u86 86) u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 Z2047 36),(R Z6847 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3018,(R Z7755 u28 28),Z3018,Z3018⟩,(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5380 u90 90),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2328,Z7078,Z2328,Z2328⟩,Z3472⟩,⟨⟨(R u65 Z427 65),(R Z4950 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1581 93),Z5636,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2507,(R Z7253 u28 28),Z2507,Z2507⟩,Z3826⟩,⟨⟨(R Z674 u46 46),(R (R Z5143 u84 84) u102 102),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u36 Z1831 36),Z6744,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2854,(R (R Z7566 u52 52) u116 116),Z2854,Z2854⟩,(R Z4138 u84 84)⟩,⟨⟨Z864,(R Z5276 u86 86),Z864,Z864⟩,⟨(R u121 Z2117 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z7808,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,(R Z5304 u86 86),Z982,Z982⟩,⟨(R Z2185 u122 122),Z6931,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7843,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4874 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R Z5408 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,(R Z7134 u28 28),Z2407,Z2407⟩,Z3620⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5022 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1638,(R Z5759 u107 107),Z1638,Z1638⟩,⟨Z2625,Z7300,Z2625,Z2625⟩,Z3880⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5199 u86 86) u90 90) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1946 u46 46),Z6789,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2888,(R (R Z7630 u52 52) u116 116),Z2888,Z2888⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4780 u76 76) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R Z5324 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2247 36),(R (R Z6990 u52 52) u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3357⟩,⟨⟨(R u7 Z335 7),(R Z4911 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,Z5442,Z1393,Z1393⟩,⟨(R Z2450 u107 107),Z7162,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3713⟩,⟨⟨Z553,(R (R Z5069 u84 84) u86 86),Z553,Z553⟩,⟨(R u65 Z1700 65),Z5831,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7466 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨Z779,(R Z5220 u86 86),Z779,Z779⟩,⟨(R u71 Z2016 71),(R Z6829 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R Z7737 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4317⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4802 u76 76) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1182,(R (R Z5366 u90 90) u102 102),Z1182,Z1182⟩,⟨Z2280,Z7046,Z2280,Z2280⟩,Z3428⟩,⟨⟨(R u71 Z367 71),(R Z4935 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5599 u102 102) u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2485,Z7216,Z2485,Z2485⟩,Z3762⟩,⟨⟨(R u93 Z635 93),(R (R Z5091 u84 84) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z6729 u52 52) u116 116),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2825,Z7515,Z2825,Z2825⟩,Z4063⟩,⟨⟨(R u1 Z814 1),(R (R Z5263 u86 86) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6859,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z3022 57),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4856 u76 76) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R Z5385 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2339,Z7084,Z2339,Z2339⟩,Z3505⟩,⟨⟨Z436,Z4981,Z436,Z436⟩,⟨Z1585,(R Z5716 u102 102),Z1585,Z1585⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7265,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3830⟩,⟨⟨Z683,(R (R Z5157 u84 84) u107 107),Z683,Z683⟩,⟨(R (R u36 Z1843 36) u52 52),Z6750,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2859,(R (R Z7586 u52 52) u116 116),Z2859,Z2859⟩,(R Z4170 u84 84)⟩,⟨⟨Z917,(R (R Z5281 u86 86) u107 107),Z917,Z917⟩,⟨(R Z2131 u107 107),Z6894,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7813 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5309 u86 86),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2196,Z6941,Z2196,Z2196⟩,⟨(R Z3263 u125 125),(R (R Z7848 u52 52) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4881 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R Z5412 u90 90),Z1369,Z1369⟩,⟨Z2418,Z7145,Z2418,Z2418⟩,Z3656⟩,⟨⟨Z514,Z5039,Z514,Z514⟩,⟨(R (R Z1655 u94 94) u128 128),Z5769,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2637 u52 52),(R (R Z7375 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3884⟩,⟨⟨(R u71 Z745 71),(R (R Z5204 u86 86) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1984 7),(R Z6796 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7676 u52 52) u116 116),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4784 u76 76) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R Z5342 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2251 36),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3378⟩,⟨⟨(R u7 Z339 7),(R Z4920 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5463 u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2454,(R (R Z7170 u52 52) u116 116),Z2454,Z2454⟩,Z3719⟩,⟨⟨Z561,(R (R Z5073 u84 84) u90 90),Z561,Z561⟩,⟨Z1706,Z5850,Z1706,Z1706⟩,⟨Z2748,(R (R Z7477 u52 52) u116 116),Z2748,Z2748⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨Z788,(R (R Z5238 u86 86) u107 107),Z788,Z788⟩,⟨(R u71 Z2022 71),(R Z6839 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7745 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4339⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4829 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1197,(R (R Z5371 u90 90) u102 102),Z1197,Z1197⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7060,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3437⟩,⟨⟨Z386,(R (R Z4941 u90 90) u102 102),Z386,Z386⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5609,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2493,(R Z7238 u28 28),Z2493,Z2493⟩,Z3787⟩,⟨⟨Z652,(R Z5097 u84 84),Z652,Z652⟩,⟨(R Z1817 u107 107),Z6734,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2829,(R Z7527 u28 28),Z2829,Z2829⟩,Z4091⟩,⟨⟨(R u65 Z845 65),(R (R Z5267 u86 86) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6865,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3032 57),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4583⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4860 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5389 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u125 125),Z7099,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3524⟩,⟨⟨Z456,Z4988,Z456,Z456⟩,⟨(R u93 Z1592 93),(R Z5725 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2548 121),Z7273,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨(R Z702 u94 94),(R Z5170 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1897,Z6756,Z1897,Z1897⟩,⟨Z2864,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2864,Z2864⟩,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨Z938,(R Z5285 u86 86),Z938,Z938⟩,⟨(R (R Z2159 u46 46) u58 58),Z6903,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7824,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R Z4736 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4744 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R Z5291 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2166,Z6919,Z2166,Z2166⟩,⟨Z3211,(R (R Z7830 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z268,(R Z4866 u76 76),Z268,Z268⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5395 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2386 126),Z7124,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3570⟩,⟨⟨Z473,(R Z5010 u102 102),Z473,Z473⟩,⟨Z1606,(R Z5737 u102 102),Z1606,Z1606⟩,⟨(R u114 Z2605 114),(R (R Z7281 u52 52) u116 116),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3860⟩,⟨⟨(R u7 Z713 7),(R Z5188 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1922 u102 102),(R (R Z6777 u52 52) u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2872,Z7614,Z2872,Z2872⟩,(R Z4235 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4771 u76 76) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u86 86),(R (R Z5316 u90 90) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2212,(R Z6961 u28 28),Z2212,Z2212⟩,Z3335⟩,⟨⟨(R u71 Z327 71),(R Z4888 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1376,(R Z5417 u90 90),Z1376,Z1376⟩,⟨Z2431,Z7153,Z2431,Z2431⟩,Z3675⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5058 u84 84) u86 86),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1674 1),(R Z5799 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2661 u116 116),(R Z7444 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3975 u76 76)⟩,⟨⟨Z758,(R (R Z5211 u86 86) u102 102),Z758,Z758⟩,⟨(R u7 Z1993 7),Z6810,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2920,(R (R Z7710 u52 52) u116 116),Z2920,Z2920⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4791 u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R Z5348 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2256 36),(R (R Z7029 u52 52) u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3388⟩,⟨⟨(R u7 Z344 7),(R Z4927 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1487 93),Z5483,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7197,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3738⟩,⟨⟨(R Z571 u28 28),(R (R Z5080 u84 84) u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5871,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2767 u125 125),Z7494,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4023 u76 76)⟩,⟨⟨Z804,(R Z5244 u86 86),Z804,Z804⟩,⟨(R u36 Z2042 36),(R Z6844 u28 28),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2962 121),(R Z7751 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4518 u102 102) u107 107)⟩⟩,⟨⟨⟨Z162,(R Z4835 u76 76),Z162,Z162⟩,⟨Z1228,(R Z5377 u90 90),Z1228,Z1228⟩,⟨(R (R Z2318 u46 46) u61 61),Z7074,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3469⟩,⟨⟨(R u65 Z421 65),(R Z4947 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1574 u29 29),Z5629,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2504 u128 128),(R Z7249 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3808⟩,⟨⟨(R u30 Z664 30),(R (R Z5138 u84 84) u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1825 36),Z6741,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2850,(R (R Z7559 u52 52) u116 116),Z2850,Z2850⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5273 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),Z6875,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z7800,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4749 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5296 u86 86),Z971,Z971⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7835 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4871 u76 76) u107 107),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1361,(R Z5400 u90 90),Z1361,Z1361⟩,⟨Z2402,(R Z7130 u28 28),Z2402,Z2402⟩,Z3612⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5018,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 Z1620 30),(R Z5754 u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z7288 u52 52) u116 116),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3866⟩,⟨⟨(R u7 Z723 7),(R (R Z5195 u86 86) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,Z6786,Z1931,Z1931⟩,⟨Z2876,Z7623,Z2876,Z2876⟩,(R Z4251 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4776 u76 76) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5320 u90 90),Z1088,Z1088⟩,⟨(R u36 Z2244 36),(R (R Z6980 u52 52) u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3352⟩,⟨⟨(R u71 Z331 71),(R (R Z4905 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,Z5436,Z1390,Z1390⟩,⟨Z2443,Z7159,Z2443,Z2443⟩,Z3708⟩,⟨⟨Z548,(R (R (R Z5064 u84 84) u86 86) u107 107),Z548,Z548⟩,⟨(R u65 Z1694 65),(R Z5815 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z7450 u28 28),Z2665,Z2665⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z773,(R Z5215 u86 86),Z773,Z773⟩,⟨(R u71 Z2010 71),(R (R Z6816 u52 52) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7733 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z4304 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4796 u76 76) u90 90),Z88,Z88⟩,⟨(R u71 Z1172 71),(R (R Z5363 u90 90) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2260 36),Z7040,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3422⟩,⟨⟨(R u71 Z364 71),(R Z4932 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5502,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2481,Z7203,Z2481,Z2481⟩,Z3758⟩,⟨⟨(R u93 Z628 93),(R (R Z5085 u84 84) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u36 Z1771 36),Z6720,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u126 Z2800 126),Z7508,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5259 u86 86) u102 102) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2054,(R (R Z6854 u52 52) u116 116),Z2054,Z2054⟩,⟨(R u57 Z3019 57),(R Z7756 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4526 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4851 u76 76) u102 102),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1232 u86 86),(R Z5381 u90 90),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2330,(R (R Z7080 u52 52) u116 116),Z2330,Z2330⟩,Z3491⟩,⟨⟨(R u65 Z428 65),(R Z4951 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1582 93),Z5637,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2518 57),(R Z7254 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3827⟩,⟨⟨Z679,(R (R Z5145 u84 84) u102 102),Z679,Z679⟩,⟨(R u36 Z1833 36),Z6745,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2855,(R Z7578 u28 28),Z2855,Z2855⟩,(R (R Z4145 u84 84) u102 102)⟩,⟨⟨Z875,(R (R Z5277 u86 86) u107 107),Z875,Z875⟩,⟨(R u121 Z2119 121),(R (R Z6881 u52 52) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7809,Z3071,Z3071⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4753 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5305 u86 86),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2186 u122 122),Z6938,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7844 u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4875 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R Z5409 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2409,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2409,Z2409⟩,Z3644⟩,⟨⟨Z493,(R Z5024 u107 107),Z493,Z493⟩,⟨Z1649,(R Z5760 u107 107),Z1649,Z1649⟩,⟨Z2632,Z7302,Z2632,Z2632⟩,Z3881⟩,⟨⟨(R u71 Z739 71),(R (R Z5200 u86 86) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6791 u52 52) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7633 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4781 u76 76) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R Z5325 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,(R Z6993 u28 28),Z2248,Z2248⟩,Z3372⟩,⟨⟨(R u7 Z336 7),(R Z4914 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1427,(R Z5456 u102 102),Z1427,Z1427⟩,⟨Z2451,Z7163,Z2451,Z2451⟩,Z3715⟩,⟨⟨Z555,(R (R Z5070 u84 84) u86 86),Z555,Z555⟩,⟨(R u65 Z1701 65),Z5844,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7469,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4007 u76 76) u102 102)⟩,⟨⟨Z780,(R Z5221 u86 86),Z780,Z780⟩,⟨(R u71 Z2018 71),Z6832,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),(R Z7741 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4318⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4803 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1189,(R (R Z5368 u90 90) u102 102),Z1189,Z1189⟩,⟨(R (R Z2289 u100 100) u107 107),Z7048,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3430⟩,⟨⟨(R u71 Z368 71),(R Z4936 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5601 u102 102),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2487,Z7220,Z2487,Z2487⟩,Z3763⟩,⟨⟨(R u93 Z641 93),(R (R Z5093 u84 84) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1814 u100 100),Z6731,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2826,Z7518,Z2826,Z2826⟩,(R Z4079 u102 102)⟩,⟨⟨(R u1 Z821 1),(R (R Z5264 u86 86) u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6860,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3029 57),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4857 u76 76) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5386 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2342 u125 125),Z7088,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3508⟩,⟨⟨Z440,(R Z4982 u107 107),Z440,Z440⟩,⟨Z1586,(R (R Z5717 u102 102) u107 107),Z1586,Z1586⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7267,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3831⟩,⟨⟨Z691,(R (R Z5162 u84 84) u107 107),Z691,Z691⟩,⟨(R (R u36 Z1844 36) u52 52),Z6751,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2860,(R Z7590 u28 28),Z2860,Z2860⟩,(R (R Z4189 u86 86) u90 90)⟩,⟨⟨Z926,(R (R Z5282 u86 86) u107 107),Z926,Z926⟩,⟨Z2136,Z6895,Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7815 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4760 u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5310 u86 86),Z1023,Z1023⟩,⟨Z2198,(R (R Z6944 u52 52) u116 116),Z2198,Z2198⟩,⟨Z3319,(R (R Z7849 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),(R Z4882 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R Z5413 u90 90),Z1370,Z1370⟩,⟨Z2425,Z7146,Z2425,Z2425⟩,Z3658⟩,⟨⟨Z515,Z5040,Z515,Z515⟩,⟨(R (R Z1656 u94 94) u128 128),Z5772,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2652,(R (R Z7390 u52 52) u116 116),Z2652,Z2652⟩,Z3885⟩,⟨⟨(R u71 Z746 71),(R (R Z5205 u86 86) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1986 7),Z6799,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7689 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4786 u76 76) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2252,(R (R Z7014 u52 52) u116 116),Z2252,Z2252⟩,Z3382⟩,⟨⟨(R u7 Z340 7),(R (R Z4921 u86 86) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5465,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2459,(R (R Z7172 u52 52) u116 116),Z2459,Z2459⟩,Z3722⟩,⟨⟨Z564,(R (R Z5075 u84 84) u90 90),Z564,Z564⟩,⟨Z1712,Z5864,Z1712,Z1712⟩,⟨Z2757,(R (R Z7481 u52 52) u116 116),Z2757,Z2757⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z794,(R Z5239 u86 86),Z794,Z794⟩,⟨(R u71 Z2023 71),(R Z6840 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4830 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1200,(R (R Z5372 u90 90) u102 102),Z1200,Z1200⟩,⟨(R (R Z2294 u76 76) u100 100),Z7061,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3439⟩,⟨⟨(R u1 Z389 1),(R Z4942 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,(R Z5617 u107 107),Z1553,Z1553⟩,⟨Z2495,Z7240,Z2495,Z2495⟩,Z3789⟩,⟨⟨Z653,(R Z5098 u84 84),Z653,Z653⟩,⟨(R u36 Z1819 36),Z6735,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2830,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2830,Z2830⟩,Z4095⟩,⟨⟨(R u65 Z847 65),(R (R Z5268 u86 86) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2083,Z6866,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R (R Z7780 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4861 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5390 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2347 u125 125),Z7102,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3528⟩,⟨⟨Z459,Z4989,Z459,Z459⟩,⟨(R u93 Z1594 93),(R Z5729 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2550 121),Z7274,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3840⟩,⟨⟨(R Z703 u94 94),(R Z5175 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1914,Z6757,Z1914,Z1914⟩,⟨Z2865,Z7605,Z2865,Z2865⟩,(R Z4215 u86 86)⟩,⟨⟨Z940,(R Z5287 u86 86),Z940,Z940⟩,⟨(R (R Z2161 u46 46) u58 58),Z6905,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7825 u52 52) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4738 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25266 ok25266)
