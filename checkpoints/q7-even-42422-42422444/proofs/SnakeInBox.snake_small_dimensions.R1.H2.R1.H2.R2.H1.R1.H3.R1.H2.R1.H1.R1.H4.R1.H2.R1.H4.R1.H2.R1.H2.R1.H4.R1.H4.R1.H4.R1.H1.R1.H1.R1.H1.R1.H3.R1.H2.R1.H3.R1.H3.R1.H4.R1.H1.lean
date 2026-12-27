import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s34532 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483526795) (lf 999900283486847014) (lf 90117)) (node (lf 6778331173) (lf 1080980469271363668) (lf 6778331173) (lf 6778331173)) (node (lf 62128917192783) (lf 123158188736608) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662138960) (lf 6051252706886319079432) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1155211) (lf 12483354678) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 139650460008488) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 1035947773948379226) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640414) (lf 7453160222693544607756) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403111059) (lf 116557561380948) (lf 10403111059) (lf 10403111059)) (node (lf 12953575585) (lf 12886425772) (lf 12953575585) (lf 12953575585)) (node (lf 140202699612319) (lf 9372026969911710318676) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408169) (lf 1071957876316946452) (lf 3408169) (lf 3408169))) (node (node (lf 88521223348365) (lf 119857237147688) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476048404616) (lf 123157785346102) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870067985174806694) (lf 134702523580428) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473761) (lf 8560289131788860375062) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335431) (lf 136349911965816) (lf 1044936280029069354) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 123155772112992) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027432081) (lf 1035944475010842708) (lf 14027432081) (lf 14027432081)) (node (lf 1666396739890462770) (lf 7674593206973476683784) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6346382602072256233604) (lf 131950455947318) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131954281644176) (lf 1144026463994478632) (lf 131954281644176) (lf 131954281644176)) (node (lf 1794139) (lf 8265096220299510841420) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 909828289194442764) (lf 3260675) (lf 3260675))) (node (node (lf 954848892909928580) (lf 123151745466379) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 131954281644144) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212113) (lf 139646433263702) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506487) (lf 6051252714582900473878) (lf 3506487) (lf 3506487))) (node (node (lf 6375596059) (lf 126455381196902) (lf 6375596059) (lf 6375596059)) (node (lf 14698537163) (lf 954875276826345526) (lf 14698537163) (lf 14698537163)) (node (lf 16712016103) (lf 134702523777060) (lf 16712016103) (lf 16712016103)) (node (lf 3211631) (lf 855785095008075808) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2483200005) (lf 123154362794024) (lf 936859785516154954) (lf 2483200005)) (node (lf 1342097980609806346) (lf 12886310952) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6107586579) (lf 1080987068354396256) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 7305793433487435923464) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 136351925231736) (lf 1302663) (lf 1302663)) (node (lf 2031801) (lf 1008926169741606952) (lf 2031801) (lf 2031801)) (node (lf 999920078253801626) (lf 9150593979034708475980) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 6051225691885624573972) (lf 3195149) (lf 3195149))) (node (node (lf 1543675913) (lf 1117012563684425818) (lf 1543675913) (lf 1543675913)) (node (lf 954875284410613892) (lf 1080980470345105492) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778806307) (lf 9371981937213971415130) (lf 6778806307) (lf 6778806307)) (node (lf 3195211) (lf 828753600967917590) (lf 3195211) (lf 3195211))) (node (node (lf 6509830161) (lf 112162669559884) (lf 6509830161) (lf 6509830161)) (node (lf 130306155323533) (lf 1144030862041055286) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974509) (lf 134705745166440) (lf 1974509) (lf 1974509)) (node (lf 3375481) (lf 7674593222366639472676) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 12483657867) (lf 8781560015069509140550) (lf 319495)) (node (lf 15906218149) (lf 123151745204264) (lf 15906218149) (lf 15906218149)) (node (lf 119311307415701) (lf 981901279884951636) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716307161176) (lf 6272559594774731063308) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187981) (lf 126456723202150) (lf 1187981) (lf 1187981)) (node (lf 11732696719070564040734) (lf 1117019159478976552) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 8486484175180238897236) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490073) (lf 8560027921910960783380) (lf 3490073) (lf 3490073))) (node (node (lf 102814874558611) (lf 139646433263627) (lf 102814874558611) (lf 102814874558611)) (node (lf 14027382921) (lf 123156845854816) (lf 14027382921) (lf 14027382921)) (node (lf 57731273252903) (lf 1144040757645852772) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359063) (lf 1071957876451164182) (lf 3359063) (lf 3359063))) (node (node (lf 2617548835) (lf 126456723374182) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 1117015860944044086) (lf 6375989319) (lf 6375989319)) (node (lf 16175194319) (lf 7010429355525432049672) (lf 16175194319) (lf 16175194319)) (node (lf 9060024331) (lf 8191246171619522560036) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 286731) (lf 112160656121932) (lf 7305793449980110340134) (lf 286731)) (node (lf 11544076450) (lf 123155772080214) (lf 11544076450) (lf 11544076450)) (node (lf 12396716473473078771788) (lf 139650863153278) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16175194345) (lf 7969714090555602108424) (lf 16175194345) (lf 16175194345))) (node (node (lf 1206973497100812292) (lf 116557292929078) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040583343) (lf 119859653066792) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 123158188032096) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310388927) (lf 6272586616372495335436) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161240211) (lf 1008922874092453972) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 119859251085402) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161129118) (lf 1035947767908483158) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244331) (lf 7969876226739257507860) (lf 3244331) (lf 3244331))) (node (node (lf 720662262378037388) (lf 131951865233448) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 136351925076022) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 134702523645972) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391845) (lf 828753601236353050) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 9060139048) (lf 999903583229689918) (lf 1597579)) (node (lf 126455045701766) (lf 1144037461124431968) (lf 126455045701766) (lf 126455045701766)) (node (lf 16175079633) (lf 123157785346134) (lf 16175079633) (lf 16175079633)) (node (lf 2007219) (lf 8781397851398063046664) (lf 2007219) (lf 2007219))) (node (node (lf 253969) (lf 12886425611) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 116554944118824) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 1044936278015803404) (lf 3350935) (lf 3350935))) (node (node (lf 116558702747780) (lf 126452897726550) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042086981) (lf 981896880496263244) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 1144050653250650198) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 7305631311597431685142) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 12483526710) (lf 10805829787) (lf 10805829787)) (node (lf 44535388921925) (lf 112156897542198) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960203) (lf 1103500666968145956) (lf 16040960203) (lf 16040960203)) (node (lf 3342703) (lf 972878685319921696) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 126452897726504) (lf 1044949475108126800) (lf 10000343173)) (node (lf 102815948431523) (lf 119858310889512) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 131953878499428) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 8560226073697495678984) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 116561118134283) (lf 1695903) (lf 1695903)) (node (lf 105015911276699) (lf 1117012562409111592) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 9371981929517390020684) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 7969714097152671875092) (lf 3326221) (lf 3326221))) (node (node (lf 5972877321) (lf 1035951066443415563) (lf 5972877321) (lf 5972877321)) (node (lf 12027736546106338197510) (lf 123156845822038) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859747) (lf 1035951066443448416) (lf 1859747) (lf 1859747)) (node (lf 3440973) (lf 7969741119849947774998) (lf 3440973) (lf 3440973))) (node (node (lf 123708011454623) (lf 123157785837664) (lf 123708011454623) (lf 123708011454623)) (node (lf 8707800064226900869260) (lf 126450683002934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 5460866824533992112136) (lf 16175177901) (lf 16175177901)) (node (lf 3473785) (lf 8781397866791225835556) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 116559775956999) (lf 8781650087062056714310) (lf 1368199)) (node (lf 1433647) (lf 136347495350312) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 1080980471687282772) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 7305577262904345001996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14026940553) (lf 131954281373808) (lf 14026940553) (lf 14026940553)) (node (lf 140200686117051) (lf 12483657782) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701855) (lf 1008922871475208276) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 7305658332095684329492) (lf 3277083) (lf 3277083))) (node (node (lf 120407194820755) (lf 1117019160754192486) (lf 120407194820755) (lf 120407194820755)) (node (lf 14564335813) (lf 126455380754532) (lf 14564335813) (lf 14564335813)) (node (lf 108203214782563847118798886) (lf 9150666050922397696102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539287) (lf 7674728322658879438870) (lf 3539287) (lf 3539287))) (node (node (lf 11208532131) (lf 954875281658249292) (lf 11208532131) (lf 11208532131)) (node (lf 14027448519) (lf 136347495727158) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 8559955857719852957704) (lf 140203907735727) (lf 140203907735727)) (node (lf 119855827861515) (lf 8560226089090658467876) (lf 119855827861515) (lf 119855827861515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469687307) (lf 8191291208715307974694) (lf 77978150488493595035746308)) (node (lf 56627600613411) (lf 136349911810134) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027448525) (lf 1035940076964331596) (lf 14027448525) (lf 14027448525)) (node (lf 16175145169) (lf 828752500516749320) (lf 16175145169) (lf 16175145169))) (node (node (lf 112709673787525) (lf 5771804683) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953428113) (lf 136352327729192) (lf 12953428113) (lf 12953428113)) (node (lf 6510288981) (lf 131954281152612) (lf 6510288981) (lf 6510288981)) (node (lf 140204243271870) (lf 828752500785184780) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5704425491) (lf 1080980466318344199) (lf 5704425491) (lf 5704425491)) (node (lf 13356277955) (lf 139650460385406) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 123152013983830) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 7674755343157132083220) (lf 3375413) (lf 3375413))) (node (node (lf 990879889489035404) (lf 12483657884) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12175256455500821782538) (lf 12885606454) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 66528037642341) (lf 1103509462121775126) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539301) (lf 6125057710773940551712) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 12886040616) (lf 999906881764573252) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 139648446742628) (lf 57727112241189) (lf 57727112241189)) (node (lf 8855446076609906966672) (lf 136351925076054) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859795) (lf 891813890416492552) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 12483354710) (lf 1187979) (lf 1187979)) (node (lf 169328146415636) (lf 1144030862041055272) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610379350219) (lf 112156897624140) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 5903633724897170210836) (lf 3547567) (lf 3547567))) (node (node (lf 5838725143) (lf 139647037456470) (lf 5838725143) (lf 5838725143)) (node (lf 11953940561512599404548) (lf 1080976072298594380) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1013431976714764496) (lf 9150593986731289870426) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227973) (lf 8781370837496880168982) (lf 3227973) (lf 3227973))) (node (node (lf 10671579287) (lf 119857237147702) (lf 10671579287) (lf 10671579287)) (node (lf 1495239061920104516) (lf 1144026463994478646) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040878251) (lf 134702523826218) (lf 16040878251) (lf 16040878251)) (node (lf 3457393) (lf 7969903254934091546656) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074117765) (lf 131950724382760) (lf 1071975470918910040) (lf 11074117765)) (node (lf 12550791339) (lf 131952938975272) (lf 12550791339) (lf 12550791339)) (node (lf 48933972254741) (lf 1117024661466447984) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 8560289124092278980616) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 12886040662) (lf 1140957193) (lf 1140957193)) (node (lf 104466155389082) (lf 1080987063388209192) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305037) (lf 1008922871206690900) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 828752501322055700) (lf 3260687) (lf 3260687))) (node (node (lf 5972959241) (lf 1144037459715145824) (lf 5972959241) (lf 5972959241)) (node (lf 15503843527) (lf 136350985551958) (lf 15503843527) (lf 15503843527)) (node (lf 57731139018789) (lf 8855473106447699329120) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 7969759134248457289750) (lf 3244369) (lf 3244369))) (node (node (lf 123708011454609) (lf 136351925371000) (lf 123708011454609) (lf 123708011454609)) (node (lf 1695823) (lf 1008926169741606966) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 828739306377019400) (lf 62129856897071) (lf 62129856897071)) (node (lf 3219847) (lf 936849888569327652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751537157) (lf 123156845821963) (lf 8781695132953935151192) (lf 2751537157)) (node (lf 4228243495) (lf 116560715481128) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 123158187999318) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521802424) (lf 8191020978444014092300) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 139650862661643) (lf 1204243) (lf 1204243)) (node (lf 140200551866527) (lf 11543429174) (lf 140200551866527) (lf 140200551866527)) (node (lf 105784551419033653416149022) (lf 9371954912317672259668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326241) (lf 8560036929110215540756) (lf 3326241) (lf 3326241))) (node (node (lf 8043492070650799079562) (lf 1144050653854679160) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14564237449) (lf 1080990365949755494) (lf 14564237449) (lf 14564237449)) (node (lf 131407277777063) (lf 1103463281693196296) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 7674737329858134196246) (lf 3473755) (lf 3473755))) (node (node (lf 11476983971) (lf 1080976071224852556) (lf 11476983971) (lf 11476983971)) (node (lf 14966972619) (lf 1144040757645852726) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 828744803935240200) (lf 17114718415) (lf 17114718415)) (node (lf 10469310475) (lf 8781695104366632828964) (lf 10469310475) (lf 10469310475))))) (node (node (node (node (lf 1335429) (lf 10470121572) (lf 8560289140584953397286) (lf 1335429)) (node (lf 56628540137507) (lf 1035947771532460122) (lf 56628540137507) (lf 56628540137507)) (node (lf 16174948559) (lf 116560715497556) (lf 16174948559) (lf 16174948559)) (node (lf 974899) (lf 8191093033839028895752) (lf 974899) (lf 974899))) (node (node (lf 95118293049477) (lf 123151745204235) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564794618000) (lf 1008918473160097832) (lf 105564794618000) (lf 105564794618000)) (node (lf 136904298930389) (lf 1117024661869101168) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 8560036924712169029644) (lf 3187075) (lf 3187075))) (node (node (lf 5704425477) (lf 1144030862645379156) (lf 5704425477) (lf 5704425477)) (node (lf 13624729795) (lf 119859653738586) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457315920) (lf 1144037459110920278) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522869) (lf 8191327227616722354196) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 11544002646) (lf 4228128799) (lf 4228128799)) (node (lf 120410282221763) (lf 126456722931766) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282196226605860044900) (lf 1103492969715548186) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457383) (lf 828753601639006240) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 116557292929064) (lf 972886383511928902) (lf 4630585349)) (node (lf 10920940888539839889416) (lf 1144046257217454192) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5704933443) (lf 1080983769819512922) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 999900281473581064) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 126456320278539) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 126450683002920) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 8265123241897275113548) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 7305586274501646270484) (lf 3227913) (lf 3227913))) (node (node (lf 86871553228934) (lf 1035947770123173978) (lf 86871553228934) (lf 86871553228934)) (node (lf 14295802051) (lf 981901278542774356) (lf 14295802051) (lf 14295802051)) (node (lf 1013430876934635680) (lf 1117012562409193562) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227975) (lf 7674584207470803320854) (lf 3227975) (lf 3227975))) (node (node (lf 14966579351) (lf 131951865233462) (lf 14966579351) (lf 14966579351)) (node (lf 130306155323595) (lf 116554944118838) (lf 130306155323595) (lf 130306155323595)) (node (lf 130857723248810) (lf 134703463465030) (lf 130857723248810) (lf 130857723248810)) (node (lf 3391859) (lf 8560262115688654241824) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 11543830582) (lf 8560262132181328658494) (lf 13221798021)) (node (lf 11611234445) (lf 112155286749224) (lf 11611234445) (lf 11611234445)) (node (lf 1531270608053633044) (lf 981896881838440524) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 139654621749478) (lf 5682263784414951669772) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5435957257) (lf 123158187999243) (lf 5435957257) (lf 5435957257)) (node (lf 69823216672815) (lf 131948912345128) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832738461) (lf 1117009263874195540) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 7453223277486374420500) (lf 3277079) (lf 3277079))) (node (node (lf 1270031589404983306) (lf 131948912345099) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15637995717) (lf 1035947772606201946) (lf 15637995717) (lf 15637995717)) (node (lf 1603338648727093284) (lf 9372026976508780085344) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424597) (lf 936849887629803542) (lf 3424597) (lf 3424597))) (node (node (lf 8265006124671624773776) (lf 12886179926) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449747535) (lf 1144034160575987766) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 5903624711100845686792) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3408255) (lf 1071957877390688292) (lf 3408255) (lf 3408255)))) (node (node (node (lf 106507) (lf 131952938975243) (lf 106507) (lf 106507)) (node (lf 1433767) (lf 12483067944) (lf 1433767) (lf 1433767)) (node (lf 52232641372183) (lf 136352327729238) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 6124994649384040972300) (lf 1941725) (lf 1941725))) (node (node (lf 10134659219) (lf 1035940071326973963) (lf 10134659219) (lf 10134659219)) (node (lf 1144019871287591070) (lf 126455380754486) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123710025195679) (lf 8855473099850629562452) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 936849887495585812) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397517) (lf 12886179880) (lf 88521223397517) (lf 88521223397517)) (node (lf 15638077577) (lf 1144046258291196016) (lf 15638077577) (lf 15638077577)) (node (lf 9076870068535266394278) (lf 1103509461182251016) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 8560226081394077073430) (lf 3318163) (lf 3318163))) (node (node (lf 15235113123) (lf 981901277469032532) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 112163072458828) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 7969669054559328321544) (lf 1974385) (lf 1974385)) (node (lf 10470088758) (lf 891813892429758502) (lf 10470088758) (lf 10470088758)))))) (node (node (node (node (node (lf 286725) (lf 12886179975) (lf 1044936279760633894) (lf 286725)) (node (lf 6778298373) (lf 1117009266290393172) (lf 6778298373) (lf 6778298373)) (node (lf 62128917192781) (lf 12886425700) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723664464) (lf 6125039683181291503624) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 1269899) (lf 12886007862) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 112163071557672) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 1080983770222166106) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563640382) (lf 7674521151578461880332) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013723795) (lf 981901276059746388) (lf 12013723795) (lf 12013723795)) (node (lf 12953526433) (lf 112162669690956) (lf 12953526433) (lf 12953526433)) (node (lf 1144037465621479630) (lf 9372062998708729348180) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3457321) (lf 7969849205141493235732) (lf 3457321) (lf 3457321))) (node (node (lf 121506840682645) (lf 123155772080168) (lf 121506840682645) (lf 121506840682645)) (node (lf 1044953874094915720) (lf 12483067958) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908841) (lf 1103464382010146836) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 8781695096670051434518) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 139648446816382) (lf 882809992917844030) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1035951070067343456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353741) (lf 1080980471284629588) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 7969741112153366380552) (lf 2023669) (lf 2023669))) (node (node (lf 7526974222789667537028) (lf 136348502523958) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 116554004594728) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 954875277900152908) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 936849886958714892) (lf 3293443) (lf 3293443))) (node (node (lf 116558702747794) (lf 9060515926) (lf 116558702747794) (lf 116558702747794)) (node (lf 1613893) (lf 136352328155256) (lf 1613893) (lf 1613893)) (node (lf 123710025212065) (lf 1080990361923141718) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522871) (lf 6125039690877872898070) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 131952939335792) (lf 4228112407) (lf 4228112407)) (node (lf 14698504387) (lf 112155958018102) (lf 14698504387) (lf 14698504387)) (node (lf 16712081641) (lf 1103489671851704356) (lf 16712081641) (lf 16712081641)) (node (lf 3244399) (lf 882806692772347936) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630683653) (lf 6711214087) (lf 1044946176573243466) (lf 4630683653)) (node (lf 163830319898634) (lf 112161729380392) (lf 163830319898634) (lf 163830319898634)) (node (lf 14698586323) (lf 1117015865373425760) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 7969885227341442498568) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 139650460082302) (lf 1433735) (lf 1433735)) (node (lf 16644571321) (lf 119853479051304) (lf 16644571321) (lf 16644571321)) (node (lf 990912328639266970) (lf 1117004865827799116) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 6051252713483388846100) (lf 3244301) (lf 3244301))) (node (node (lf 5972877333) (lf 1144034161180262490) (lf 5972877333) (lf 5972877333)) (node (lf 1630279) (lf 1117009267364134996) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 9150666044325327929434) (lf 1892579) (lf 1892579)) (node (lf 3342667) (lf 7231871356900223533078) (lf 3342667) (lf 3342667))) (node (node (lf 1297089471455674384) (lf 116560716070996) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 130305886822541) (lf 119852807929910) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941709) (lf 134706147819630) (lf 1941709) (lf 1941709)) (node (lf 3408249) (lf 7969741127546529169444) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 12886310923) (lf 8191291226307494019142) (lf 581639)) (node (lf 15906218125) (lf 6711328808) (lf 15906218125) (lf 15906218125)) (node (lf 121510330671253) (lf 1008922877649223764) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307046488) (lf 828743704692031500) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14026940557) (lf 126456722931723) (lf 14026940557) (lf 14026940557)) (node (lf 11732696719070564040734) (lf 1144040757645852712) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690001999) (lf 8855419056655101018196) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522841) (lf 828753600833699860) (lf 3522841) (lf 3522841))) (node (node (lf 120407060603027) (lf 1080990363466727526) (lf 120407060603027) (lf 120407060603027)) (node (lf 15638143175) (lf 1035951071141085280) (lf 15638143175) (lf 15638143175)) (node (lf 56631493189671) (lf 1117024657037197412) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408215) (lf 7305766419586253045782) (lf 3408215) (lf 3408215))) (node (node (lf 2885984291) (lf 131954281513072) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 1144037459110920246) (lf 7449731143) (lf 7449731143)) (node (lf 16175194287) (lf 7674512142180183867400) (lf 16175194287) (lf 16175194287)) (node (lf 9060139019) (lf 8560181053094384680996) (lf 9060139019) (lf 9060139019))))) (node (node (node (node (lf 548875) (lf 116558702633044) (lf 7969885243834116915238) (lf 548875)) (node (lf 94569074278532) (lf 10469802070) (lf 94569074278532) (lf 94569074278532)) (node (lf 12396644407632502292496) (lf 954875283671515212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175194321) (lf 8191075019440519381000) (lf 16175194321) (lf 16175194321))) (node (node (lf 9887797105876965343236) (lf 116553870131211) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953444525) (lf 123158187999272) (lf 12953444525) (lf 12953444525)) (node (lf 6510288983) (lf 1035951072483262560) (lf 6510288983) (lf 6510288983)) (node (lf 140204310257855) (lf 7453178237092054122508) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7748434236364146507923) (lf 116554944118795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033746499) (lf 123157785968736) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621381278) (lf 1080983764853276758) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260715) (lf 7969885233938512265236) (lf 3260715) (lf 3260715))) (node (node (lf 990879889489084564) (lf 136349911810088) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 50032947060803) (lf 139650460008502) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642343) (lf 1103509461987557396) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424613) (lf 7674611231267590848538) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 9328574504) (lf 1044939579503476798) (lf 1335443)) (node (lf 126455515504774) (lf 126454307012708) (lf 126455515504774) (lf 126455515504774)) (node (lf 15101206673) (lf 12483067990) (lf 15101206673) (lf 15101206673)) (node (lf 2023651) (lf 8781415865796572561416) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 112162669387852) (lf 647199) (lf 647199)) (node (lf 102266595197074) (lf 1035944469373550632) (lf 102266595197074) (lf 102266595197074)) (node (lf 1558297154224209946) (lf 9371900864724097204300) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3449251) (lf 1071957875780075532) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 126450683002891) (lf 1237015) (lf 1237015)) (node (lf 55530505150469) (lf 1008918478260535372) (lf 55530505150469) (lf 55530505150469)) (node (lf 123709890961569) (lf 1008926170010091610) (lf 123709890961569) (lf 123709890961569)) (node (lf 3547567) (lf 7969714098252183502870) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 12886179894) (lf 10805829783) (lf 10805829783)) (node (lf 44535388921869) (lf 1035940071326974006) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960171) (lf 1103509463061299236) (lf 16040960171) (lf 16040960171)) (node (lf 3375473) (lf 999900283084193824) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074084997) (lf 126450682626059) (lf 1071971072872398928) (lf 11074084997)) (node (lf 11611234467) (lf 123156845821992) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 136351925076068) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 8191327221019652587528) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 12885606407) (lf 1695919) (lf 1695919)) (node (lf 105015911211163) (lf 1144034160575987752) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 9150666036628746534988) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 8191075026037589147668) (lf 3162383) (lf 3162383))) (node (node (lf 2214764553) (lf 1080987064931844192) (lf 2214764553) (lf 2214764553)) (node (lf 12027736550504384708614) (lf 11543543894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731139264581) (lf 1080987063388242016) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457357) (lf 8191102048734865047574) (lf 3457357) (lf 3457357))) (node (node (lf 106113677893777) (lf 12483526756) (lf 106113677893777) (lf 106113677893777)) (node (lf 8707854109071898132620) (lf 131948912230454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 5534653800828964536328) (lf 15906480301) (lf 15906480301)) (node (lf 3506553) (lf 855785095276511268) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1630343) (lf 116559775957003) (lf 8560262142076933308496) (lf 1630343)) (node (lf 3154468903) (lf 139646432886824) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 1117009268706312276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136904835801273) (lf 7453151215494289850380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319057) (lf 136352327852152) (lf 1319057) (lf 1319057)) (node (lf 140200686117039) (lf 12886310966) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364451415) (lf 8486511196778003169364) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293467) (lf 7674593213570546450452) (lf 3293467) (lf 3293467))) (node (node (lf 120409073901723) (lf 1144040758250029158) (lf 120409073901723) (lf 120409073901723)) (node (lf 15638077637) (lf 131952938975332) (lf 15638077637) (lf 15638077637)) (node (lf 128108608643271) (lf 9372026979807314968678) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 7969876227838769135638) (lf 3359067) (lf 3359067))) (node (node (lf 11476967587) (lf 1008918477186793548) (lf 11476967587) (lf 11476967587)) (node (lf 14966989007) (lf 139646433263670) (lf 14966989007) (lf 14966989007)) (node (lf 17114718439) (lf 5903633718300100444168) (lf 17114718439) (lf 17114718439)) (node (lf 126452897726475) (lf 8191327236412815376420) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 1106053) (lf 119857237147659) (lf 8560226090190170095654) (lf 1106053)) (node (lf 30239724216359) (lf 139648446742614) (lf 30239724216359) (lf 30239724216359)) (node (lf 123709085573325) (lf 1080976073238118476) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367919587536) (lf 7231862342004387381256) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 95118293082253) (lf 119855827861558) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174817453) (lf 139650862661672) (lf 16174817453) (lf 16174817453)) (node (lf 8120901717) (lf 136352327729252) (lf 8120901717) (lf 8120901717)) (node (lf 140204243140798) (lf 8191093036038052151308) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5704425491) (lf 1080980468130512980) (lf 5704425491) (lf 5704425491)) (node (lf 13624713411) (lf 112163072344140) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 1035951066443415638) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391797) (lf 7969903248337021779988) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 12886311068) (lf 1302559) (lf 1302559)) (node (lf 12175256455500754599946) (lf 119859653066806) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129454227497) (lf 1103475377529241626) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359079) (lf 828752502127362080) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1089541) (lf 112155286634503) (lf 1044942878038360132) (lf 1089541)) (node (lf 57727112241161) (lf 1080990364876013670) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 139650460008534) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 909828288926007304) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 123157785665632) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 119852807929896) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 1035940071327055948) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 6051207677487115059220) (lf 3383707) (lf 3383707))) (node (node (lf 5838921751) (lf 1008926169741606923) (lf 5838921751) (lf 5838921751)) (node (lf 11953940565910645915652) (lf 1117004869317623884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1013431976714764448) (lf 9371954915616207143002) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342661) (lf 6125057705276382412822) (lf 3342661) (lf 3342661))) (node (node (lf 12819095707) (lf 123155772080182) (lf 12819095707) (lf 12819095707)) (node (lf 1495239061920104460) (lf 116554004594742) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040681643) (lf 1103496269324222506) (lf 16040681643) (lf 16040681643)) (node (lf 3482023) (lf 7969930276531855818784) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 136348502523944) (lf 1044957171689521246) (lf 13221601413)) (node (lf 12550758563) (lf 136350985551912) (lf 12550758563) (lf 12550758563)) (node (lf 1531272257522516036) (lf 1144046259230720112) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114800375) (lf 8781650052977196253192) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731789) (lf 119859653435482) (lf 2214731789) (lf 2214731789)) (node (lf 102816283967642) (lf 1117015860944044072) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101304989) (lf 116554944135252) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 7010501419716539875348) (lf 3293455) (lf 3293455))) (node (node (lf 1261056276323024916) (lf 1144037459110920203) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1035941177349128326) (lf 139649520484438) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603338648727339076) (lf 9150621011627589025888) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342673) (lf 855785094336987158) (lf 3342673) (lf 3342673))) (node (node (lf 864779649745649808) (lf 139650460254334) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436465227) (lf 119853479051318) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574767) (lf 7969624018563054534664) (lf 69826572574767) (lf 69826572574767)) (node (lf 3416479) (lf 972878685588357156) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740061023700435124228) (lf 11543830628) (lf 8781695136252470034526) (lf 9740061023700435124228)) (node (lf 7449468967) (lf 12482953256) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 12885721174) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121530463204868280) (lf 8559955859918876213260) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1543675923) (lf 954875276826345479) (lf 1543675923) (lf 1543675923)) (node (lf 864796144299262110) (lf 119858310889526) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105785658228184424395685918) (lf 1035944469373681748) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227941) (lf 855785094202769428) (lf 3227941) (lf 3227941))) (node (node (lf 8043618172539944263818) (lf 11544002600) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15637979273) (lf 1117019162968784998) (lf 15637979273) (lf 15637979273)) (node (lf 128108608413863) (lf 1103469878763061256) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 7674755344256643710998) (lf 3490139) (lf 3490139))) (node (node (lf 12013854883) (lf 1117004868243882060) (lf 12013854883) (lf 12013854883)) (node (lf 16040714443) (lf 1117024657037197366) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 7010438362724686807048) (lf 17114718383) (lf 17114718383)) (node (lf 10470121512) (lf 828755801064947750) (lf 10470121512) (lf 10470121512))))) (node (node (node (node (lf 1597573) (lf 126454307012619) (lf 8781650069469870669862) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1080983767806247002) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132506252353743) (lf 981901279482298452) (lf 132506252353743) (lf 132506252353743)) (node (lf 811091) (lf 8560027915313891016712) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 9060515894) (lf 112710479093893) (lf 112710479093893)) (node (lf 131954281660588) (lf 112156897542184) (lf 131954281660588) (lf 131954281660588)) (node (lf 16711885013) (lf 1144050657679884408) (lf 16711885013) (lf 16711885013)) (node (lf 3195139) (lf 7453250294686092181516) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 119855827861590) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161600707) (lf 123158188621920) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457315872) (lf 126450683117654) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359031) (lf 8781623037976501747732) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 119858311430234) (lf 6375612447) (lf 6375612447)) (node (lf 13758980291) (lf 131954281152566) (lf 13758980291) (lf 13758980291)) (node (lf 13282160193960349040680) (lf 1103472079396962336) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309929) (lf 7674593220167616217120) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 116557561364520) (lf 999907981276201030) (lf 1409392645)) (node (lf 1333122667058069512) (lf 1144050655263965304) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 6107619411) (lf 1117012566838542426) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 1044936277747367944) (lf 2007253) (lf 2007253))) (node (node (lf 1302667) (lf 131953878687856) (lf 1302667) (lf 1302667)) (node (lf 1573049) (lf 131948912230440) (lf 1573049) (lf 1573049)) (node (lf 122610245001371) (lf 8855419052257054507084) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 7969669061156398088212) (lf 3260681) (lf 3260681))) (node (node (lf 10134634630) (lf 1035947767908483083) (lf 10134634630) (lf 10134634630)) (node (lf 14295867589) (lf 1008922876307046484) (lf 14295867589) (lf 14295867589)) (node (lf 1859683) (lf 1144034160576069722) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7969732112650693017622) (lf 3260743) (lf 3260743))) (node (node (lf 14966841503) (lf 136349911810102) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082829) (lf 1035944469373550646) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857723052202) (lf 134704134553680) (lf 130857723052202) (lf 130857723052202)) (node (lf 3424627) (lf 8560289137286418513952) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 11543166987) (lf 7674737355146901635140) (lf 1105927)) (node (lf 15906218155) (lf 116553870131240) (lf 15906218155) (lf 15906218155)) (node (lf 1531272257522401300) (lf 1008918479602712652) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2039929) (lf 5903624713299868942348) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 12886007908) (lf 5436088337) (lf 5436088337)) (node (lf 69823216672799) (lf 136347495727144) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 1144030862041071700) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 7674584206371291693076) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033136959498) (lf 131950724382820) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13356277897) (lf 1080983768879988826) (lf 13356277897) (lf 13356277897)) (node (lf 1892455) (lf 9372063005305799114848) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 972878684648833046) (lf 3473749) (lf 3473749))) (node (node (lf 1008911880453079184) (lf 119859653607514) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302214727) (lf 123152013983798) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538181550126) (lf 6051198663690790535176) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3441023) (lf 7969849213937586257956) (lf 3441023) (lf 3441023)))) (node (node (node (lf 221195) (lf 136350985551883) (lf 221195) (lf 221195)) (node (lf 1564847) (lf 126456320278568) (lf 1564847) (lf 1564847)) (node (lf 103367511432038939215151174) (lf 139650862661718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16376496348) (lf 828744804203675660) (lf 16376496348) (lf 16376496348))) (node (node (lf 10403094675) (lf 1117004866834595916) (lf 10403094675) (lf 10403094675)) (node (lf 1144019321196232862) (lf 131952938975286) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202833862863) (lf 9150621005030519259220) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260711) (lf 972878684514615316) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682651) (lf 112160655638568) (lf 121506840682651) (lf 121506840682651)) (node (lf 15638143113) (lf 12886425654) (lf 15638143113) (lf 15638143113)) (node (lf 8781695141208057757862) (lf 1103463281961631756) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375457) (lf 8191327228716233981974) (lf 3375457) (lf 3375457))) (node (node (lf 8338730055520019054755) (lf 1008922875233304660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8781650092566125297862) (lf 116561118969940) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913489) (lf 8191029983444245594120) (lf 62129856913489) (lf 62129856913489)) (node (lf 10469425163) (lf 909828290939273254) (lf 10469425163) (lf 10469425163)))))) (node (node (node (node (node (lf 548869) (lf 12886179851) (lf 1071957877524906022) (lf 548869)) (node (lf 10773348921001831055364) (lf 1144030864054665300) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750395921) (lf 126456723619942) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107241) (lf 828750301493461000) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1400971) (lf 12885344267) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 116561118134312) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 1117012567241195610) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563509310) (lf 7969669056758351577100) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161207443) (lf 981901273039798283) (lf 14161207443) (lf 14161207443)) (node (lf 106115624272032) (lf 116560716202068) (lf 106115624272032) (lf 106115624272032)) (node (lf 1008928926708908190) (lf 1008926169741606998) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522857) (lf 7453367392674450538516) (lf 3522857) (lf 3522857))) (node (node (lf 121506840682637) (lf 10469802024) (lf 121506840682637) (lf 121506840682637)) (node (lf 1044953874766020744) (lf 126456320278582) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 62129454243941) (lf 1103469879568367636) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 6272613645666841002010) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 139648446742539) (lf 891817192172601406) (lf 1204363)) (node (lf 95668720124038) (lf 1080987066341130336) (lf 95668720124038) (lf 95668720124038)) (node (lf 123709085556881) (lf 1117009268303659092) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 8191102041038283653128) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 139647037456438) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 450611) (lf 981901273039798312) (lf 450611) (lf 450611)) (node (lf 50033349713947) (lf 8486457149184428113996) (lf 50033349713947) (lf 50033349713947)) (node (lf 3318163) (lf 972878683977744396) (lf 3318163) (lf 3318163))) (node (node (lf 116558232961156) (lf 6711590923) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505150531) (lf 954875282731991116) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025179345) (lf 1144040757645852758) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 828750302432985110) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 136350985846904) (lf 6375596055) (lf 6375596055)) (node (lf 8043708269824413548682) (lf 981896874993221686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880550) (lf 1103490771363348516) (lf 136355549880550) (lf 136355549880550)) (node (lf 3285391) (lf 891813892027105312) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 9060515880) (lf 972891881070067792) (lf 4630814725)) (node (lf 102816082665643) (lf 116559775957032) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916739) (lf 1144037463137697888) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 8191246156226359771144) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 112163071557643) (lf 1695879) (lf 1695879)) (node (lf 16644571321) (lf 1035947767908483112) (lf 16644571321) (lf 16644571321)) (node (lf 999919527894007962) (lf 1144026463994675276) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 6125039689778361270292) (lf 3260685) (lf 3260685))) (node (node (lf 2214780937) (lf 123154362826848) (lf 2214780937) (lf 2214780937)) (node (lf 56630687883331) (lf 1144030865128407124) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007331) (lf 9372026973210245202010) (lf 15504007331) (lf 15504007331)) (node (lf 3375437) (lf 7305658333195195957270) (lf 3375437) (lf 3375437))) (node (node (lf 106113677910173) (lf 12483526742) (lf 106113677910173) (lf 106113677910173)) (node (lf 8707854109071898132676) (lf 123151745466422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941677) (lf 1103509466014089296) (lf 1941677) (lf 1941677)) (node (lf 3424633) (lf 8191102056431446442020) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 112161729380359) (lf 8191327255104513048646) (lf 1122439)) (node (lf 130303739076749) (lf 126450682740776) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 116561118265428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456473) (lf 7010429357724455305228) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805715081) (lf 131954281341040) (lf 10805715081) (lf 10805715081)) (node (lf 106115691405487) (lf 1117024657037197352) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701911) (lf 9150566961834990714964) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 7010510426915794632724) (lf 3162395) (lf 3162395))) (node (node (lf 120409073885339) (lf 1080990361923141643) (lf 120409073885339) (lf 120409073885339)) (node (lf 14564253833) (lf 1117015864433901664) (lf 14564253833) (lf 14564253833)) (node (lf 61029808136231) (lf 1144046255204073572) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 7969849206241004863510) (lf 3424599) (lf 3424599))) (node (node (lf 2886000675) (lf 136352328024184) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 126450683117622) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 7969660047360073564168) (lf 140203907735783) (lf 140203907735783)) (node (lf 116557292929035) (lf 7969930278730879074340) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 286739) (lf 116558702215179) (lf 8191246172719034187814) (lf 286739)) (node (lf 11074289796) (lf 126454307012694) (lf 11074289796) (lf 11074289796)) (node (lf 12396716465226540220432) (lf 112162668986444) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177961) (lf 8560009900915381501960) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887797105876965343236) (lf 116557561364534) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174669997) (lf 12885721128) (lf 16174669997) (lf 16174669997)) (node (lf 8120901719) (lf 1117015865776078944) (lf 8120901719) (lf 8120901719)) (node (lf 140203773386943) (lf 828750301761896460) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1220629) (lf 1035944471588290644) (lf 1220629) (lf 1220629)) (node (lf 6644359235) (lf 12483657828) (lf 6644359235) (lf 6644359235)) (node (lf 1144036915530023070) (lf 1117012562409111638) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309867) (lf 8191246162823429537812) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489084556) (lf 139648446742568) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99739700883462732043010058) (lf 112163071557686) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243881) (lf 1103472078725873686) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457381) (lf 8191120065332397817882) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 12483387432) (lf 909834889216999492) (lf 1597587)) (node (lf 1035923583015338118) (lf 131951865233508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16174948497) (lf 126456320278614) (lf 16174948497) (lf 16174948497)) (node (lf 2023635) (lf 855785093397463048) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 112162669420620) (lf 647215) (lf 647215)) (node (lf 3422855189) (lf 1080980466318344232) (lf 3422855189) (lf 3422855189)) (node (lf 1558295504352788506) (lf 981896874993303628) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3482023) (lf 7305793435686459179020) (lf 3482023) (lf 3482023))) (node (node (lf 5838659603) (lf 131950455947350) (lf 5838659603) (lf 5838659603)) (node (lf 55531042021381) (lf 112161729577036) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709890896033) (lf 8486511200076538052698) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178821) (lf 8191075027137100775446) (lf 3178821) (lf 3178821))) (node (node (lf 12819112095) (lf 116558702215222) (lf 12819112095) (lf 12819112095)) (node (lf 42336231399437) (lf 1080976068271767606) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906463915) (lf 134702523793446) (lf 15906463915) (lf 15906463915)) (node (lf 3408241) (lf 1044936279357980704) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221568645) (lf 126453166161960) (lf 999917876880851032) (lf 13221568645)) (node (lf 12550774955) (lf 11543543848) (lf 12550774955) (lf 12550774955)) (node (lf 1744981) (lf 139650460008548) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 8560262102494514708488) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 12886007894) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 104466155454634) (lf 123152013983784) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832853149) (lf 9372062994310682837068) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 8560009907512451268628) (lf 3211535) (lf 3211535))) (node (node (lf 5972959253) (lf 1117015861950873696) (lf 5972959253) (lf 5972959253)) (node (lf 12027736550504854511622) (lf 126455380754518) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731139264549) (lf 1117015860944076896) (lf 57731139264549) (lf 57731139264549)) (node (lf 3178833) (lf 828755799991205910) (lf 3178833) (lf 3178833))) (node (node (lf 123705863938193) (lf 126456320720998) (lf 123705863938193) (lf 123705863938193)) (node (lf 8707854107422429315212) (lf 136347495612470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 6051162634893771505672) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 882806693040783396) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 11543830614) (lf 8560289163674697580624) (lf 1122313)) (node (lf 4228243499) (lf 12886425640) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 1144030866470584404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121531563521933528) (lf 7674512144379207122956) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14027071633) (lf 136352327729163) (lf 14027071633) (lf 14027071633)) (node (lf 140200686117023) (lf 112161729380406) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364418639) (lf 8855446078252865290324) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326235) (lf 7969741118750436147220) (lf 3326235) (lf 3326235))) (node (node (lf 120409073868947) (lf 1144040757645852683) (lf 120409073868947) (lf 120409073868947)) (node (lf 14027366537) (lf 136350985551972) (lf 14027366537) (lf 14027366537)) (node (lf 128108608643239) (lf 9372063008604333998182) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 8191237156723686408214) (lf 3391835) (lf 3391835))) (node (node (lf 12013838499) (lf 112160655835212) (lf 12013838499) (lf 12013838499)) (node (lf 16040730831) (lf 1080990361923141686) (lf 16040730831) (lf 16040730831)) (node (lf 16040911055) (lf 6051207670890045292552) (lf 16040911055) (lf 16040911055)) (node (lf 10469310471) (lf 8560262117887677497380) (lf 10469310471) (lf 10469310471))))) (node (node (node (node (lf 1138821) (lf 123155772080139) (lf 8191327237512327004198) (lf 1138821)) (node (lf 56628003282983) (lf 1008926173768187994) (lf 56628003282983) (lf 56628003282983)) (node (lf 132505178595533) (lf 1117004870257147980) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 7674584199774221926408) (lf 974947) (lf 974947))) (node (node (lf 112710479126669) (lf 119852807667723) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174653585) (lf 954875276826345512) (lf 16174653585) (lf 16174653585)) (node (lf 8120967257) (lf 1117019164310962278) (lf 8120967257) (lf 8120967257)) (node (lf 140203706269886) (lf 8560027917512914272268) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 172037) (lf 1117009264881107028) (lf 172037) (lf 172037)) (node (lf 14161584323) (lf 116561118855252) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 1080987063388209238) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 7969930269934786052116) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 112161730035788) (lf 2214846491) (lf 2214846491)) (node (lf 120410416455883) (lf 123158187999286) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738601) (lf 134702523695130) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408231) (lf 7969732118148251156512) (lf 3408231) (lf 3408231)))) (node (node (node (lf 872488965) (lf 112159246352424) (lf 1071964475802632260) (lf 872488965)) (node (lf 57727112224777) (lf 1117019161895043174) (lf 57727112224777) (lf 57727112224777)) (node (lf 5839167571) (lf 119859250495578) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 936849886690279432) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 12483067915) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 123151745466408) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733373595) (lf 1080976068271849548) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 6124994653782087483412) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 119853479051275) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953940565911115702276) (lf 1144026467081896012) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1013431976714698912) (lf 1035947767908565082) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162439) (lf 828752501456273430) (lf 3162439) (lf 3162439))) (node (node (lf 14966579355) (lf 10469802038) (lf 14966579355) (lf 14966579355)) (node (lf 1495237412451287052) (lf 981901273039798326) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15235375275) (lf 134702926594110) (lf 15235375275) (lf 15235375275)) (node (lf 3506545) (lf 8560226086891635212320) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11074183301) (lf 136348770959400) (lf 1071978769453793374) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 139649520484392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531272257522515988) (lf 1144050657277231224) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 8781695088973470040072) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 119859653066763) (lf 5435957261) (lf 5435957261)) (node (lf 855786745484361882) (lf 1144037459110920232) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832804045) (lf 1035944469373567060) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 7231862348601457147924) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275651919880) (lf 126452897726564) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14027382981) (lf 1008926174841929818) (lf 14027382981) (lf 14027382981)) (node (lf 1603338648727339044) (lf 9371981940512506298464) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375445) (lf 882806692101259286) (lf 3375445) (lf 3375445))) (node (node (lf 1008894837821505680) (lf 112163072213068) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465223) (lf 1080983764853276726) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143398363182) (lf 8559919828922833928200) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3359103) (lf 999900283352629284) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79174032212100) (lf 11543543819) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 119859250413608) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 126456722931798) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 8781316788803793485836) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 954875276826345483) (lf 1812111379) (lf 1812111379)) (node (lf 1144019871287689390) (lf 123156845822006) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 123710025195727) (lf 1080980466318475348) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 882806691967041556) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539877081226) (lf 10469425192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15638143185) (lf 1144040760733057126) (lf 15638143185) (lf 15638143185)) (node (lf 131407143297191) (lf 1103472077786349576) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244383) (lf 7969903249436533407766) (lf 3244383) (lf 3244383))) (node (node (lf 15235080355) (lf 1144026466008154188) (lf 15235080355) (lf 15235080355)) (node (lf 14966972615) (lf 1144046255204073526) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 7231799291609604079624) (lf 140203773452495) (lf 140203773452495)) (node (lf 11544002571) (lf 855785095410728998) (lf 11544002571) (lf 11544002571))))) (node (node (node (node (lf 1138823) (lf 136349911933048) (lf 8781695105466144456742) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1117012564825276506) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101206733) (lf 1008922877246570580) (lf 15101206733) (lf 15101206733)) (node (lf 811059) (lf 8781388844198808289288) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 6711328779) (lf 112711552835717) (lf 112711552835717)) (node (lf 131953073684624) (lf 1080976068271767592) (lf 131953073684624) (lf 131953073684624)) (node (lf 16711950553) (lf 954875276960628812) (lf 16711950553) (lf 16711950553)) (node (lf 3227907) (lf 882806691430170636) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 119852807929867) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 12886311012) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401054597152) (lf 131948912345174) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408183) (lf 8560289130689348747284) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 123156846313568) (lf 2080595991) (lf 2080595991)) (node (lf 14698520779) (lf 136352327729206) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803303) (lf 134702523744288) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342697) (lf 7969741125347505913888) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 9060401192) (lf 1044943977549987910) (lf 2483134469)) (node (lf 1400875) (lf 11543167016) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 123157785378912) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 1071957875511640072) (lf 2023543) (lf 2023543))) (node (node (lf 1433739) (lf 131953878720624) (lf 1433739) (lf 1433739)) (node (lf 16644571321) (lf 136347495612456) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253867210) (lf 8486511192379956658252) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 8191029990041315360788) (lf 3326217) (lf 3326217))) (node (node (lf 10604437638) (lf 1080983766665396314) (lf 10604437638) (lf 10604437638)) (node (lf 13758931077) (lf 116559776088148) (lf 13758931077) (lf 13758931077)) (node (lf 6913040483) (lf 8855473103149164445786) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 8191093041535610290198) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 139648446742582) (lf 1318945) (lf 1318945)) (node (lf 121509793849541) (lf 1080980466318344246) (lf 121509793849541) (lf 121509793849541)) (node (lf 129757540335786) (lf 134704671424600) (lf 129757540335786) (lf 129757540335786)) (node (lf 3506547) (lf 8781695102167609573408) (lf 3506547) (lf 3506547)))) (node (node (node (lf 73735) (lf 12483657863) (lf 8781541999571487998020) (lf 73735)) (node (lf 95119232770189) (lf 5771804712) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 112163071754316) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264484952) (lf 6051198665889813790732) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 9731940489) (lf 12885721099) (lf 9731940489) (lf 9731940489)) (node (lf 1432179319744348190) (lf 139646433263656) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332690034775) (lf 8265123246295321624660) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408153) (lf 7969732111551181389844) (lf 3408153) (lf 3408153))) (node (node (lf 102815008792731) (lf 136347495727115) (lf 102815008792731) (lf 102815008792731)) (node (lf 14564335815) (lf 1117012565899018330) (lf 14564335815) (lf 14564335815)) (node (lf 61029942616135) (lf 1080990361923141732) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 999900282413105174) (lf 3490133) (lf 3490133))) (node (node (lf 1008911880453062800) (lf 123158188490848) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6375989323) (lf 1035951066443415606) (lf 6375989323) (lf 6375989323)) (node (lf 16175194343) (lf 6124985639985762959368) (lf 16175194343) (lf 16175194343)) (node (lf 3473791) (lf 7674728330355460833316) (lf 3473791) (lf 3473791)))) (node (node (node (lf 352267) (lf 136350985707640) (lf 352267) (lf 352267)) (node (lf 1958063) (lf 131953878499368) (lf 1958063) (lf 1958063)) (node (lf 103367511432038939215151126) (lf 1008926176184107098) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 7231799293808627335180) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 116557292945492) (lf 12013707411) (lf 12013707411)) (node (lf 12953575609) (lf 136350985551926) (lf 12953575609) (lf 12953575609)) (node (lf 140202833862815) (lf 9371981933915436531796) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309863) (lf 999900282278887444) (lf 3309863) (lf 3309863))) (node (node (lf 121506572230805) (lf 116558702215208) (lf 121506572230805) (lf 121506572230805)) (node (lf 1044953874766020804) (lf 112162668904502) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076843046387410583718) (lf 1103466580496564236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408225) (lf 8560262110191096102934) (lf 3408225) (lf 3408225))) (node (node (lf 1351717) (lf 116558702346324) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 12886425686) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 8559964864919107715080) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 12483526791) (lf 936849888703545382) (lf 12483526791) (lf 12483526791)))))) (node (node (node (node (node (lf 155659) (lf 12886179979) (lf 8560145025396877279270) (lf 155659)) (node (lf 94569074278532) (lf 119857237147734) (lf 94569074278532) (lf 94569074278532)) (node (lf 62128917192721) (lf 136352328269944) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194349) (lf 7305631303900850290696) (lf 16175194349) (lf 16175194349))) (node (node (lf 1663115) (lf 112159246352438) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 12885606440) (lf 16040452263) (lf 16040452263)) (node (lf 5973401685) (lf 1144034165005467738) (lf 5973401685) (lf 5973401685)) (node (lf 140204310388959) (lf 8559964867118130970636) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 12483657814) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621479582) (lf 119853479051350) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3195179) (lf 7674728321559367811092) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 126454307012648) (lf 121506572181645) (lf 121506572181645)) (node (lf 1044953874766004360) (lf 131953878499382) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 66527500755045) (lf 1103472078591655956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 828750302701420570) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335435) (lf 11543830568) (lf 936853188446388286) (lf 1335435)) (node (lf 1035923583015338118) (lf 1117015863360159840) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132505178579089) (lf 1144030866067931220) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 8560036922513145774088) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980976582794) (lf 12886425735) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 1008922871206674472) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 8855392030659290234956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326211) (lf 999900281742016524) (lf 3326211) (lf 3326211))) (node (node (lf 954848892909928580) (lf 9328951382) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042021443) (lf 112161729462348) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179297) (lf 1144046255204073558) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309887) (lf 7010483406417541988374) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 139649520730238) (lf 6375858207) (lf 6375858207)) (node (lf 1679437) (lf 1008918473160097846) (lf 1679437) (lf 1679437)) (node (lf 16040960227) (lf 1103496268921569316) (lf 16040960227) (lf 16040960227)) (node (lf 3309935) (lf 936849888300892192) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 6711214091) (lf 999913478834339920) (lf 9463472261)) (node (lf 11745468587) (lf 11543429160) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 126456320278628) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 7969930263337716285448) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 116561118552148) (lf 1433759) (lf 1433759)) (node (lf 105015911276715) (lf 1080983764853276712) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 8855473095452583051340) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 828750302298767380) (lf 3293453) (lf 3293453))) (node (node (lf 5972959255) (lf 1035951068658057312) (lf 5972959255) (lf 5972959255)) (node (lf 12027664488512300269574) (lf 119858310889558) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859779) (lf 9372063002007264231514) (lf 1859779) (lf 1859779)) (node (lf 3391821) (lf 7674593214670058078230) (lf 3391821) (lf 3391821))) (node (node (lf 123705863954589) (lf 119859250954330) (lf 123705863954589) (lf 123705863954589)) (node (lf 8117504253868195217548) (lf 6711590966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 1103509466550960216) (lf 16175177933) (lf 16175177933)) (node (lf 3449251) (lf 8560036937906308562980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 112161729380363) (lf 8560289158177139441734) (lf 1237127)) (node (lf 1062944631225090188) (lf 131948911968296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406036) (lf 1035944475413495892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775456441) (lf 7231790286609372577804) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187977) (lf 131954281152523) (lf 1187977) (lf 1187977)) (node (lf 106115691405471) (lf 1144046255204073512) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001951) (lf 9371927890719907987540) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195163) (lf 7231871355800711905300) (lf 3195163) (lf 3195163))) (node (node (lf 102815008776339) (lf 1117019159478976523) (lf 102815008776339) (lf 102815008776339)) (node (lf 15637995657) (lf 1144037462198173792) (lf 15637995657) (lf 15637995657)) (node (lf 108203214782563847118798918) (lf 1144050653250650212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 7453367393773962166294) (lf 3490135) (lf 3490135))) (node (node (lf 6644097059) (lf 139650862907518) (lf 6644097059) (lf 6644097059)) (node (lf 14027448523) (lf 131948912345142) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735759) (lf 8191020976244990836744) (lf 140203907735759) (lf 140203907735759)) (node (lf 9060401163) (lf 8191291207615796346916) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 548899) (lf 10470088790) (lf 7969930279830390702118) (lf 548899)) (node (lf 11544076420) (lf 131951865233494) (lf 11544076420) (lf 11544076420)) (node (lf 12396716473473078771728) (lf 112162669101132) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177937) (lf 6125057697579801018376) (lf 16175177937) (lf 16175177937))) (node (node (lf 95117487743109) (lf 9060401206) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174817455) (lf 131954281152552) (lf 16174817455) (lf 16174817455)) (node (lf 66526963769429) (lf 126456722931812) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271902) (lf 6125057699778824273932) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 172051) (lf 1035944469373550603) (lf 172051) (lf 172051)) (node (lf 6644392003) (lf 136351925502072) (lf 6644392003) (lf 6644392003)) (node (lf 1843297) (lf 1144034160575987798) (lf 1843297) (lf 1843297)) (node (lf 3326251) (lf 8560181044298291658772) (lf 3326251) (lf 3326251))) (node (node (lf 990878240020267148) (lf 11544002614) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12175202411205714526218) (lf 116561118134326) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500754985) (lf 134702523662358) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506533) (lf 936849887898239002) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 12886007848) (lf 936856486981271620) (lf 1597603)) (node (lf 22542605918217) (lf 136349911810148) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353681) (lf 131953878499414) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 882806691161735176) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 116560715898964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 303125) (lf 1117009263874179112) (lf 303125) (lf 303125)) (node (lf 12765570287405265141786) (lf 1008918473160179788) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 8191264172823892541452) (lf 3514795) (lf 3514795))) (node (node (lf 3691241495) (lf 136348502523990) (lf 3691241495) (lf 3691241495)) (node (lf 11953868503918561476612) (lf 1035940076024807500) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709622460577) (lf 8855446081551400173658) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195205) (lf 8560009908611962896406) (lf 3195205) (lf 3195205))) (node (node (lf 14966595743) (lf 10469687350) (lf 14966595743) (lf 14966595743)) (node (lf 44535388872717) (lf 1117004865827602486) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040878283) (lf 1103496269055787046) (lf 16040878283) (lf 16040878283)) (node (lf 3441009) (lf 7969885240535582031904) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000375941) (lf 131950455947304) (lf 1044953873154637912) (lf 10000375941)) (node (lf 11745452195) (lf 126455380754472) (lf 11745452195) (lf 11745452195)) (node (lf 46734814781461) (lf 1117019163908309094) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 8781623031379431981064) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 12885606411) (lf 1187857) (lf 1187857)) (node (lf 104466155454618) (lf 1035951066443415592) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101305045) (lf 981901273039814740) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 6125057704176870785044) (lf 3244303) (lf 3244303))) (node (node (lf 5972860937) (lf 1117015860944044043) (lf 5972860937) (lf 5972860937)) (node (lf 98531217821735768159698950) (lf 131952938975318) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 55531981545509) (lf 1144037459110953056) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211601) (lf 7305676347593705472022) (lf 3211601) (lf 3211601))) (node (node (lf 123708011454621) (lf 131953878859888) (lf 123708011454621) (lf 123708011454621)) (node (lf 8707854109071898083468) (lf 139646433148982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574823) (lf 6124949611188743929864) (lf 69826572574823) (lf 69826572574823)) (node (lf 3187075) (lf 891813892295540772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541129293829) (lf 119858310889483) (lf 8560289168072744091736) (lf 22541129293829)) (node (lf 7449468971) (lf 112162668904488) (lf 7449468971) (lf 7449468971)) (node (lf 48934106587207) (lf 119859653066838) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531563521933496) (lf 7969660049559096819724) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1712273) (lf 139650862735486) (lf 1712273) (lf 1712273)) (node (lf 140200551866543) (lf 116559775957046) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418591) (lf 9150593983432754987092) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277089) (lf 8191102047635353419796) (lf 3277089) (lf 3277089))) (node (node (lf 6862900449933387776138) (lf 1117024658312331376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15638143173) (lf 139649520484452) (lf 15638143173) (lf 15638143173)) (node (lf 131407277777095) (lf 9372063014101892137072) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 8560172038198548529174) (lf 3440987) (lf 3440987))) (node (node (lf 15235063971) (lf 1035940074951065676) (lf 15235063971) (lf 15235063971)) (node (lf 13893198023) (lf 1117019159478976566) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 6124994647185017716744) (lf 16040911023) (lf 16040911023)) (node (lf 10470088744) (lf 8560289139485441769508) (lf 10470088744) (lf 10470088744))))) (node (node (node (node (lf 1204357) (lf 10469801995) (lf 8560262118987189125158) (lf 1204357)) (node (lf 56628540153895) (lf 119857237229658) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101206735) (lf 1144026468021420108) (lf 15101206735) (lf 15101206735)) (node (lf 974931) (lf 7969732104954111623176) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 123154362794038) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174817425) (lf 112155958018088) (lf 16174817425) (lf 16174817425)) (node (lf 15101272277) (lf 1144040762075234406) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 696341) (lf 1117009263874179083) (lf 696341) (lf 696341)) (node (lf 15235326147) (lf 12886310998) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 1117015860944044118) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506485) (lf 8560226080294565445652) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 116559776546900) (lf 2214846487) (lf 2214846487)) (node (lf 13893214411) (lf 12885721142) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 1103486372645683226) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424615) (lf 8560027928508030550048) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483101701) (lf 112155286634507) (lf 936857586492899398) (lf 2483101701)) (node (lf 1333122667058085924) (lf 1117024659453182064) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6107603027) (lf 1035947773545726042) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 972878683709308936) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433745) (lf 126456320548966) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 6711590952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 1144026463994560588) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 828744804740546580) (lf 3211529) (lf 3211529))) (node (node (lf 86871553228934) (lf 119856096378970) (lf 86871553228934) (lf 86871553228934)) (node (lf 13758931139) (lf 116559775973460) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976446263456) (lf 1080983764853358682) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211591) (lf 7231862349700968775702) (lf 3211591) (lf 3211591))) (node (node (lf 12819095703) (lf 126454307012662) (lf 12819095703) (lf 12819095703)) (node (lf 121510062301387) (lf 1008922871206674486) (lf 121510062301387) (lf 121510062301387)) (node (lf 130857723248842) (lf 134703329247300) (lf 130857723248842) (lf 130857723248842)) (node (lf 3359091) (lf 8191327234213792120864) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 139647037456424) (lf 1071984267011932264) (lf 13221666949)) (node (lf 11611234469) (lf 12482691112) (lf 11611234469) (lf 11611234469)) (node (lf 12544182333624451366932) (lf 112163071639628) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114783975) (lf 5534689831825006821388) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731785) (lf 123158188318816) (lf 2214731785) (lf 2214731785)) (node (lf 1564735) (lf 126450683117608) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1080980466318360660) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 7305649324896429572116) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 126450683117579) (lf 1269787) (lf 1269787)) (node (lf 14564253893) (lf 119858310971482) (lf 14564253893) (lf 14564253893)) (node (lf 1603336999258325028) (lf 9150666047623862812768) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 891813891356016662) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880453079196) (lf 116561118724180) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6376005711) (lf 1117012562409111606) (lf 6376005711) (lf 6376005711)) (node (lf 13503584177088541343790) (lf 5534689829625983565832) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3383707) (lf 1044936279626416164) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 126455380754443) (lf 1138699) (lf 1138699)) (node (lf 1433771) (lf 123157785346088) (lf 1433771) (lf 1433771)) (node (lf 52232641470535) (lf 131954281152598) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007261) (lf 6051207673089068548108) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 981896874993221643) (lf 1812127763) (lf 1812127763)) (node (lf 1144019871287689374) (lf 11543543862) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 140202833862875) (lf 1117009263874310228) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 891813891221798932) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397525) (lf 12483526696) (lf 88521223397525) (lf 88521223397525)) (node (lf 14564335753) (lf 1117024660526923888) (lf 14564335753) (lf 14564335753)) (node (lf 9076870068535266394310) (lf 134702523547656) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277151) (lf 7969930271034297679894) (lf 3277151) (lf 3277151))) (node (node (lf 12013887651) (lf 116558702231636) (lf 12013887651) (lf 12013887651)) (node (lf 16040714439) (lf 1144050653250650166) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762097385646) (lf 7305586267904576503816) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 11544002699) (lf 882806693175001126) (lf 11544002699) (lf 11544002699))))) (node (node (node (node (lf 1204359) (lf 136349911810059) (lf 936849888971980842) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1144034162589548634) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16174948557) (lf 116560715612244) (lf 16174948557) (lf 16174948557)) (node (lf 679987) (lf 828753600028393480) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 126452897726518) (lf 112711552966797) (lf 112711552966797)) (node (lf 131954281660560) (lf 1117004865827602472) (lf 131954281660560) (lf 131954281660560)) (node (lf 136354476007636) (lf 8043735291414593568844) (lf 136354476007636) (lf 136354476007636)) (node (lf 3252619) (lf 891813890684928012) (lf 3252619) (lf 3252619))) (node (node (lf 85771907383428) (lf 123154362794070) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161633475) (lf 126456723505254) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212121) (lf 136347495727190) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424567) (lf 8781695095570539806740) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 11544002660) (lf 4228112411) (lf 4228112411)) (node (lf 13893198019) (lf 139650862661686) (lf 13893198019) (lf 13893198019)) (node (lf 16175145191) (lf 1103509462792863776) (lf 16175145191) (lf 16175145191)) (node (lf 3162479) (lf 8560036935707285307424) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630618117) (lf 119855827861544) (lf 1071965575314260038) (lf 4630618117)) (node (lf 1342097980609806346) (lf 12483657768) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5839151123) (lf 1035951072080609376) (lf 5839151123) (lf 5839151123)) (node (lf 8523817079) (lf 7969849198544423469064) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 136351925075979) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 139646433148968) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253867162) (lf 8855446073854818779212) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 8559964871516177481748) (lf 3178765) (lf 3178765))) (node (node (lf 2214780949) (lf 1117012562409111563) (lf 2214780949) (lf 2214780949)) (node (lf 14295801989) (lf 1035944474071318612) (lf 14295801989) (lf 14295801989)) (node (lf 6778806339) (lf 9150621008329054142554) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 8560027923010472411158) (lf 3342663) (lf 3342663))) (node (node (lf 6509830175) (lf 12886425756) (lf 6509830175) (lf 6509830175)) (node (lf 130305886871749) (lf 1117009263874179126) (lf 130305886871749) (lf 130305886871749)) (node (lf 130857051963562) (lf 134705074077790) (lf 130857051963562) (lf 130857051963562)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 12483657739) (lf 8191264204709729747014) (lf 188423)) (node (lf 11611185293) (lf 119852807667752) (lf 11611185293) (lf 11611185293)) (node (lf 121510599237781) (lf 116561118150740) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161192) (lf 6124985642184786214924) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805715085) (lf 12886040676) (lf 10805715085) (lf 10805715085)) (node (lf 1432213954964602910) (lf 1080990361923141672) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 53332690034767) (lf 981901273710936148) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424537) (lf 8191093040436098662420) (lf 3424537) (lf 3424537))) (node (node (lf 120407194837147) (lf 136348770959460) (lf 120407194837147) (lf 120407194837147)) (node (lf 15638077639) (lf 1144034163663290458) (lf 15638077639) (lf 15638077639)) (node (lf 61029942616103) (lf 1117019159478976612) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 1044936278686892054) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 12886179940) (lf 1335331) (lf 1335331)) (node (lf 7449731147) (lf 1080987063388209206) (lf 7449731147) (lf 7449731147)) (node (lf 17114734831) (lf 828743704423596040) (lf 17114734831) (lf 17114734831)) (node (lf 3506559) (lf 8191237164420267802660) (lf 3506559) (lf 3506559)))) (node (node (node (lf 614411) (lf 139649520484363) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 136351925076008) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 119859653148762) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438225983) (lf 7305586270103599759372) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 116554004594699) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389089) (lf 139649520484406) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699612367) (lf 9150666041026793046100) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326247) (lf 1044936278552674324) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230797) (lf 10469687336) (lf 121506572230797) (lf 121506572230797)) (node (lf 972891882010476680) (lf 119859250413622) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9076870068535266164902) (lf 1103472078054785036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 8781623039076013375510) (lf 3440993) (lf 3440993))) (node (node (lf 6778298403) (lf 1035944472997576788) (lf 6778298403) (lf 6778298403)) (node (lf 53331750412365) (lf 119859653853274) (lf 53331750412365) (lf 53331750412365)) (node (lf 202317723713640) (lf 828747002958528520) (lf 202317723713640) (lf 202317723713640)) (node (lf 12483526667) (lf 972878685722574886) (lf 12483526667) (lf 12483526667)))))))
set_option maxRecDepth 524288 in
private def p34532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ac89bc067226d47ae03d80f502b147a62a38030826f019c09b512780ce06ac89351e7835e149c0ea435380d60d4a8f2c5df0d29478e2728b468e871ca43a151838d7e1b963e786e48dfb00448c186fca3c3167c14f51df805a0d028eec083036a474a8edc201212104de0d581368da306ac06640af8da202ba89cc04700ca44e28ecc04b215d475e02590caa3ab03bc1f480cca3a703bc8e8c3eb019932b623c8caca35700448d586c280eb008400c8074a39f10a429c51278272005c89351cd8cfe2b8a8e5c07d2299472639a86b4a38f017403f86a5235947163738736a3870c2c1c951c181de46fa3a0c7d10e8146fe042827701991b2e02e80af0d961f3c35a80730006468a8dec295019946ee07581d4a37303848dbc06904f203328d9c19f00f646ca8dac3eb0a1946ce07b82b3229946c621080cca35f02e414f408d806a023234fc22f0d3d1c2635c8708a35b0f4c02e830b06911b5636a80aea3571efc34e509f8a2a427a34fc05d0d3d46a6352834ca34f1b2c05751a5815e1b2c3e786b500e5468e107821c8f731f4c3dc8620a343184414f519f8a2a103a170c1930cfe0b82392c7a50e494676308829ca27f0044057913f0d351c363bc870ca337019c0dc81388dd7067c03d86ea8e631efc39850c78c12429239fc7290e7d1c9e0c090c68dd70b740ac87270ef21baa37ac6f5015d4666028825d232f07ac10346cd8d9a02ba8a0c0af228205628cac3030589427e057840f213e1b2a8c9c65b0581464607c8706a31f10ec26e84a8a31b13746a7512d80d244b28c5c43708a508fe03e823ea31301940249126a193019402490c8a30f1d4c39486c88d8f1c343bc86c6a30b038412f8298a3071de4351422584f20892381c7b30e05460605a80c122a545fe21b849322391abe357875ca25b09e4896517da1a6146a8bdc63f0cbd45e612f8190a2ef1f643b6c7d30ed91b5e36b87088f8b1f1c3e246d38da602ba8bac7670f0a1f7a3abc7d30ead45ce32484e50d0945c60d982faa2df161c848512f81be44ba3eac7d70faa445a8b6c3ed019945ae1fc85088d530374354470780ce06dc09b4241848202bc89f8706a2d307942b282228df31efc37c46b98f7e1ae28a6c05f015e453409a516781da14bc0ed46c18fa21b028b2d0830f0d44ce31091330f0d455e03e806103ca455c12086f722c71f44383516180c2455a8a5c1950e7302bc04586f58d961f3c35f46a98102011c05046a58e7e02bc35486d48d331bd437e86990d4a1ad439e914a8d9f1b3c057469f815e1b2c36786990d3e1ad439c914ba29601ca8afc30722bb02bc1a486cf22b71efc39c51598dfa1de439e515783ca08728aac30b08f20d3a8a9c04900e94546043914f87ce033236bc7bf0dad453636b87bf0d9d452e0028348a25f02040c0912ea2930a148a3c06904491ba63d286e8a28b08046885135a26a1bd28a1c7cf0de91b9e3e886e68e6b1f3c39a51418dce44fe3e886cc82e7020c0b9513d84f60bea89dc0b5053144e606e8074a26f03e409b46d98db21e9437d51358f9e1ad2899c7d70f6d44c635286fc841f1bf405786a50da508261048019041d05d6041810102e944be02780a0a25b07a4112512b8fba1ec62ff86ad8d5a1ec2842d0850cb944a6073829ca24f039403a42f7810605d217ac2f7018e0bd2892c5e50d211c8e31d833b09aa1192358c6b10e45448e0f981f50c6d439e26c90e6a243085c7a4511f8c72126c2d0866ca23b115488dc75d0cc21abe35787ca8d671acc3ea5119812a0f3a88bc63f0d0944563e187138fa61c4a359c6b30f821982889c0cb0a154446881851aa1e718e4879510f8c7e198285ed0bd006144363ac8454a217192c34251098ef6146a38dc7d70e35441e2d18612a20b1464881c7570fa61df2880c43708a943fe265867aa1fb04cc15b50fb854a085c15a47bb8f7618823acc7c70eb143e632986908dc31abc37050f780aa082a3b5c7d70ed543d63b587d70f8143ce2ce866ca1e303ac14c50ef8c72168c33650ed839e14e2355c6ab0e3e0ada875c7550ec31f5c3b050e9852e0a3c06646058c0a19ea873c1cb012a0632872c6510916438e099847ca1c3189484a50df8502095286ec32f00221cb43e78696a1b7170c265839d0789436634085fd0faa1f5c3d550d78cba435628c90d38f8a1f1c3bf50d1886a114a867c1ed03d60b4a866c2e9059d432e03290c981ce01d2296c3190a59431e07c811ea18b047c015820ca18702e406481d4a1831cec3d286d8a17f02fc0628030a17b07b40f78636a177194c28150b980d619b432a8352a16f0fe406650b589a20f2a786cf191d7a11d478650b3835e1412858c0e503560752857c0e5215b019403a41dd89a20f3a0ebc1dd016a075a339c49d0ce542ae2e5867aa15318e433950a78c72194c33850a581d6428e181829ea143102c39a909f8f9e1d3284ec27d0bed14b604383ef0749148e296867a8a0f06bc0ea85230cf5140e28380c90a05426e32284950cc142662e590978c4e425626c867aa12707c412a50918cbe1554847c7c30f131f4c3c4508d8b96422e268867aa113105c21580cca10f1a0c842c7c121071f5c3ea50818c861234330507f821205c283ec6310c5a15f42bb8287044941ee3228660a0f311142238030845b07c413f822ca0ef137483ac43b094d) (ReplayFast.packedGroup 6 0x136c95b87c30e8e0ecc47c929989964a62952c4cd25494ade942896d2552243c247910ea56b4a144b6843308aa24ac3ab84e5255d4aa6945928512da4aa4221929f127624ac3b684e109124abe3be8518a553206c945928512da18fc26b84950cc21f2c3c185191172136c270893b254b059425f528b892a4a2c487928512da18fc3f5807700f601fc954865d0f861f043b69083253e4a94255868512760b5c40d84c90236047445c816509864abc16752a5a516243c3b6929f250a25b426d84e11276132425f92a510354aa6942896d2552160c1fe928512da18fc33087c121061a042e685fb12ca170430952b192764aae27084aaa53f01ec03f843308864a7a945c3fd021a123c959893b25561df43ab845b06464a2a955c10d091e4acc49d92ab2562206a959c07b00fe49d421b910da21a1dba958d2b111714a2e94590db11f14ac62668515037a123c942896d0c7e05940c6804f0cc20434942896d0c7e1fac03b87c30f821d5c84184550d0a10cc16b84c3059e03f4957c2a7074600c2955c48f2556146a956c72f0e9d4aae942896d2553139449552a78f861982952c16511714a8e3be877f0eae1f1422a86170cc14a860c883cf037a0ff428e51bd851a46f294fc4ad12754a762ef868e885f17a42f380cd038e10bc29a529b8bd203320e3c1cd038e033294cc39d09794a5e24b8530a52b01ec03f84c7099e4a4e49d9275121d4a3e12685b8a51b01fc03c84c90996243c94688f8a50b4a3c94192850cf618a445c887725230934166528f80f601fc03c881b09ae133426c890f127623e493a87710e964a361da928b8652255a944c49b21dd4a1e03f807925014a1645c82e911c54a0e2e28876a503100c1d9527f8d160b3a93ed18f24f21dba93dc1bd060949e63e28660a4ef0fac21780cca4eb10dc256527385020b2c8b8527180c21cf48ad91310d9e002410e526f8996130a936c055041949ae3608736a4d30c2c8e4c349239201ca8e8c1af01da4742860c05f08f21ef48608134a4cf150c2db526589a60642931c27b05fa4682930c0470145497e0808136a4bb172c1e6525b897241fa363c26b03ca1b1a92cc0d5007e481a0b9c16f02e6042425e52578d6a01ca92ac473026947a62a491e8a4a709f4305829ea4a303ac8978181009e098c0518129249f1354926c63b0cf5492e26b867aa49344e40c4524789b2029218ec31d063618da8a0c07d04da4502922c07d04da090289ad1350439470e13191c2a4871e7c3b784a6a483179c347523f84f603ac1808298a2b309f4348421fa2b2087a8d0c0ef234148f61fa8352a4771d4c20752398b8616f291bc5f10d1d48d63839233802e42b2918c5c1245f177c2dd522d84fa182414e46d180ce1b42915c60f0cf548a6130867aa44f06ec17952258b8e19ea911c2e70199488613d81bb23a542de0dd90b6a43f17dc90ec5430b79486e28b840aa4330c1c1a352178bc2033290ac5c504cd484e2ea87290dfd48460078348a4170fe490550b7851242da8acd1590699483e2a1857ca41b17042de520b8d1a47fa904c03501a21b1a903c3af0115481626a8466a40718e433d520188f204d28ffc2890bed0c461888352a3fb008410351fb8ab60d4a8fcc2650cf547de35c8072a3eb18e415f51f3809642b28f8c56123df0c1c1a451d587d20d4a8e3c2ff0575470e1e080a4a36714f484851a787ee03328d1c5c30cf5467e346828905f11d9e3b386208d8f022418bc6c7047d0c5618b83150c6d45a602490aca2af1e0c28c5155824a135c0c651538442452e8ac83488e7301e439c50c580c2468a85cc0d322951f5e1ed91c68d33018c34c47d381b2102a3e8c3d7233d1f3e03f91c28f8f09c48d947bf80c645a23dec3dd22a91eee31c90b88f6f015486247b380d64752046c07901191ea613591568ce718e4339407380ba01ca0acc07b02b1086e030821a82b701ec0ad434b80c60d2a1a4c0630691022603c8088871f01fc1c7434780c60d1a1a7c063069d0d36031834c843f018410f422380c2088a10ec061043908860308220826b017c09a438d80fe0e321c8c07f0721022e03c808a8f4f100c1d8439380fe0e4a121c07d04851e9603391528f3f1f1c3dd47978f8e1e5a3b2c7c70ec91c7e3e3871e8dbf1f1c36f478b8f8e1e2a3a3c7d30e8d1a763df869c8de71efc37947858f9e469a34bc7cf0d2d1cae3e7879e8e331cac38c47058e561c12371c72b0dc51e0e3c287828ee71e143b947678f0a1d9a3aec7850eb91e663d987988e971ecc3a5478d8f661e32353c7d70d4d1e4e3eb87928e531ca43d4479d8e521e723a9c7290ea51cce39487328ef31de43d3479b8ef21e6a3bbc7a50eed1bbe3d286ee8d371f4434d472f8fa21cba310c7bd0c411a9e3db862080231a9c00846a38d460042350c6a100211a7634e80108d371a6c00846978d2e00428f5c19523d508960348224a23f195488f50df810a437a1d2c0870749029604080a4845301a4114422780d2089a115c069045509560428254a1270214849466d8c7219b2233c63b08cd04f6033813c8147020405140a181020282053c081014d04ee033813a8273019c09c446d8c7611b2234c63b08d1119631d846488d718ec235466f8c7219ba338c6390ce141fe041907e82e3020c0b8416f810605ba879c65521e508b6034822ca3db)) (q (ReplayFast.packedGroup 6 0x19ba9d2d0ad0032451a9d1c69904394e36318863503f5481e08380fd0315460e06a81a10946481c8c1938ca74313340c8539f94161224510539d83c24e6e139821ca733049408f939789ae11928fbd1f70ea14e562a185bea727032405c81daa72309fc12d85c105394e3e18983a4a71b03d40ad538b89720bda9c4d123228d4e1e251815aa70b067407b8134a707017c0d286d286430c8431b5381816602c4189805700614dfe1358222a6fb07442128534a6f7063493280fb05ed4de60e39114a6ef17ac3485375822e27f29b9c11710154dc676b8edd08ea3aca9b7c069044e009c066536d8f861e242a9536b8bca4da632b868ea6cf190432e51d5870647541c3536589361c8a9b1c61d0561445626985348c33164430c878d0aaa185430e865f222a0ac230cc7150f920ac430c865ea6c306b4962535f84020ac438a87170f1a1d742aa861b08a9113e30d844f0aad4d763d68602a6b719e49acc18d0316013c0525357873a0f329aac4e1094d477e00b91dea43b021c042921c8f5f1e2c3d75353842e400a9a8d31110c202040429214a26b44d4039534f8eaa1d8423e534d817e02f404380850c5619543299338a24b195c8924e83810e020c26684c09cfb4d3474183a91cf94d361d583ad1ed14d2e32a866ea69304cc7ae5347804e451a995c4d126554cd604380810b864cd2917c5c1245d4d1619493438c424d063ae8452a67f02040128015010604940c7533d8eba188299dc4d907954ce62de85bf0b8217da99bc5cd0d054ca62639328a657171c9955335883a0f2a999c5cd0d214cc63c68714a64b02040419324a65f1764996c7790da54cae043808108460f2a994c087010613dc26053278b2e197a992c4d3039e0632400c80106064552991c5930aa94c862489100a1fb194487e531f886a121c22a531d8e321d7a8aac081004a0054041915503114c6e22184c2a63319e40c65317810200540428027262b0834133526987b649a2989c26726230054013820c8f9b1f3432f522f810e021491748518b2a1644428530f8c8a4c3a355c6ab0fb54c3e15b86610f9b1ac43e6530d89c212a23cfc79f0fb54c2613c9308a617014c05241f783ee07e431b530983d2089a983c50b016a10c2982c5270a154c0e0778430a60301840f08696a5ff15941a652fd84e2069c36752fb809e4bda97cc51109e54bde070825901494bd63238682a5e703ac978c1ad01994bbe07592ed835e0332975c27704ae07ac12a52e9835a09ec18082f2a5cf3aa401d8efe8fab1f543e052e5886e12a2971c559211f423c32f52e1a58a033404182d2a5bf0eac1d48e66a5bb17fc96dc6ad0f914b6673781491cad4b5e8bb84a8a5ab16fc2e183a4a5a70aec33852d1806a0eac045470f8e521c3a967c05502494b362ba8226a597067407b8158a59309ec17952c784f60a62962c08505020332961c5c30b714b0607980f71cb14afe1e080a50b9210c295ec3e30aba0d2295dc1b1020204e295cc1b305960a0417952b584c60a8607080a485370a8405b829aa5670c140c1867aa56306148fc52a189b2027c0c8528587f24272941c96509ca1d5493dd0830d01365e16b927a92db488429c48f991f2120c272896505ae1d5c182877d037a146a4b3c53d0aa9259621a848308a9255e2b489498f261e1a47cc43511f124ee28d890f8f061f7a47cc48322e611543ac87da9037133c23241238252005c09144af90364a0c257487789a6480a257c8771292134c257487792ae4a8449d807f00f64a144b692ab0ee21d2c4b28877121e01e425784d91b2e23e24b2c5c10b86259494388f8895f12bc901896690ef12bc4b3863909ae21da950c4af12ce133431c8876a53f0a0417c529588861192949c5c10cf54a361fc85f6a23b038c218487790ee364e2e2867a91c7038c05248b98e960ed2425c4e10a351fae264844308cd12be25787c3250a25b48bd884b12ad12be25785c10eda01ec03f88b912924a5433d86270c761fac94948b9895e1704471876d250a25b403d807f255624ec43b867b00f601f440d88b9049a05946c948e38eda1d1c942896d00f601fc47144af8eda1d1c942896d00f601fc25792951292238e94692b0895f25943b6874711c601fc2578949223a243c94f846b06461e9c19d88f8a23b255c2c8874711c64a144b6863f091e4a1c32e88f90f9621dc2e1878312560c8c88e881a92571d5c3c485530c36114a257c9570e8e238c03f8079095e23e4495890f1b2f0ca41da492b8eda4a7c24b8466895f255c4b285910eda1e24471928512da01ec03f85c31b2e243c94f846b0646154c495853b0c3612bc49d839d0b7a16dc25e828309ea17da257c4eb095d365e3b6807b00fe49d449d92a10646365a950c92b090a10d43ab8452a517110c235511d813e4a826cbc41d21b5212e2ca884a91c7206c9418d9712764a2c4a4810d00f601fc26988e3039e19ec31d890f12ae49d421b92b30ede12043ac853908b2107419488f89b2f4a0c88e928b1292131c33d87eb9172131c3f5807700f601e4471881b10ee4ad40b28d97097e35f417382e509ea024c06652b7849a0b4a88ec10d250a25b431f84330886243c495848522394ad616b84c702ca0b3c954c6290cf54a8e0e78304a5174aa4487848f021a4a8c086928b2552243c24792b5256624ec03f80790a32) (q (ReplayFast.packedGroup 6 0x419c01c91790fc220a4422884900e6439419382190d6a1d8c34b8757022225928bcc963086a255411793a7113e19344b387870f121d843d6847b0aca17fa4b1c963109d42e69078838a0cf10d4229875b0eaa1e343b090e5113e20a444d822f12cd383e41a8e0b0cd6383c0348067003e004c7a08141024a3b8a707c06900ca387a705c8351e960ff40358065003e004c24d83810646383c09290b91c16419c034806722f23ad40a593d386063c8a8bcc14502820c0c875506780d2019400f8013024a019c6ee8def027e0c0c7014e0b906a126c03580651e960ff41c083231c1e42e431c93d320ce42e4118801f0026049403280211c1608346ed4e0ba2f204fc9b980c50182019400980210606382c7008505040e13349145179803e004c09280c50182019c03280211bae37ec6f693730a0a0c0c10384cd22f1419e033806520ce37f29e9c01f00260494033823320ce3afc9e7c30302963cba85cc841105220f49d38838a0cf007c009812520ce01a40328ef10282389a833d3b1003e004c0928065004208348338de9027e0c0c7065067828208bc7704e0f906a1204337863d0caa43fc9df90671c1e15848294e0f913e24344948435026642e241ac83527aa4f4c707801300424f3c10693ed06064f9a9f6c22f06064fb241ace0f1e960ff4035806510820e141bf85a30b42160c191884f108a2124201853d106a154c19d878f10721d749f4c11708b54f5670782bb27a94f4e70780c30166019472593d321fe19b49f485a3053d4fa603380651bf24ec403480651c46019c6fc80130042083470b82fd1c7e0acc100889aa7bb4f446f781471c054f460348067029205447914e0f9e960ff403580651c1e0e1433393ce9c1f19b49e88e0e9f83183433d49639142085c4b14fb3854a4f7246dc20111b5255644d821712a93d2e7d98f4b1f824fa29f6c06700ca4fae79d8e17028a3e529f4d0ff018602cc877829ea7cf01a403380651c464f667a481451f393ece9ec8fc100d2019c0328fb31c1e388c7a4814506063e729f0c06900ce01949f08def029e3ad29f0c06900ca05240a18ddca7bb14f44b3864f2265383e70780130042083403480670916225c4208945026608047994e0f80260084106806900ce019441e89230402383c0a48f329f673f047a590ff0cda3ecc9e8c5a127c24f5a907c90d042e222287fc0c501824f427d9d3d91e963f0406280c100ca3ecc87f8e469f674f647e0920f00ce3ddc18181451f65483e9ec8f4b018a030487fd0ff0a153d2e7e0806900ce004c010920f27b63d2c7bd9015276208bc1068fea9e9701a403393dd1e963f0490793e127cb19549f1c5a10cd94f8624593df912e251c10b8840a7bb3f04907814927b701ac03380651c9637ec23a8e44a41f3f049ed806b00d220f44478217125219542d0920ea7b7019c0348065202a38940a48f4aa7b33f049e753d79252223c10b883ca7a7031406093d2a79f03140608067279e4f540a493d31eb94f5606280c1209a4f4e33893d18ca6142a9e7c0c50182019433886530a1638e29e6ce37028e37c29e4d3c32792377c0338065279704fc6f853c980ce4f0c0328e04a7874f0c0a2814b1d6d4f0e76381411e4949ee11186d90269418e00f80130249406e0a28faaa023019c0328dfb24f6382a7e0cfc1018a0304059849b0a164f0c808906320364f1618181daa0c70304062850b003e004c092806700ca418c6fd927b827e379a831c067278a052c75e501b80ce019470593c51e59404680d849b01823f04062850b20ce4f0c035934b24f640443059062a78f38e47ae81411df949ee06080c50a16019c9e3501b81823f04062850b2786019c80d927b26964f1e44f9349125149ee7e080c1018a142c9e1901b0936419c0328067278e37ec7c082330cd203047e080c50a164f0c24d8481107a210441c93a724f54f1e3348fc10182031428593c32036126c2408065003e004c9e2927b024a04cc6f3811711f94f168338141003e004c9d8812520e708cc78e506780d2019c032801f002638947a58141024a3bba80dc0c5018601ac034855b0bee40368319019201a157480d5063a0c6419c2af9068a0c715842b29072a02301ac034906d20c6158480853c38cd60dd482353c1a076159482a527b80d601a444b888f114a227c324857f0a32173493d877aa77f01ac81d53bd8d0a455e8ab87dea77713340b2818aa7574eac872501f80d601a42f2857e9f83407c335848109363f029dcc25705313f067e082bb21ff194c06280c121fe0bf4282869290e7080443953b7822e22ba9dac4cd0cf543ae03480651d9a3b141198dd89f8301ac032838106463f0441e883910524ec43288435217311f487584529f834eb4034806521724ed470acfc1046638529dac06900ca08c411a8e20a17301a40328e49202608bc7f4501f8ca618e406280c3018202cc035806900ce019402d866f0b460dbc1ba902f208e3d6481b8ffd1c6a14149d8822f00723f4414e825f04ae0984751901f0cf601e413584cd096212cc0ea90411f1e3e9c1d683db21714ece035806700ca3d5c71881451f494ec641e813310514ebe1178e48a75b004c010820ca7571d843bd53a7886a4ea487590e4a1ff18e406280c301664e9c14e93030b9643fa9d3c60b0c224e9a9d4c11712c94e9e87c865305fa) (ReplayFast.packedGroup 6 0x1584842544d84ee0a7aa22c7c30cb9510e77c8ec70a2a3bf2a0fc375283d50fe2d98694a83f0d742bd541b85820c12a09c6530d2507660d481d8a81b1084a00c33d079d4fd67648f150a2a3c629f8c2bd1b794dee269937aa283067c8a05245833e49124abc58512ad4e961f0940ca6db161c9b653158cea4c529c5c64727e14d4e2c79352a5fb018497e52838c924a0a983c3eb260d4be61eb92f8a183069486042e384da0b8a3ebc0d90fad4e1e31982cea6b701849fa535784f24e9299ac1a1270d4c162659356a4ab069492a52bf81c64afa97fc3e325fd4bce13d92f2a59b06bc982519d81de467201dc03b01114ab6136823e8fa3036c3e847cf87b61f3a3dfc26f0f7d1ef603187bc8f1713343c552878992510a0f9c1f30451465e02c9196a4b706d4a0d5235836a50028e1c0e1255937ee26c8dfaa18f09f4863519f89a24cd2849c58512cd257614392cc90ff06ec8cf487981c6470a438c0e724690236068808c90df06d49c5456d8ada504a42fc1b524b5216e13f9092889f113c2e085c510f11fd62b293a28f170594260478187f21d2614180cc8957100c28c444f8e9217144ae84db0cf201ec03f87f510be4a1c3a2874b21061dac3c084ab10de0594227886b0886130c2d682d110b60b5c174910b10fd113e3c5943f074e113c9ad88710806124428c535b8cf2073c29c818d01c64d6a943c78b0b8a50fc03f8079076a4a1c194886aa50f01fc03c943f07660ff41da8323250e21c42e2867900f601f424b853908da206c0d7912f0886507c74585ad1d111d263a4895d8b8a218a3a4d43f12ba21c494387490e8a1f143b587f5289a1714a29944f05d2511434954538cf2059425f84c128a318d42d682d2a89f01ec03f887f255621baa26c5c510bd512631782cc92bb19e44ae8533039e1fd62e287f492bb125ca24844f12b9512ea1e86af21012576240849d12ba2494321911b28791e2e2e28874889f1204a1f807f00f20ca41da87490f161d6422d8453055e113aa24c5c510d521c62e28870a88f125c29c54458c7a195c32984af10f6162c32f5115839e4452a21c165284551060f49146a87f17142e18866a87b045c98f532384024c8aa1dc62d0cd950e613c822aa86f08e44b387890e0150d60158017041950ce319857ca5ab4b542dc54318c064b6c331434b860e0d2a9d1c95527454dfe0f2937ea85f133c233542d81de03ac29b542b81ce0a7a3d7c7af0bfd4e2e084938aa853145c207542783c209c410d526181ba4982a12c995133e0ca44cb519784ae465aa11c443097d421631f90850d01508616982faa83f05dc83f541d808a1544198541b87e212ec284541992e608044cf541781d6074c0ed8299053e505626991788f2f173c34187db0e3e1e5c15a861d0ad1255e29e89670b9e255aa09c62b0c4a18c4a08d12304514ab612c805301410cbe1d7803f01aa0f5418392ad24321cdc8ad872f0ea20cbc248840aa55b0ebc01f80d5090e122c19792ad0815503e243848b091a33baa06c07b00c611c40d086a52431502e18383d5075e00fc92c87390d8604c48ad8346a6db190429e936d0cbd5026a048907091223f2a04c48f090a247a9cdc5652735491e0598013248e0282379c4d90321081636186f304091ace3598680a80f1494a02c4a10a09500e2ee857aa80312ec0b853ff818602cc14e53fd8566223a9fdc67b0c1a0a729fcc4cb07954fde3608088a3fb004c8fe53f580fa079434d51838086460a912c4d124494fce3e48662a7e3173c2b353ef8c8619829eac6af08a54f2618191a0a41f11e448f51c983ca43128b0c26b22c146163ea917aa2f3172433d51118ca619b2833c0c3203f02cc14f4f4b803e004c31d81249e6308bc7e8457f8e821bda2bdc57f0c5615ea793cf55028a3e8a707c63f0d01382e1ce85b69bf7172c04f83ce92c70bfc0ed48c78cae407a41ac4c90cf51f8e09f851a8d2f1f2c0de87830a35044641a86970cd6044406080b3003e004c0ed83270fc3126c0924697906a126c3f087e30d2e05040a280c1022202cc0ed883509023d2c1fe806b00ca007c00983810646231c4b1812521d620e24b1c4352222115a463c01f0026049487588408fc71a5c3f08141028a20d42408f4b07fa01ac032891f09360e0447e83230a36440c22d47e18d2e030408880b303b620d42408f4b07fa01ac03287e10fc6052c24d8381118e0c8c4668651086a4d3c22b47e381b20314060806b00d2019c7968f2f1e523c8c285823307aa158434c89550fc608724aac00f000647223f0cf4b0d2e036406081110166076c41a80c500d601a403387e11e5a3cbc7948f230a1608cc1ea85610d3208843f1c27304e23cc43468f268fc301a4033801f0026052c24d81251d7e3ad4119882e8d2f030408880b303b620d406280c300d2019c032801f00261a5c6fe8dfb1bde141424d8125105e375c11893731bda13348c281908d2f044434b813311991a5e0888882880f194c337440189b24892196c53d0aa50c9e03380652791044641a849b1c16383c0888f4b106a19ac2d185a106de4f5c85c896327be101c200869712aa1f843f1889f042a0844033806500b637c47178131025a0cb4193913e8fc3019c03281331be11a5e0338065276237c2088cf4b1c16383c41a85830902016c06c85a30b424f5c85c843527be)))) (q (q (ReplayFast.packedGroup 6 0x191c5f755d399a213ac66e55d189ca1384559431585560c52ae7c057024957362e29202ab1718fcac5525d89b24972ae5c4cd097957261528b80ab8f22cc27288b0ab8b2f7c5ee858d14c1570e07d818cab832b4c10b8d52ab7f112c25f55bd84fa0a7aa29d4531c1d56ee2e29094a4470b9491155b982ba0b42adbc5c52b6b134c33d55adab5a31aaad8c4932b6156be24995aeab67004c011806500d60d041bf55b1891a317aad7c48d199d56b62438c78ab57165452855a98926123459b42ad855a1162ad3cb43090e2d42ad2c385292e42b2ad1c1650985568605b80b505f1567e298853909f6071aacec4290709438e27590e2ab3710dc21a8d0aab33107488a5597886a2acaacac27b05f1564e2ca8a8eab2310dc21a8c6ea1c710ec871558f857619baac6c64922ea1a02ac5c6490c962f329f1c65527c54c6e21d931aa7c712749f152d78c9213ac21d92d70d01562605c850cab0f12743365585a266424aac1c2f12b03057416745e985de17a4348557f89f61a529a2c435268910be269842f0d1d55f60e794f4aaf710dc21d8cd8a9e30bbca7882ccaaf3109420980ccaaef135c23347e38fc64202abac165059d51be275946ea2eb45d423e55738ea61bc2a37c7c30f821db4841946f09511f8e3e187c10f961d5c3b087830fc549f6321927d219955c60de941aa4fb055c93e47d58c7e1f529f9d3f30aa955be21a92a6a4f345cc93c87daaa931224aa4556d8b2a2952ab5c389094d52c62e394b0a2ef13849869177221555a68c3840aaacf17949b592210c254fce3c693f2aacb531c3e155638b0e165456752a78c8a4a9a9eac32927a94c6e328931aaac319542ce866ea63704cc98d46218ca20a94310531ba63612a2aafc22f02a95576a0994c10a09556e15d8406aab3055c0c555538922554a9afc59326bd24ee49d8684aaaf120ca4d54e389b2538aaaac6170951539e27084e51a15478e27091e28ad3085c2b454c1a1f20fe4a09531ba98211f28d8c3f10a09104620891b0a34f01ac8d3518f89ae059498d4fb188761374a73918e9e273ec478955538652462caa8d47b0ab13ec67ba813f1f6122e645c8770aa9f062c0c6954d809e04929a7c435269d552e05c850aa10f421c33055498c8649f21d9c5150765551e2e684db295d55162828694aa87041409d53aba7561462aa0c6570d2154fe0648430aa7b530483b47e3a63e1f8c23e5431892a50c2a56c77d0fb252b2957d2af094d50c62018597286154ee00c802b024954e63b78759231552b632484e5295954de272946c8f6b1e0c3da553589b60b5ca095533aa3a54c6029818eaa5f10ec26e90e4a53f0b4c94f82ceaa5b0b5c97a47ab8f261eaaa95c64b0d0154a626d8518aa4f17343475321822e4c82a92c2a5056d056607a8158aa0f129ca8384acaa471d2c3ad55218a32547e26d94ec82b3056437486a0a1ab4354330551d8316063c06f80a4a61b10dc986551b854e0b323cbc64b0f2d54661f8850aaa2f020c00e9508a0d741ac7dc851520dd5456a7f82ccaa2713949d355118c7e19143208bf0aa1f0fc41f994aeaa0f055ca83550d80ca01ac05980c508620e02a79d4f3059e06b40c5550b84ee038414e5509859e0b4404294feaa0f136ca4f5505810602141685503816202ec0ed9154aa0302e428254ff854e0aa401854fd8cc253ee3228643172153e606580b90539527ea4f94eca9ef0ba418254f585d2506aa79c18b031e037c0ed54f185061a42a77c50507f21a42a76c2e90d251176316845d0cd953ae96e917aa9d3055c25654e78ede1d9487254c18eca1dbaa1fd43f298153960868618a9c7171c901548b89c2522aa70c2011495537e1008a52a9bb13ac2708d16a9b7171c92754d989d63442a6bc63305995356264844300b20154235546fa8de445aa69c2011b414d069a0878ea9a310d4686511989b24462a67c17f04cd523ea47865ca99b1de439e54cba28e1602a64c11708a952b634094ad0a314a9e15287b9254d531e194892aa98b168c85440a181be0282a61c6230c4a15da9abc0e726ad53061749448a94b52943c754bf84022952a5ec4e50d0152ee0b582f1097e52e63168692a2df14f4320916ea96f0a9432786a6a96b080452254b3884614d2a58c41f0b3e184a883c41f220d52be329868ea95b0ff4a55c5cd0c250c8618f8320a95310a430954a7886611529b3c48f0652161ca2f9366a94b1d7422d54a38c8631eaa50c20112cd527e31790cca93b35342418d1ea9370ca486854998c6a0b3aa4bc37d009a0e12a4ac4cd02ca515c25f5449a8921a4aa49c437086a341aa48c2cd036605c2a47c7c30eda41daa46c0c905f1434e28d90d30cb9522e2728d06a4f318fc93c548981f6047a9bdc1cf26f54abe3b692aea90f0a94158517f822e45faa42c2c51b41520e016801b024952063b987df0d0151fe1b78530a8fb1164a3dc75d0f1d51e632b8580a8a7514c3ed54778c3e1152a1fc2e9287d51d62c885fea8e71f0c32f54718f86198aa37c2d702ae0b3aa36c6470b9e1a02a35c0ef053d51a632a8576a8cf13842728ccea8cb10dc9aa546389d6344aa30c2cf05ae4612a2fc92b0f85476e2ca91daa8bb006c106545b836607140c65459818e076a3eac7d50cc1515e313867aa8ab01641e754538f8a45ea97ac5cf25e9513e0d480cca10b) (ReplayFast.packedGroup 6 0x208c26b9409120649f447e48238b5619ea3e6c0b300d6019424786610f861f2c3ab876d0f064b9428c891b07fa43441918381049a48b225ad49f061a1ec41dc863d0c5a248c95284c9099612d4a0486610f861f2c3ab87830a32202c40780130166028c8688809075e0ea4757430d8f620ee418688230f99248e31687e9a87e12f23f2c7e90fca113c41a483f8c7a01ac0328481107e0e0c2c1883d124608048d9483f86464db449148239046203c09987f89047136c411883f111e1374449483f89b618f441186230266246c8bf88b111fa0ba4a2484d70cf616ac34a48238c5a4a94458813311011f363e687b109ca230c3d884e524ae136c3168822861b136c3d8862d061a495c41f84e5121b230c411d2a5104520fe18687cd9262495c26d862d101e4a94ae34477a54a203a186c3b90c7a195c186888f12520a9441e93d70b1e1f3415c430d8cae19f426d87b1077218f424484e709ba138c41f889f12720a949f7930f0f821c6c15c830d086a11dc73f890c861b09c43b0847f0d4e0c341a4873b0e4a0b7a41fc7b109ba0ee424484db0c7a20fc33087c10e361d8423f8f4f054a0ae42b192a69e9f224c3168881254a1fe241fc7b109ba195c26d806b00d2019c21a84771e8a20fc73f90b8907f01ac03380691e8a224c10b883e9cff188c31684c9097a19ec2e0806b00ce01946fb80691e8a03140598013073a16b42e284311e9e02947b88e7f01b200d4363447b886a11ea842c1450a35252e2b29084922b019c1598f5c8773252c1dc88a3125e581c48a8067003e004c092849f02660efe08b8eba877318b43d880c10166008c00f80130222194c87f91210cca19a492b8125064e075426695cb24060ee41df834087731704035806507020ee4a8652578f62577c27284e11235448632989470caa01a400f8013224223f49eb81250922045c776512180d2019c27290072b6225ac4a8d12110ad252e3d8806b00d2019c4a881110ca619544a3849b24ae1394803896b10ae085c4a58f48a4af188c4988929107a4f5c270891b099219ec2e085c5124624b44398956a00f01ac03484e508f211cc4b58857042e402a4a8c06900ce24bc160900712a23d02803c2c110a6019c03280130042401c6f8822f241f083479a5007925e254609988a2929b25c4272892e928f223c27288a4928b0b04193491f8b2251d496d865e920f050409f8e0c9167387c2b28e30908300dc98092568f631ec4420489780ce01944a38ebe8f63225c3d888b3129a247c088806b00d2019c0998907223e4a249ef8945129711c47a249078f6222cc4a6891f112e04cc2d1806900ce019400f8013120e049408b8ebf1d6a251e1198dd6928b22cc4a6806900ce19549ef8f410cd23d22459c9451166251c46bc53d0c82476a459c7b100d601a42cf94028f631ec44a588b3129a165c80385cd0bd653ac4a848b38f62252c03580670026008408885a1128a08342c982011e7e483c7f147b1a00e031406185f70f62253408884db282622cc17488d68f63401c4a3864112964c9c3e4858d0b9a1ec2803c94b200e25344a2811109b652bc4a89635128e4f7c1008956ac6b01ac03485a10af5401e833894b00d2196c2cb9635128e58dc4a893df2c7622cc17485a5200d58ee06280c105ae1a44aa286950c4618ac9ff85c50cf612c42db56378b9e58dab1cd28f049a535ab1bc59729d558d62a180c3016622cc14e928f8b8a4a3ab03d409122a120c4a646fd83c21bf4a1349578c8e255a171c19f05c556fe2e09606a4bb027c92e55a3899a568a982c5c3260900ee069803aa8171334adf529589924a521e4c05f28150b8613a82e0878f0f2433c83c680830104183855108a20cca8a5c56522964e6ab19c29105160332b0ec4c72c3958c63c48558ac5f125c299562da2b60d22b15c5cd0bf958a627e8534ac4f03b48b6529b8bce4a6ab12d6210d221a4c182962384fa4bbab10c2ed05d60332b0fc2eb22b1587627b8534ac3713848854e379eb638dc0a08efaac3316e442d8580879b020404383ccac2f020c04384c2aa2f02ec05e82f92a2d037606e80a4ac2b073c9325613886e1162a79d4ff29e55846221844705ed53ce26b94f30061583e05b9458ac1b06a417b4d318322063407d92ce9a1b53746868d30ac1706b40c456099fea08bc716553980620584a845465aa725192650c49519414f2e2f185b8a7874f0c70293cb1bbd581e2ee85b8ac0b19fc7e55603810602141695023a04640c433f90348627021c189560183760b3aadfc1632b7d57fe28584c0abf3032cafc55fd84ee09f42dc55fb84ee095289dc0c7227557e605c8298abef06cc17b4313862600c2af9d5f31d9237940a28ebaabeb2a9c10b8ceaabe738246fc814b1e55382609f81411c110c7e18f83a4abab1a1488595d4ab1302d4ac455f1850a089aaf7d51909855346abd94d119c957b60af84bea9e7046c0b094f2abd7310c2728c30abd3041431b55e3abc6411a837cb6716be13745a95059a0e2416433f906ea10f18fc84346b38c7e1acaaf3c61708a534362728d0caba7519cae955e59ffe3f4c1178e36abc7412c33f9026abc30aec85455df92a2250c26e8930ab6324642418930a0cb41942b09014ab5b56c4ad655dd9f5a38ec0a28f5eabb7135c83c80310236119aaecc4db28a5575e04f933aabab)) (q (ReplayFast.packedGroup 6 0xc3424f81330902194402d87b1018a0304840930f0f861f043e582d70e261c6c3b086e10f061a4c15c84db0a0a439425084c9088610fc21e869708c2146c0de89448d2f18ec226846b021a054c0aa82b10fca0704117884088ef11dc26d81110182031428287b11146122c84087c30f961d5c3c193a9111218ec26487cd0cf511de186805b110653b444043b980d6019c79584791f5d0c3602d830d077211dc34b919307711a5e24087b127de1f04841865b018a0304285806710061a5c24f81331eba495c221890c900712043d880c50182142c452806b00d21394359903b200217344a5889f0a86160234bc06909ca21748b9447787720c342408697021a233449880c50182142c88787c30f8222c43ab908310da11dc92b86b30b9a0a4c496946d12521ff62a1928e88ef203c458928708ee529c47e4697861a0ee449880c50182142c3fe87b10902208c34b910e8ffb196c06280c10a16495c401849e87730c341dc892f0ffa1f8600f80130fc11ff61dc892f061a1ff408b849b11f91ff61dc892f00b601a43fe8ee30cde16849eb47fd87720314060850b061a24bc08892570ffa19ac41e80c101660aec44781d505fe11dc25a88b0911f04443d880c500ca004c8758515028a378c40784cd24064afc0c847fd877224bc186806900ce3ad475b866b112e20f21dcc3b9061a016c3d8806b00d2019c3fe8651054a04cc447811109ca126c48c8435022e4ea475b8eb91d6a1d5433586a70a76158c2be896a911f1ff409980c50182142c3d88067129a0b047ae47fd8ffa228a411c0672022208c76581451d79208e0a0814b1e591ff63d8894702210ee618687b1003e004c09283b9093625321dcc0c50182142c08882c107711f8e32486ab22e50ee6033934911450c3602d87b100ce019418683b90fc61ff42458e368ffb19c449747e380ce019424a8e3687730c3406280c10a161ec4035806707721ff43f1882307721ff488787c30eae0c3406280c10a16223c92b87eb11fa045c22a843308ed223e03380651ef6392c0a08f188ffb1ff4411c7b11046122c41187b1061a24bc08892570fd6124447e482387720c3406280c10a16019c0328823125e044492b87eb11fa045c75d95f3018202cc03481db022e0bfc78193fd1dd9208e3d8806b00ce1f8e27293db1ef6050478643b9861a016c49887b100ce019424595f3037a0ee44b893ef0f861f2c3ab8783275224643f592570a350ee649887b1022219b44a385a10fc50c3606280c10a16007c00983b91262418c186811f104625c40889257250e230a411c931018a030428587b100ce4fbc46187cb250e1e0c92b93db210a3dea40ec47308e2144c79444b582ca52621dcc01f0026049406280c10a161ec41dc92570222207449784b51045217648a9000896b223c24a84b4904712543ea481d8772495c06280c10a164f6c3d880b300ce20742458f7b028a4f147db481d80d6019c7ae904d08ea40ea1dcc0c50182142c1dc880327b6044422184c9097e1ec4033885d103a0c340bb88231ef521769ed84890886132425f80671ef6007c009811f02ee208e0a28fb69007110c23b43b988860314060850b0f62139423b405b8f62016c24a83b8861b122c3d8405b80b60c3425947e78c5e18b40b2927f25491f8e272896b00d2019c803895089671ec447581110ca623bc27288cc861b016c466805b061a136c3d8862d09ba234c40192a5114d0c3602d830d0cfa02cc06081db0cb6031403380650a160afc15a430d80b62334259805b11de1ec402d80b30182076c31e865b0cc21f043b0871b0f861c4c15f862f00ce019400f801327660c9c086811f061a1a1c34587e32aea22023f1c2a5026643941588f61057237c421e822f0dd70f8c0f0914a8967016c05980c103b6196c0628505057e0c360338065056b3d7480d8e3880b71ec41dc830d056a12cc02d8931128610ec84087c10ec24394452405b904612cc06280c1056a142c18687b10772196c31e805b0dd61f9c33087d50d661f2c13a87830a3614640df81c107b21b5439f86590ab60d3416093be8dd7196c31e90810faa1acc3e082750ec21f8c87186ea8fc7019c3f188928dd742043e087610876552423e812d0dd520fe1c485b690470ee43fec4950f6112ce3d883b9092a031406082b50a1618b4259890c896b01a4033901505663dea259c3b90cb60ad432c84b3061a1f543fe82d709691ff61dc865b056a0314060850b061a019c44088b10fc70b049a444b5818a030415a850b0c5a132425e862f00d601a400f8013059a4a9408f846b08ce0dbc2d9857a8967031406082b50a160c343d883b90c5a12cc45792a5101512ce31684b308ef11dc45844b38c7a10d43f142b5861a0ee4311862f0f6203140608823056a141425a883f096643343fe44b3896619ea41fc5c50b824ffa3e6c8590b96172444384ab114112d631184cd0cf618f433087cb0f0618bc31684b52b4621742e585c9115612ac45d44b5897643343e642b587721ec4411830d096a0ad23e6c5c510b90ad631e86570cc21f2c3c187c10f9a0b5c344851b11021c6c15282b5056e22dc0a2806b00ca39142b28e528f9b18f43e648238cae1ec4244883f12511f3632d86610f961e0cab8851a896b0c341dc863d0c4618bc3d880c1003e527c174944902ae1a5425a81710f9a) (q (ReplayFast.packedGroup 6 0x28c4100898c9b4b53845b04da3a28a2ad26bfc25f041135ce31c814d1ae60b046ce4d73a76e35cc2498495029e05340868da51afe368c9ef91390c72073ca0882c51b8236041bc83671b4f36ec1978db89b4718ec6748201154d35fe0728d7f1b4536960a78639058235da6b9c14f029a050c08693c52812045ca0e8d731b4a0c0ca014da3a15a47640268da29ae719dc6b981909b4b18ec31c8cf7155e08046bf83031aed35fe89c91d91afe36ac1bc83671b4e0cbc6d2541d8c720b146c78d9d12d635daa04c10d0c7218eca049411058a11446ce8d77155e33dc8ec94d2a78b045c9e254118c7250241629402a813073cb0a8d73a27235caa01cdc11b6e0dcc6bb4915855e24529ffc1cf0a6544ce8998552a7bf18ec9ef849313ed4ff639a872ca14342843e653cb8c4a19d49e553df8c7228429edc49519d54f3631c82bf1b6d4f1631c863b14054efe08b8a02a76f045c31c863b19b218ec669859515454e4633b8627017e585c28253498b8a4d1e2a185b88ad3193c2b4530f8b82177c92b8612a5cb400c7af82b320554b6e2a185eb0b714afe0dd8504a49718ec92552a7925651128a4d12322914a5e07281d4a4ff0fe4b11478b873a1e2a93ec3f907e2499a93cc1b52c0149c632b85eb0af1070e28a81c2906b18ec41a5257a95e488487c4e0f89c2383a86bc64309ba435a8bac64922ea1a12929c4c709a605c244bc4d7112d037602380dca49b2c341008a3ea46b015c232520f8c8a4c9a900c5c5049a0b441668633020e48d42de51b38a8656fa07fc0fb01fe12fa8d2c4d708d545ce2c285cf0c8e43628a9c5dd24cd453e18391218ac209c48a947f587c61fd288ec30324a543fe0688072a1d7066406d86d4a1c71384841876b2aaa1a02868d6210d25421626a846ca103126433650259cce397c7348df387c60784183914a9ac72b7c6b18adb15ca16145704adf9be62b7c56c858b15ad3c761008af695bf161c2c88ade9be7163c2ca85971ab9358e6f98d630b1a357a6f9c5890b2635a26f2d34701992cc65988de508c23c7483182fd01a62cc46f284611e3a133c0de863b0cf6420421e803d0a72143c1b5902501121b1437781c30332065c6f95025828a4092840c2610411418e9e68151028a3d6a812c1511efa3d6c11a82fd00e63d9435d819920c510f681281510879418e37781c2a04b385c0a38deca03700ac08f5011899e4932127c5ef049e16e278ec4cf1bca11840de853301f2466a6f2cb31037a133c6f2814d092e14e42998f1d2be5401e3a9840a9f5f06cc16581729bcb06f42678de5288d3dc61f8938e9bcb2cc40de8de5099e58bc0a285251e3a054475d4de5837a3d3c2928f1d1bc93d3e267962e9bcb37946ebc1471bad3c7626785250372119c22381389e1f3c7423c8f0e9e5b12840b841f783ee437a765d3910cf53abe119856127453a2613887849d0f06d40b74e7f837204f2729c07d00f63a2218ac02f005a0c52722c13f1cc52cc60de84cf1661378e1b685389b973fe4159902496630db41b8853892e3171443b496b81ca06ac0ed49639366260c10b8a2284ff07c413f914692a303e48c08138820b50441158105018e04e24a6c279053d252e0d5818a928f0124092479d81ca076a18cc3ef06320d4a2cdc55f273a1bfc3ce859a801749c41a4800b001e43124a2c2351bb9250e13e91af213924e6a6685d492630e74937492d898e13dc25f492981f204ea491c2870455246e0db813c92331d5ca1e49158c8246ca486c4dd0a3523be4778a4292070f4c20648ef91de2ccc2ca8b2c91df2c9c5218aed12062c942c188ef1656243459a86532b1e4e9ca8f8b02921b23bc59589032a262c92477c5832b0e195447749039486240c598858d223e2cba481c49b21e623be59785891659234e2449278919b133c21492968f3f1e7c34248c3899a480a45dc3f1074922de5a1849116c922c624a8493167522bead495a69157170c90148a78b9e1ebc4b348a589aa0f3a44fc5430af1225e83c84648fbb1e643ee4893a5ea4594849431380b20c4a447c3bb223922063be87d90a3217ec34047a789061e9ca9190d090db019ca848101006121762b2855f207921063c487570ab20abc22c46ab8c961aac88548238b864252076c1a9010603b48a7481d80ba4692405c3a92839200e1a9802f04511f961f092188fc30f5423a92188f9b0f6c185834683f309540fc85b68e43040491a4697834a480223bce871b9608cc73c43b98bbe16e2186c4c92845016e1dc88cd0e421ec41dc8477125e1254186805b018a0304059806700ca1a5c71b8327093e075431d84d70cf622c4a7682e90a0a1a4422185a92b451c8623b82c08d2f0ee400f8013023e04947a584d70cf61714436447787720c3402d811109b62334a7688b0887b051479d43b9861a016c3d8806b00ce11dc21e86970222444485384db0d261c8440e872102221ec41dc85150266019c9318f768e43030405989628d2f1ec423b848b026610f403382c11eb510f623b830d087a04cc02d811109b61a4c16b87b109ba194415282b70e3a1c843ab86e1275212043f0849b12061a5c0a9880b037a4eec457469780b6044426d80c101664dcc9db94ed03b64eea21ec477026610f434b806900ce019416088531be208bc7a046978266019c00980210582483a21ec477054a) (ReplayFast.packedGroup 6 0x1ec07b8479068e1cdc397869b1016078c3cdce6b0b6639822ccd54d1cde0dc473383071cea157495e85fb0e7a475c3cd94d30b32196c8ca8e62aa9b160c1a183fd09020df402690ae8e1f0dec73945d584de08fc38785d4a39301f48e454298aca0f8c8ad86f90692003c9cd5213835e39c289ad1351cc2484c8b0513587ea06ec03292c501ca396c0cb94289b2b0d8473440018abe365400080092269521603f83d30d9550a695d8e56a6b735ec33d406f87c615940f2807d04e601848a583490e6e456c03794270d9d01be06b806f1cb64d6c0788136a84f064c09e487190e239cc875c23123ae3972438c3671cd20dcc733807d04e601842b283e3060e449c72d88711cca0de41a490eb1cd94c5600e85fb1cda09ec3d952ad8926125467451f79f5238140a48f24a3eb41ec5f54eb18292053c0a88eb08daf4ab436b9384916f22c445b4f27822e265a788c4cd2bd93c1e26c83c49b673c9c71749eba5be3c1a20ac4151e220eb47364415875e0ea4735410181b247dc481408d85260234ab889eb0cee18e414985c9057a367408093f106e20dec9ab91d906ee44e49898741279a55546d68dbb079e154411883af153504061498639057a27ac6ce91271b1e04046c480651ae611d42398db91b7e06bc1fa8414820304046d949eb811a040431d82932ae2251c4f54dc5860e4af24f5c2930c720af46c4808d2ae204042e4813f1b1e27ac0a693f093d706f433b919b23ea0ddc89c8371279a36fc29a8d811b7606441e783af0a2a27aa6d9c63b128d36be1ea9428811b18e414982c50119049e27d9240811b0234080863b052636bc09395b1026e1d3a093c181024d36be04681010c760a4c6ce954d029656c2046cdaf01b2172404680370c720a4c162874101121b0c35c8073046a08bc6e08dad1b63167cac34daf811a00dc31c8293058a1d046dd80d10c22370411a90ff27ee1ada3a7c1411b1d0236a138293011a1d02384c059068102363849427290a095c98a93111b62040414a828d052617e46d7808d075e4f32046c0d90c7218ec04686c9058a4b3c3a74daf81b218e431d805906820e9c04686c9058a573c3a7d5b10ea605042068d8f07a21b42384d42705261c243a0c6392b1d1c26a42803504ae18942e491b30b724c24304860b1b5e37146d981e504d608cc11f870921fd049e0278126871f1d3c3a0838eab1f0af46c0548585264c4aa13c29304be4c4e31c94849b630a4c9898db092070ea4481531382020a4c31c94850c76052c96795b09b6318e41628d9c9b2b09cc11986ca882b0a542e491bd237e020498941018c720a4c16281012b1e005c00f8025052a36548de8db101b2035c0688dbb1b3a360420a8181014536c600f80251b2a46f408080f91b1e563ca1a8da1006e0a541498db1247705146ce4db187a217e492881db1b02143c20d80891b7648ec3644d95ab1e50d46d08037020203e46c7801f004a00ac31d828d019205140918d9d25e606046da8d81228e03440448dad0d8608bc15986f9284d0406ac782930c720b14ad895a71b7a571c6dd80d900ba03c400f80250cee188c14a828d0282052c6c78d9d02021b440d58d9507a24e4c0e98527085e063c12c8db105f245046da55c7852618e416281410296363c6ce95bf8356459a9f8c63927e156c631c82c51b11569eac782930c720b140a78d88ab1f005c14a8293215a55c2ac3c22d2612099aab8c639058a35daaaac639057a370298ac02f00364c52a86c4dd17b14c3e32a889f8bba227a886cf911fae400c1178e3a9f233e4411982311c213e467df82351c3d3876a1c827f2365256e16981b3059923a608b89fe91bf08c41198e1c917b20c4428cf9104663802418c2350462380a416c437221a129a40cc5c12bf912c62e09202877b0ef42588f7082231704888922f0bbe4c3ca57861309b6149408847f7817a02c414f47f3810e0214906451d8806147222ac435090a115200ec01d0fe60204041881903121fda40cc7f3004a00544164807892e473a3fbc80705261fda00ec01d10a216443f99155103120b68aa811e8fe720b43f988e9003a165c418482d8fe6214441681cf003a164440c485190a2256a416c7f311be22f400e85971059237e05d80b12a1a076a3f9c0bb01621fcc0ed829310c20214b01950505d218cc8d993388fe71fcc418801d0b2a237aa91c497285d1fce0e7801d0fe6165440c485190a2007242ad60310c1007600e8854aa1b0c04a825433883e171c309496f817e02ec04380832bfd00764b780bf00520d4c00e8029002a020c2c194332696200417e9508a867160c32a958ea72b171490e534d810e02149ca521fa43e16ea6f2c1411de525be42a8de512de0aea6f2c583269a19ba4b7d351003a02ec05f80b1017a160c6f280850106541417494210c6650cc99c485590aa02144af85890b2625a48d9896ea86718bca1954d39cba154473354cd8a16131c26154a78dda1d0c1c95339817e02f40438085267143ae39f90eaa93f160c33753dfaa0a4f7a8e2c7bd238a4cd2155c02f005a0aaaa4cc5c924053a1e016844924de3a1c25e544784b209ec16981b301990e562e5828b2c6655e41ca90b4a8470934a0ec2672823038405154098cf2184aa01c3970b6d4f7e1498860a78b18a40138085002a0204b01931510c14ede8db8578a28b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c8ad81b91ce20324063909f0bf23654737847125f21c3e1a692ff0cfa156c2fb8e748697002c73683d500ea397c0308193069639bc3e38e5b01b61c3c23c8e71037606d47328e5904e201ec367915b028a43ae6e48d9586f60dc473991f11ccd1c3e0058e6d0f8e396c06d83d500ea397c03081931b2a39940d98e5900f61c3c8d4870f001639b43e38e5b1b2a39940dd8e710a2a0f5406d81451b920d2c73780751cbe09cc1358e751cc20dc41a68e6722b61d4420585b308291c3e3e38e5b028a37241a58e6f00ea1c3c72f4d95801639b43e38e5b07aa036c0a28dc9069639bc03a8e5f04e20024387c5610e1d1f1e0058e6d07aa01d472f800d035206bc0d68dc91cb239c473280d908f21f1a1a5c00b1cda0f5403a8e5f08ea051c72d800d035206b46e48e591cca03643e3400b80ea397c0058dc9224239cc875800b1b92166c72d919d1cde0d2c0a38e568697002c6e4834b224239cc03a8e5f036e475c7328e5d04e207846ca821ca33b002c1bb8dc886971bfc39f91211ce6002c6e480751cbe0ddc1b0836d1cde39a47338561069611c423a919d1ce136562b08d94a33b06e472b512180160de46e4421f86be39a2005c00b1ce60dd42ec400f84ae4672005c0751cbe4e9400580d71cb606ac72b81af1ce206b47329255056608cc2b084792242003c10f400ba74a01d472f82330326484c734856100164476138911d1cc90006119827300014e963f08e7107c24956734921386ba17623f0c1b9035e1f8288ec1ad036e1f86b268e5a83d3396c2cd8dc880eb01d406387e080eb01d40f48e7503e30b846e441e9818e451c05a8019215a37240f88e5b03d2484a0f8d64b1cad07a60f48e5d006e07c4730807d24aa064c05a8e5b035a3994731826d223a39b406c83d7103901d60639147016a01d292ac0b5018e451c00c81e9215a37241708e751cba08d4b288e72a14702d406385d91b9242b400c90a3228e397a851ce6f0bb237242cd8e5b028e395c0d88e59031202d4856804b1cba013413890a31ce6534c11889848e7711c43f284f30eee1cea851c1511b920dcc733836706f239a473680db27490b8617085d99cde4b640a881ab1cb50b8617085d91cb50b8606381451cae0b843f08e5e85c3428c1708e73028a395c1b18e6901ae064c02e81b71cca09d40d88e5900f61b3c8ad925506de569c1a452558aca49522ecd0a305c239cc06381ab035206bc0d68e571cb239c473285d91cc6397cb2980d9279239b2b29c7c708f249561b18e6885c3495472d81ab05c24b6292ac15105c239ba851c3e50f4639c40dc92d885c31e8c06382e11cbe17643f08e568f470f8c1ec8e6906ba39b2170c55f046609cc0c982e11cae06ac72d80d700010b8613981451cb606bc0d68e711cca0acc11086fb0e4a0b822ecc1451cb606bc73883e51cc604ac96c805f0bb20364736965321461e8c8ad90a506ba39a2852c479069917660d68e6504ea06bc738867f07ca06a472c807b0326031c36a8729214a49542ec42e385c63982852c0c70bf24292851c1ad1cca09d40d78e710cfe0f9405a80c72ca617642fc90a2aca7031c92a5651816a15c49169215845a4852ac7c257053913a6139823307a20fd41f483ef0bb239c47368e6b01b25214274840e8aeb15d49b0c3f706a54b061f88e70a4ab156c11547e1a28e00ac09d46d7901608d4368d12d1cb91a76022830707aa018c3a8915b0fc248641a48e5708e2156c738822d0372398403e81e30d3a03c409c459ba6ae003672f86d11ce603940068e7523ae42b472e804d0462534c2cd85fb204a16661b08e6c801b1b44739800d06ee39b41b285991cd1003672f8e6f00ca1b44739801d24fe39c413e80e5224e395c23995c7053e182c73685991cd20fdc00692f324ca398473281a903ca0acc36b8e588da30d9c734958f1cea431c731400d87ee0394032808526c20a0c73280cd0da209c40d781a91cae39c415992c124aa1b6c898800d03c2086c1188e63218e39ca92ad25524f70d94737400da3b23972004c1a300be0acc00386cf229a1be40068222800f001c004927aac9f09a413c827b1cbe39940f282b3270b088c36c9384ac9b051472b55e98272040caf4564b828a3722b24c0e72c8f37240759645828a396a43fc2fd10fd590e0a295ecac8311e4af6525f834a06840cd8e571cb2497c72d509f87ae427ab1fc1511cdd58f61ec8e6ca99b06ec34685b3299a1432b1dc0e52c6f396cb1ac365028e39bab17c087003a39ac73983791cda0d9c90d8e68ac47156c2b085f70c1239ca932c06501ce0332390d2650e41585e03e826d0d9d561e1e983d707b239ac7388e75010e49fa8e0c26b2382398290dd5871ce20dcc96f8e6701ce036c1e9837b215a39bc00b921b0ea2456c3f0919b1cad561e1b992df01b60f4c28a840b0ea2456cac387ccac0f07c40f49214ac030bf473155ed8272395aac7d1271cae0dcc73383e32b1e486439e913101ca475c8568e5d003257b413c82270b3e57fe8528e62abdb35ec72f82730aca07841118e6305660c0c732827b2bbf06b4a0b55c78606398aad3c3071ccd563eac791271cad563e23a954cab0f11c4aa6c37b1cdd202e06c80728b33398caa68e6f06e2399c8eb8e5d008a1664032801d24fe39c413e830707aa018c6bd8303282e06a40d58e591cae) (ReplayFast.packedGroup 6 0x437c17c51a9a35a39aa890c21b1cd20f8c1c98e57033a02b403d805f0daa1cfc36991310722397c2b287a2a1831b4c36a91310e7e1e8e90882228d97086c73483931cae03c400f80250002033c0f480cd1cda0fac1f38e71218239aa10dc21b0726395c09783931cae086c1c88e5f1cc60acc732915f1b921e8c890855b00be02b40168017003e00940008d7b04f61ecc17e8e6d05f20bcc0f4867d0cae53fc36582331ce615ac2b786371cea042472c807b0da61de42ed46cb804a0e4c72b821b0566399405691210ab61e8c8af8dc904f6000473182fd0f6639b40f491c91cc24ae472c807b0d951e8e8d487a31cc946a610d83931cae00ac15982251cbd1e8e3d18dc907a20e4c72b801f004a0004b1d80cd051239d41b0963c8f470f4410d83931cae007c012802b00024b640a287a31cb639d44ae8e5f0566399414480eb019946761c98e57003e0094000922101de39948db82b31cbd457e1c9919d1cad44861c98e57224246746e4512184360e4c72b81451cc6396c8908e5f0566471c732421b8726395c02f80ad01e2457c1e883f507de0fa41fb8e711cd639b473a81a500fe07a436a914d0ea611cc737835706c6399c73985fb1205000e03980030435457e1c98e57003e46746e492d9028a0d7472d8e6d2b0e457a8cec59b2c6d457e1c98e5700be02b4016919d04f209ec13b8e5f1cca39840d1807d22be1b3c0f48e6d06ba0d8496c8dc88db31b649bf519d8726395c00f8025000245b606692652c8d0e4613c8390a2bf1be48fd937ea24300ac114511d83b6396a86fc67d0bb542961198e6324c639ca851c01f004a000406781e9019a0fb47364393800204f2056c2690056451c05643918056451a056ce5f04d639841388e65214a0b2c85182731cea00040568e710d1a5334225850c815b397c1358e6104e639d42d98e6b04e2399485282cb1cb200040128269214649946e4801f25e6396c40e8e6d015a03c425193350dda1d0c1c9839106164b7c73483572c7d429672f8001004a09a485182711cca007c066826b1cc200ac86f829105e5428e72f82711cca09a400090a305f609cc73a83f31cd60fdc734830b07f239c41358e6104e2399405680f10596396425194a72669428e13985f11ce920761398e7500020fb48e047e18d1e18ac2db4729a95e0b0a387c481000204f496c438f87b20ff473584150e1e0c241c746ff8336427a274c55f04e608cc10e86ff0ea61ca427447c784e611e42b293848e770f6413a86ce8d3b39940d185d3a84e395a007c277001d0d2e28a819b1cd20f541a5855b0aba15947398e5f06f64c247378e5d0e761a742e787d0869714540cd81bd09b639a418383d507fa0d248ad87510fa217ec739837b1cde14dc238873b0ba624841a5479b9cce39a418383d500c6021c0f4800107e21f1c73a87e11cb61e6c03280e724ca46dc8df827b1cbe39847328565033258b4b0b479b8fc21e6c72d47e187fa00042cd80eb06fe149cae381da8f8f0fc41fe800104fa49941c086090f8e57fc72d47c780020fc413e92650f3737243bbc1451cfe395a387c1e907fa39ac20a83d30815179e0a88dc88bb30a242cd8e5b00ca000407382fd2c5e0a7c17c85e70199148e13e916c89e7098429181da84df497c1f1826f00fa1764279856503e113ce03e826f07c6018c0f486d50e7e000427945d980c607a436a873f0002156c279d0a5027a395a1a5c1e900c6166c1b98e5b1cce066c8af424384f20a741f880751cd646b439b9163069639841378242869709e41f88e6b235a1cdc8b1834b04b649f21a5c22d044e077e73081df05c309bc11f40758ab601d40f8d4391cbd01d603a8dc90ab60f540f480630002159473a83f904fa482c73281f1237e0334730808303ca491472c41f180ce395c73190c72c8901d6000859b1cb658bc90d8e6b07e246dc9328e5f04fa159473a400d800209a4932400ba2624dfa000c00b1cda00041eb8e71001a1f846e4400d83e239a493d800b1cda00041eb8e710372395c0d781471cb500060068e5b000237241708e65036e01d472b42e1800237240068e5b03e239a403a8e5706ca06e48518e7080eb07c4b1a8e688003003472d800100f639640d8964c8003002c73681e9000201d472f819305c239cc119911d0d950b860f88e6906c61762006c00b1cda07a400080751cbe064c00681a9035a372472c8e6500f609c436582331cc60b8473990c71ce907a606c80db03d100062ad81f11cd2002c73680011b92166c72d835b06ca399c737851703e239a418c800b1cda39ac20a8309071e102a000c00100ea447472f40018bb207c473480751cbe064c1b183571ce6399c1198001007239d440e82e380fa01fc3cd41f1801639b403a8e5f00c2064c06480c707aa0d2c72b81b7036206e40d58e651cb239c472d827100f6145406d86cf015e1e148ad87250e9a1f1c6e4909f081617e427984711cde07c473a870f0ab615842fb8e730cfa0dbc7338039082a20742d9821705c51c3e9d1834904660c1c739836f1ccd07c63e381f089e701d472f834b1cae06dc7328271032606c472c807b001639b40d58e5b01b606e47388061213e17e41ea80af0eee1b3c8ad85150192031c38784f28f8f002c73683d50696395c0d88e5900f6064c03a8e5f00c206ac72d80db036e399413880af0eee)) (q (ReplayFast.packedGroup 6 0xbe4074c3011cb50036074855b01ce0032074c0e722be39a40ce8e7301d2397c2b0800da2be39a40068e75033a39cc00e859b1cb60194000800704fa04d473680cd1cd607a41ea83f9061639c41a4851522b61d4420592df0213013485640e9801a248c73a400d81ce0674739800d0aba39a41b08e6d0abe397c00e859b1cb600041ad83651cce39bc28b838f07de46da006c19d1ce606540068e6d06da042472f80e91cba08c481240e9801a39b40ca8e6907c60674739836d1cce0c1c1a4873d2262042472f827303b203a400e806500020694730916110e2398c72b82b31cca09ec17e80cd083250aa0ecc0e9033a39cc032800104424dfc1188e611cba06968df827704ae106414e4109a87206540ce85cd0af644b42e6819d032a15ec13f800d1cda0db472e81951cd20f8c733830706921cdc8b18e6103c60b82006c00d1cde0654734819d1ce617ec0f4859b1cb60dc473381070696456c73887510f360692006c1d9095e0654734819d1ce617ec0f483e300c600742cd8e5b1b5e1d443a9915b06920d34185847108ea39ac7388e5702120fc400686d483b30654734819d1ce6039c2fd81e907c6173400e859b1cb600042bd91b703b2399c1b88e6f1b5e1d448ad8349069a0c2c238820fa58239aa0ecc1951cd217340ce857b1ce6007400080e7236e17ec0f4859b1cb6041c1a5915b1ce21d441f881a5920639aa0cac19506a206540ce8e7307d239b42fd859b1cb60fd47388515034a35441b28536834b17340ca819d07d239b42cd8e5b07ea39c428a81a5295617245b141a5a81214d20cac195033a39cc00e800d0b36396c032800101ce46fc93291b71cc209ec72f807d03ca21c473280611cae06641b082b31cda088c0f486f90e7506560ce8e73003a00040ca8e5f01ce46da0cac1951ce2166c72d819b07ca0674739801d001a019400080e7237e39848e481e90b3106560ce8e73003a00342cd8e5b000206940558199032a399472c9315226906960ce8e73003a0034032800101ce46fc9328e6104f639940d282b30726395a0d2d1610df61c9416e419d8b36396c1c98e57028e553209ac3f304fa4992084ce5b0002066c0ca8e711cb20fc439084bb0a09041e1ea91ee81e339840cc9616815b0a1c2b8936e815339cc73190c71cb60dd473783790bcd01c6ae38e5a801737241c9800981ae396c0f48e6d0002398c181916725b1001e0778522800735ec016821b1cd2067472c81070212000c1e883e307c20f6c1ea8e751ce239ac73684bb074a16bc31b8687083a496a001c0031cea001c738801f004a002493f8e5a8013002c0018e7505c6001c73881a50722397c10d8e690726395c02f80ad032e05143678dc9028e456c37340038726395c00b80031cb605148658dc88007002c0038e7100060e4c72b83911cbe0694056821b1cd215940048e65060203ac14f92ff0bf224e2005c0030722397c10d8e690726395c056800b00e239d42b2800904f63992005c0cb00060e4472f80071ce2086c73483931cae03c405481e91cda467413e8277026a39d473086db0aca002a038c0030722397c1c98e57015a03c414482831cca39840d182b32395000e1c88e5f000e39c410d8e690726395c00084751cde000c0f481a51cda032c292919d04fa09dc2828e751cc215949bf857f0bb1000e10d8e690726395c23a8e6f000e39c40ce8e59003e009400181970346396c732852700e24bbc180939280e3149c05b80cb259a42cc175816303b1000e1c98e570266000c732821b1cd20e4472f80071ce2083c2da8e7505c60fe434696230d95000e10d8e690726395c23a8e6f0722397c02f80ad056616d473a82e30d9e1b348ad86b90df21b2c2b083451ce601c4001869680e30e4472f821b1cd20e4c72b805f01e2084434d807121d51b2e1c98e57015a017c36786f922b60e4472f821b0f4639a234bc37b1b9116d610783911cbe086c73483931cae017c05685652182086c73483911cbe15942e680071ce2067472c801f004a000403e807f095e398473583f109760334ac485b528f1083e1c88e5f043639a41c98e5700be02b413e82771cea39842b2807d041e4dfa2ecc19d1cb2086c73484a109761f3c73541a5803e009400080cf03d203341f58e6c800f001c1c88e5e800f0e4c72b800705661b647324007843639a42ec8e750aca1a5c1c98e57034a11e405680f10d96001c8a646d9843639a42ec8e750aca1a5c26d80011cc60bf439482f88d2f086c73483931cae03c413b827b1cc2399415986d90d2d17661c98e57034a086c7348479033a396405680f1000209f485182e3229a17641598e5b1cca0c0407582f302c2074a2ecc27d21460e4c72b81a5043639a423c80ad01e245340a28e45056637242ec8e648dcf3654737419d8dce39d41c98e57003e0094000827d214645b43738e750726395c0ce807b043639a402f80ad07a20fcc1fc86d51cd639c439f830b08f20d1a373c7790196086c73483911cbe15941c98e57033a03c4000827704f6398473281e52c9e0acc3e384750f7e44847388e6f0dee07a43738e6d280e056a3bcc21b1cd20e4472f85650726395c078801f004a00043bc80cf03d2033473683eb07ce39c48e28e6a8ef30e4c72b83911cbe448473182b31cca086c73483e3033a02b403d805f0da61de42b2800105fa) (q (ReplayFast.packedGroup 6 0xf441fa83f71ce239d492f807180fa1b4c38682e080df00346e4806f1cc608bc72e800f1cda07a4001806b00ba00048df81df034a0fd41f783f70bf20c0c17e8e711cd639d472d8e6500fe09cc0cc909e80df003c73681e9000601ac005800100e246fc03783d107ea0fbc1fb8e5d1ce239ac73a81e100fe4e74139913101524312038c00f1cda07a4001806b00160024739800d1b9201740008e6100fa09ac8b086f9226201d403880cd07a20fd43698e710153509c9c18e5680e3021c038884c80eb398403e81e9001a372402e827d04f639d4732869d0e7501c62b5856f0b7d01be0078e6d000601ac0068dc9000246fc0ef919707de17e47338e6b00720402007c0091ce60d7c001c0091ce6000c007800d1b920dd4038400f801239cc0018611001e253472f400f9cd2002473980030c220dac7338307015239d41f1800b001a372402e8349001e456c852806f053e399472d827701ae03c2037c009000639cc308800d1b9200046bd822f053613cc72e400f87c6452c37581e51cba003c730400381d239a400580091ce600346e480011cda07a41ea80031cd646b48ad875100de398404291bf236e397c03a820f0bf218242068e7525be09cc10d9197045e397203ac0671cae00346e480750fae09c41104075832e068c03a406f9cd2002c0068dc91cda000c735806f015a397c13581f10ba61f5a056c23d000603a40048e73000215b405685be80df000c7358e691cda03a40048e73000201bc72f827923c24dba037c00b001a37248d6873722c6002473981e5033a0b8473a40039cd239b41ea800d1b9207a407480091ce601740018001010e46dc72f806f032a083c730829f033a09ec73a8e650d3a585c37c87bf056657b2107c00120ce46fa0f8c3d5001a37240f4805d1cc60bf4732869d0566585c37c937e832b00340ca8dc883bf09dcac7406f81d2000404391b71cbe39b473480091ce600346e486091cea09cc10d822f1cba01bc14991fd21d101be0048e730c1239d4736860d1af619ec0068dc904e6086c1178e5d034a39841378e7100020ef4733830700de4b6428f87772239069613b93b881d339a400580091ce6032c0748679034a077c0ce91a1053e39d473685f903e236c472f41f187a200346e48273043608bc72e82571cc207942ea41df834a0f440058009001a37240ef8e5f2b8e396c06b821f1cda083c73a83f907e607c47388e6b22b601fc97e8221ac023992107c00d1b9209cc10d822f1cba398c12b82fd1cc21a7413787d7041d087e0068dc92b8e396c06b83d10196031405f805d000600048e983e7103a39c4735819b00fe1b3c8ad87bd2bd9086e0068dc903d21fd20f8c00d1b9202a41f991a91cd9077e0d2867903b309fc8968266834b00346e495f9032b000c0008e6306060692074c009019639cc6bd80e927f600346e4935b04c239741178e5f2c0e0892074c009001639a4739800d1b9235ec0748e6d032a48b41f98e6b235a1cfc35e880b006e48a472e419587a239a40068dc9001603a473681e90d3225546bd8e752736397c0ca8e6b07e239c41378ecb1cc106561e88e69001600346e480e91cda07a44aa86991cea4e6c72f80091ce635ec1c483fb1f82090a074c00900160f4406580c5017e39cc00080a923a60f9c73a8e711cd6065472f80e91cba003c3d48e60832b0c2c0ca834f0e6e458c112827f03bd065600180012c8103a618586ea80eb03a4732400b8016397c0048e7300ea067473a8565032a39a20d2d6431cb5065600481951ce5067630495bc80eb002c72f80091ce601d4304819c80eb002c72f80091ce601d4916819d9cea159473480091ce600346e4836300e339bc0a8807080eb002473980751cd206561b18e6f001a1c3c6e440758012002c72f819d1cda07a4739800d1b92000c000856507aa01d473a8e71034a39842d982571cd63974117803700e6065435a41a59ce207a40068dc900ba01f413581e52c0239940d38240833b39cc0548e750aca087a005c55b28710026004855b001607c20cac7352c821f32005c009003a00042af85611cea39a413e91a6801300346e4800b00d2397c11988491cc6002c004806b00d2160c2bd80c3000221fc17e82f926d60a7a004c00d1b9201a472f823300d639a4033800900060004732827125b24e8c1ea96431cc639b472d830322cd002e0068dc9001608cc11a86d11cbd002e0ca8e75001a3724000819d0016397a0cec1a5003a00346e48003000246dc1a88e69225a39740ce81d8834b06940f841d9801a372401b83d10006000493480731cd61ad41f887351ce259041a641a5832a39d40068dc90002002e13981a5237e3984005916122861ad40ec8e6907c64e8a0ecc00d1b9201cc01c83931cce0d5c96c41a584e600740068dc90002032c1e881a5274639a43d983f507de39b47388e6b0bf6521427481a1034e079472c8e651cc20b2c97581e11cb90696006800a833b04e40044195803a00346e48001000e09f473680cd03d20f441fb83f307f239a47358e71235a01fc8ad819d034a49a401b8e5d2612397c2f88194834b00346e48233046a397c9848e5c833b000400e80071cda00346e483f31cd60fdc73491ad0e7e1af48ad807f07f239c41e881e904fa17d40ca8e5f0dae00346e480370da106560068dc90006000497e8e652c86) (ReplayFast.packedGroup 6 0x12cc3d880b300d220bc0ce9352896723ac3d885a30ce612cc33747b1a03e23948848e650f614426287805aa03f030c2fc901ea20f150c2f59478a1ff14f42c285529ccb0af421480650b4612747324807899e201a876c25305a543ae02b9530a1cb171495492b6a0ff110c83f46f785d2541437b50df89ae11b2504ca15141213ac51450c78cea184a836c083289d3eee7dd851720d9430634782fa9d170ebc01f8307020e4ff419844b780f201fc745440b896e0fc418f434d87c60d321e9c3d30756102c8c3808aa17b125c852c4cf08d9428e03183e322b93dce21d8c609d0311c47ab4e7d8896112401846cb9cfa1b2c74083af1ee509be2e5826ea13f0f6481f50858d221432648cc912b263262812ce670ef1407605583f3251d40666a58d1d09ca359211fc1e504d608fa809c5c50a92092c2dc4e2d82923e726f2cde51c593fc6729926b24b11e0604287809a9f53646a741118b4604427e4c2e905993f167e2898b0b0e261a7e2c5890b2a28d27dacfc51f6a14448354fc58a2641aa7e0c04d06813e866b68d6f0b0a359a7b3c69124fe1a4a0bac17503113bce0c48191099a57da0bad3a102e93b3619494a5069d3b2e31786330af13ae61ce800a9d0f111c08f4e758806180a739c5dd2961231e2cf88c69ce3123c8804e6f8bd6499a736c6410b1e197a735c3f3074939a608b8a049ccf17bc9334e6580d60e12731c757220139862e783ee9cbf3b344838f2e9943124c6504e5d9de63e8409f8f529cb709c41368ff29cb3562c3288bf69caf34346a347a38a861e8a3cdc5850f35395632494bc87330e6474348c7918e449240ec4cf1039149626885249ca70f5490c4e5184b2542a727c3f5259904d604381348b3b16749874e45810246e271fc54324e1093e2a2824e9c6f02ec9c84e29806a43fa447c3e7111d1f9623887e4877317041dc4e0b8052382a712c5c7220d3886268937c8bab06042ea4e198b82454a70ac0791ca505d60d881749c27445caea48c7918e559a704c1431c11382e00a95169ba71404a5d4dc9812250323a4c5b70b7a0fdc3a4421f8976087a6d8c055217936be08f812300ae4a526cac4d10a7135ee0d3867f265d35161bc83731bf50a16142822a9a5f0ca424792a699b3146425383fd07123c1a656d45f0cc525b629e95570b0a51ec1a7495589ca4ef24a6c5c9249512e631a862d29da12e4866434b82660d2a49cd17d27dd240e27f924091bf0e1c188838490ff16849a548719f6a19ac7d341f1835e07c242dc37b278521462e78831a25651b240ec49908cd202e269896d25451f7696e865e8faf134c87647cf886e4404254810d2ab11f3626993fe8f8f14f42b447bf8652526ca3d85528f7b1344a5947b38f52033428090d08f5313fc91b47a38bd6499c2df85c510b51e6e29e946d0fba4e2a3bcc5bd0b6e0a0e14185f68eef1354232475181d6076a3a1c2ab06391cf610b872982660ae2390c22b050a0b32387c4e521c91c3612981fa8df73e647a081451c3d1be60fe916e8da31b4434946f785d21b44a7646ed8e320ac2156c757055a1ee2375c53b0c2a4cdc2dc44f380c613ca373c48927dd1b6e26b81908db347a490646d78cf6171491646d5828a051c6e946d38c0e19ea2b8c571124517d632b84fb0bea1a3a368c30524fe1a42365ce7d1ecd1a9601a803d007e384a34ec285244d029e06f80a68d3714b41bf869987ce0e9234bc0c9016a184421845e7831a013c0c545d980aa01440c745d581be174e02780a28b6b1d943bf890c8b37138487191088b3334346ad457f82ca4eec97d818c8adb13e4788456b8b86382a292c6232155148e1ce923089e737141f186a489d31714126826687df100c2fe43db8f121c4c9b18554877b0ef480e8ff1045e39521dec8df1c5208d47e4439387260ef442883db0a2a38521edcfc5046638621dec831046a08c471285151c410e4e1c98f971fde14547f4439387260ef41178f9f0a2a40621dece0d0a2a39421c9d3af20250e462ef8690871f17743fe438d8bc6485a1a7c3290aa50d2e33181530dc21f2a1a2c02d0036047a185c11714010b8e5bb8b6508062cca121d40f0486124c24a8cd085c3124c9ed42dd810e0fc4976428780be018c75c4243a81e090c68b426f883a0772121d40f09223362120cf591df2050471a423d89ba349a111cd0909ca34b2110cd2f29ce351210fc1b52361086e0da82f6841f38dc1078eb7029e37c2107c1490286377a0f8d0c30a1507a67258e4f0cfe38fa0d2d06323ed065619d908482b710eca374101890a526a078d3490b9a17fa074c6230cf502b695295a324f25462055c5c5049a16f2054c39d247101d62e595d680e30a24978406f82464f0a002c3d701aa0eac251815b0dda1ba43a186c5071a00140454039894632b2007c1b32c1500362fb83f30b79002e2e1926680030e4c72b964900010026244848f18bd000e01c880a8003002473980030002397c2b994388003003c736800300d6000403a800b07b20f4c73a8e6b04fa021c066400b80ea398c001806b001239cc000800b1cea09f40ce80cd10020bf4a82400b80de3984135800f1cda07a40068dc900ba002c0f28070801701bc73081e51cc6002c0048e7301561a7413d82fd033a0a7c73a85f90ba901d60378e6103ca09ac0068dc9001e39b40f4800300ba)))) (q (q (ReplayFast.packedGroup 6 0x3d5600990b69e97004c9104f0f8026477276dc01323a53b6600990e8819b004c0664ed780264222018c01300613b5600990789d83004c83e4e078bbe09347034e7b8bbe4a3c12686330c5648c4169821f0d1d385e1d490d49c0f11b4347493989a64a4a498c6e1251d24be26e8938920713dc94c48fd8026567a291c5c70bbe0e74291856b03f218ac140839091f7004c266922f2526188c4818391052e5882475c5df23ca1a3c316862b097e4ae41dc48ab8bbe13dc28f877523ca18b41dc92b91259229e29e864d2b09228e7878ebe82e705cc26040ed8026027c9508dfb24ba03b40c7482f8b2220ba450c61b069d226e2e5920291130ca4495877d0f5a12acaa383ee8c2f0ca469786150c2e4d042a94887a98e5112439c2010b123eca42cc08d2b75215e26c88aa90a7172c04f8266909f0a040fc882903ed0a6614c884981c20632236d23108da0ee2422c4850cb91796009936b224a06ec2f286570b82150c70c91b324fa14b496282952c3120f62e085431c3249f429683a5005e532a41cc0130b82177c309922f0fc216dc910862b07211c1e0818706905f531ca3848298c5a0c7c20592368db317c4a5744278a8617ac2df416d8cae4dda048c013126205b494c839d0b820b2c36c85bb216e109c04893f8904f0934a6b80aa901f18ec0b2918f276a20262d682d0896b12d4ad147f98ff20b2c498480787f2142a3fcc5c3073a02a42dd854324151fbe94c878b0c621e5a3d8c16505a11e5e265839d01523ebc2604775898e13dc318862b097a16bc28f46e1802647a236ac5eb0ff9147e27b868e8967087c2db447785de4562236c5471175112e00982e92a0a1bdca7b862f25de09447e4434b8996468a193d4ed0c5a131c3f4420b8f6a0fba0b7c4cb073a170c94c84c1212e112c0b741dd89ee14ca035c5eb26d101a6b06819080cf171c0ee4065835205dc0e9405b8602577a010c4791fe1007e075944c802712cc02d806900ce019400f801308da047c0e7832727ba0c9c02d84b30026007c010846d023e11dc26781cf0a3e01ac10595cd104d01ae0358065028e052423a8e068417016c009801f09660084236811f039e21dc10586d5275a019c032843d1e410c9e010834b0b4212cc105805b0026007c236811f039e4f9c28f87cd09b611dc267853906960dac9cc8433064e20a442493b1108a0a94328853d0ece11f2193c20b00b600842598013003e0c9c236811f039e4f9c43b93ad00ca4fb470b86d58b8a21ca236c05b08ee133c105846d064e0d2c259836b060614e223bc34b0416008402d801f0026049423b93e10a3e121c2d0901e8a3f016c01093e327ad11de009801f024a082c28f434b8416008402d801f002619b432a8477024a407c1a593d7022e419a23bc021041612cc33686550c5a444402d93ad00d2019c032801f0026133c40d942f023e21dc0e787cd0a72136c1fe84290dc21dd443c8b310daa11da370c84910ae213c8b988448697082c00f8013089a121c092851e864f082c7b1805a841720bc01040c3a63a521a059c585114d008602d820b1e9604340108853064e20e42678497016606f433d88451052030c4278591107a12341a540c38c1a23aa059c021064e20e4267820b1e96030c059880721710c9e105801f00261134092420b8966016c1608327039e082a28fc4b300ce019410783032be5082e01087ee840f40e47ff856520a104be25583ef09b6549a090c3a9094d031624490d681833fac725822f202900e610b858d0f2d0086010805a804717142dc4021896604bc149801f040e04bc21484d1099e56cc28f84d3098e491c06092530026008c1a080210416007c09080c5074a01ac033937310e63acc76b8ed51db63b6476080011dbe0ebc01c4207825e01a4032801300420b04103910d0c1a21cc6d0867a825f04bc45187f9113612cc0e788a10b2e019c032885905820c9c0d28f4b0902125cadd86631112559444344398c76133c6c9412f8582030c059806900ce01947b184970dc204bc49781331e8237c411782331e6a3d7c14e825f06ea0dbc1378e7b1eb23d541d788fa825f125c240806900ce019483d812f087204cc7a082331be11b8600f80130a4e04941934439890241ec24b84b3018602cc034806700ca04bc0998f411be23d7c117837506de3cd488a8f591eaa0a7412f826f1cf60ebc404412f8f961b843e187570a1e01ac03388fd2212203c09784391eae0acc3d8412f825e3d740cd8152901f12cc0338065021a4f0c0e7880e8873143c259806700ca007c00984391dfa420415a47b189664ecc18087b0a21301ac034806700ca3d047fc8e1f200204bc0a0843987c210e285ccd9305393d8e259801300ce0194107801f1ec60692840c1cf0241407e85c88fd203e2222833c06927c23bb280fc4b300d2019c00f801302663d249f08f6300d2019c032813327a237ba7b1c1cf023d3996264928a917b420424c862d285d1dd6034806509e322f47cb8e0d045e3e7a22bc4a1074910e688084f10eea456c90c83470872115a6e5c0a5031123ae03580652b392396244893891c31184ae747b180d601a403387b091071954338482f893a016a3d8cdcb1ec512ce83384b311c2167c9d687b100d20194886882e89671ec4035806909664eb444188db9f9e3efc2b28fd89107236c41744b39106) (ReplayFast.packedGroup 6 0xca466353b986a60dfa6b5cd6b0b1616446b0518da31a34ea6a0cd4104414ece2a38fb9217e17da91cc39b247148a62819228a4df57bc25f52298442413272bc6990a5a0df26aac32919fd35066aa82230b0a522c93742238446350426e8d249aab34342c292289a1b088c6aa45999a1a166472b84dd1a513d4ea88865e9bcb37947a953b19eb2409c1598ffc9e0b00bcafd4e5fa7d608bc9ec49eb9cbe052c0a28ebe8ef34e3c3bc4415882a27ac7824907920e37f23fac22f0fe94ebe75f93cf1bf94eb613d829ca74b3ffc0a48f408abb15742af8561207d15767fc855d20094e8e8249033075e3aa29cec00d0b713ee62dc85bb010e1b82726cfb91c9a05147be4e2b84d609cc715539ba0523d741599000a7230fac299423d88f240fa110c23d04414e3648d8e7f0d25356652d81331545088668a8d5909d6088211ed4e7047a08829c2d03f200a158482b525f860a44f413d925e9d9b161429e8ecc83bb131c0ee53838c361162450c8a110814dfe2428886a6fb02140408266a6f3413c308904496a72d142428b52a6ef10eca5b4f73ab223dca9b9c4dd19b14dbe191810d21bd4dae00f8852a6c7328c2018ce8a6b7045c4eb494b827a4aec494894a9b9704f495d8929016a06ac6e5517d9daa09249c64167804a059a27cc4c709f144d6174917c8c2f123c30b4e598c8639620e1c0db0385019e21180668733132c1cc44b780f612da22fc18308be048a37ec0610df915fe266857e90a3020489a43c981aa0f220d0c59310a100160d08004a6831714a1147f584e61fd20e1c19b038521b6a82886ca257541489553378b92404299ac243209d4cbe02b8340a63b120429c8242a62b0bc417790509ee73dcc62f530f839e134cae19614a61b196c97e833328964bc297fca7d0b2a312297ec497237147ae880884b23d64c3297cd1011a0d486605a92189ad735942c38d6a8543097c15052f3a22a0da43e652f19576165468e52ef827624a4223942ea5db04f448d81ab06091cce68e85871a450cce67a859515590046008873306654bae5f3858717d94b865f3859514cd4b7e4fe845514153eae1f583ed21813e96acd84529f47190c3228bc69d1b16444f140219f563e9c7468fa31f4a008479252dda91648a237fc2730dfd09160b58245098218d493c424582d6130a0b3c02d002e44ac83e824502ce033296cc6d1258b049c1768ed8979319045e4422384461384a3152c199fa123c6aa52a9816a4a9e05c8ed889f3072427c4d7b87ca35ea94dc3510a092f26321864517914a2e2e5924ea4ff0b04951526f9a7613746904e7d8c260d542bd41699cfa05a4937527ba6c248f43475277812e0f2a938c05100aa0642935d1890a7210ac8b452698cc21f0c3ab871328ee0ac2931c0c724bf02d414e525d84f2496e077829ca4af02dc065843089f313e429a525586325692923d2472b49494e60c8489183900260048c71090a318a923d3610c25491619c90b6a46f131c33d52359f8a267a911c0170149486e90d9222a45b178476c4fc58cb63f12914cd4f1a55488e56e858f1ac148862ca858f16d1486e2c3859515c548660e284cd02be4d6290bc2e10b0e4ab2909c1f90b75484621491faa41b02d4aa5520baada2dba216c419085a03328fec5dd0a864a3c4c951fb8b8217743094f4b9e96184a285c50b036a130a8fbc9c509d6271a8f8cf59028a38d28f7c08d227547a691a8466a3c318fc27090d4a2a73b5c8a980cc9923164464851dd892a123468a51d3a2fe30d28e8c4f5074212f28e5c3f922492206272931f0eae22028e4c11b0061471e27284890d6547160e793ba8bdb1ff42f685ef217256e406640ed89b203b28e0ce7f1eb546fe2118d94a37b134c0e792a3052644f40dd81b3222a1ef40c685e711c546e6160880a8fc704cc3f1480b839e4c9440587cca36f17b42f780cc909f177c2e0884f072112ce2ef85c107224794317862b09660b3a8d8c63b235b135c949492f891224ba8d4c5df0c25213e427846c9b5f100c7ac40ff81fe36ba8d3c3fd2c5546760d5813ca32f02e406481d2a31f014c95a518782ba44923d8c1cb038a42cc00987b0a05b10f47008f9502923c82700c43d1c013a8e1808f669d433a8c74ecea107560ea474e4ea1a05a0ebc7504ea39d4641041d6902ea2fb2184890406980d2063a872c16521c91b1e754803501a21b1a8b6c0e1053d459e27e915ea2c7045c9af516189fe1a528afc2971db2445cabf515d85d253bca7647e989721fa2357d3a90d5e1b9a8a9c1d10a7145463e6878109fa3b6a193c4f7064d1e0626988fc8027004c3c0506d802641b28a6c0132c4939f60098e7c8def004c37b4db1802636c27b3c0131ecd1d2600987489017004c40547b380261eca368c0130da10b7600982dca297004c9bc438d80260e328a1c01322a10c4e0098312800f004c0034071802601c289ac013288d0e560098394a1a3004c868512d8026495a44bc013112d44ae0099514a24b004cb1951218026588288ec0132c4d445e009929aa213004c93f50e9802654e286bc01329e542e60099222a16f004caed442f802610ba844c0132af110460098410a103004ca7f507d8026542283dc013237d41e600992eea0cf004c962505180264b8280fc01325e53ece00991bc838f004c0e34faf802649da7b1c01323a1)) (q (ReplayFast.packedGroup 6 0xa5c90c93b51db20e3431294f28bcf48d42f394af12e6265c46b94fe8bcf544432e87c30f122d4c4cf8997065250644b389ee861308044b38cc8814f544432d80a705820c240e784d32546179c6b1922d085206ec29a45e7a54609ec16b880b0902134c0e793250cba1f0c2c784db222a10a49318ed68b1f1db43ab8409a30a2d143e78b5e8613196c1608123061248d432d82c1024654447728409253650e42c78fd71dfe400c78e821711d1163e091837b0c1a163c2bf80c9027a01bc295867b1aee1d3c6c4458f8602246c037457fa7be0c140e48ed88813048c32d82c11e4e3bea1fdc30d21724d62053c65b098e0b040539325039e4864951827b227a15fc9dd8165290650842f39080814f196c1608123014e0c262d28d632859029e32d88af0cb60b0421484f9245a04f409184c71f82029c29384f506123eb477f813f1ebd0c2676c860d278a19ea053c58f098e196c160842909f204f49168fc10bf2048c28785350cb2029c76c80cb07a20e8411583fb20663bfc9d190491ebe3f5c9738ea92086400c079840900f20c24980874c87f70d8c1fd42ab85560c821fdc6591db20e8425e83fb0c4e18127e0c65b058250647e94faf80364752562cdc10cf5196604180870981163e1918ac50cb23ebc90d92170b1d3ebe458892a8cb30c8c5628faf0cb619648ef9219099a04e416082432b9e127c6de953302ca0c547e0820e9f5f54447d78b53a46a497a562d1df06464714ae792f3158a51cc5a952f3a5e65854ac4930aa8e710a41918583243648b405a80c906225694240858f8b1e443a5a9d473133e54243e1917b16a551cea88925f8cba1f0ca84899ea38b196c8ef82c12b9e4714a3981cf2776497aa39d1df2b9e196c6b182c10b4a50b67938efea38b477c32d95cf0582544421484f9245a50b48e291bca45b160c00e85c1245a52a2a16c65b115e50b2562c65b1ac65444a39458f8f861d5c2c785870b2a2b148c58aaa8b1f51f42c78cf3231634d2a57d4af16c151ce4cf94732a131e24a0c85589257544432e87c30f121d5ca84832d12562cfaa84cb5723162cf2a16d1df2b9e0c8c32e87c30f1254241b7942d1dfd542677d942da6ea0cb44744fafaa22485c8478faf091e265a7d7cda50ab2267a47ed589285910be269842f1f5e23f21e9c0d507a54e469c88538aa03173441f54ff891e288a414c8290b6d4d66afb9223a4464dea186c1cf09a64d620dcc1b9061953ce1d085b6a7670dbc9d9525f839e497a86bc25321ad51fe1b5947ea9df195c097536789ee4d9aa73c2c124bd53668bf89c6a9af0ba425954d385824432772c493132d014e9a0805309d13b4e0da80cc9bc33b946f0822f1da553362e085dd0b3e52a27e5d6091f95532e2cf91faa197432c8864255805616e440c8254a97b17748d98e1904fe14b42bd54bb8b2a164457354b3816a54faa58c411079d52be2478b3ca95744e41bc83c6a94f164c51b440b80d6102c21354a5816a54026f1d25728d5013602690af1bc5527624f95a4a9370fb41f58694a91b160c71f8adea9170e5c0665485948629441f78a4aa8fb2aa48c58ac2a7ff2b1c55d954915a1381e12693ff1c0d03164ce899b018a2662a3ccc43184a120c61845d98bb25472a3bc5f30be203327d0ca7d14e229e453b8fa114dd33fe5578cf70b2633fa3b3c6510ecd51c63be87ad025d4d9e88a842b0852105c89a86950be60a72150c05105414afe32b85eb00d61a443d192bea5ab33ac4438cbca56b4d9c531529b949a290c522937f148d330627d862b1ca24ad400d92d48aef195c9b486910aee06ec94d4ca9998212446544c139882304c6248617184551be4c2898312fa185c4bd5463842e30daa2fca6108062962a27c6570b8a17ac737806b0d220fc41768504a84f509c4fb843b13f1513699983ee8f4717ac2a1835107e21e8ca3c5447886e565a21fc43f21b9511614583031dae14e29b3ca5b14c229649b38a64a85f527467b5427886e10d450354238eaa1c6c15c47678ece54baa07c40301893e5ea9789989c373e5c79f81451c3550365948887167107d6114827f03ea0ee2a04cacd15322a9cab18886a80f3bfc7af81411c75489e4ce899920ee266a105c20b0a391ed620e869885e717ac9a4806b2a82091c17946018a321ed430050b5a11242d26aac5df244e0e42665cd5519954f3e41c8797279e4ffe31583b885e713f417953fd835a1a4a9e8ce6506de1faa2d5c5ab27a14fee19f8e64a7f316e42dd854707493c462808f10873f0e7c9f6c5f10b6d4f9e9a0804f09d1489e913868e9d67051475953e18d0e22ec2db5335893e4cd29eec38d0b714f6e3cb862b2bf60ee297cc50523c9115622a92f8a7b3190c3208d1a894f129c83a843719a51a762f5865700d61a7434853d797ce162c5f25253a4a612142478c28a7a307dc34853cf8b82177c30995fb005e1a62427c645110d1e5e2ef884f0d1d1dd627b877512061e5ca5c508b8b86422a452c33b11490d3e194947d069d4a7e95d929f036e0b3a9e4c56d019927ae166895b05f1241e4f589071bd14ef626a91a2a7670dac29c45a78a921b842d380851f7134360b284cd08920e8c2614949819652322b3c53d0ace25242aa45b1816e02e42fb45a78dc216c42d380bd2765088e1118d0c9f43164430b4d6b9ad63e82663c55912ce) (q (ReplayFast.packedGroup 6 0x5644e58619803a09349a082930522006c6b185430ffa407445091b70c2f42e40b582d082b305643878619014e20bc49587d1182e311430b8c26905f05644e981590e1e186405388af13ea281430b8a288c331c3c0ac80a70872210443295b70526314c60b8a81184e080441784851ae61862432c84102b2274a420c0a708721c3c0ac88651082451450281170c312106053829310ca056451c470f82b2029c626892b1461056605388410fa22bbc435870f16062ca460581591f412ca68bd87c90d5a1f0c42788691cea308a581caef10d61c3c61e8c0f22f61f243568e7518912bbe420892b014d292624484aa925713a4148808101321d3c85c901d0c661b840b092b690d7029c21c886a82271e24089486b90d624ac42080a71492302c5378159a2f605643e14a49ab6e073c8bd87c90e061f0c4278a7104020f6c11d814b1b3524ae4358841014e56dc1488627051623bc31f91d3183d23be99284d323a24f22435c841014e219699295b70c5218944324869a2f61f0c4278c1c908345ec3e486ad10821c3c43489c9139e39d44e048698e1e2104053886910d622be126934100a64f9c00b801b1cca22843199491256d21a6387917b0f921ab4053865b130a21a451648a1815640741d2486ba2f61f2435687c30f1251bc100916f0ab221ac19489f101e227ba435ca0113fe03c612680f090cf270442789c29083029c387886708722102433c0a708721c3c8bd87c90d5a1f0c053865b10ce21ac4bd820107b621a4185486b814e1c3c433917b0f921ab43e1865b109e28044be8869849a4d0427482c10032011c11280f10b4a4432427c789109d219e9ba917b0f861d5c96f4841939627048bd87c30f12273c4e1897726460ca442044a9852652ec2544865852213a480e88510e9d1f4631d87cf89ae364a3a7c24d104e0b44b1c83f3230d1d1e2e2824d251e256c8db939c8e1f0a4c05346afac36383c350c2d70cb31734b1c46058b9a53aa1d8c3292bce221a089c3db0ab204343e840a7814e0ec408944a99aca165c56e43b1a416160c47781190bba38648d985c123f652f4908838904fe0ff473e941f0c0a4a54458910f0f86267c4cb874706520ec208cc11905b71644ad54119949a165c5b5411382261f3c08c8a5512e6292c5218a3f236219645238a511492122420191e08233029c3e7811302320b6c1008b6715fe2cd4322865f134e1f0c3e591b107b658c43c18b79021a0c8c86f8e65090241bc25542db814e1f3c089811922f61f043b0863f05b612a457491db160e186c38744a9814e1f3c089811905b6196c25482c10cb2478c28182011fa9196626b84432432059493744a985b645ec3e087610f86196c16084a9131e3e5c4cd44a984020f6c7eb810d27a10b6e8bd87c30e261e246d28af50ab2521c5858323021a267473291a516aa18d40ad8b4882332dbc596917b0f961e0c5b08b0d133e125416d84ab02322daa16dc4db09c24a1c5ab411391421f3c0898b6f16ce2cd430b8b4482271f3c05381130d5d04662cf85c10cb252f2089d17b0f861f2c3c187890c7e196c08981bd058222dc08c8b2502b3080408b83da823322bc59d851d04022d042cf8fd682271d3c8bd87c30f961e0c3b687570f1218fc0ac88af1656219c432820123b6123c58183db0a7e1504086811902264eec3508b290dd247aa0acd17b0f82420c3e1876d0f1218fc59d8aef10d621a410091db160a0f6c2ac861b0a7e1504086804327762ce4270961b09520b6c0ac48af9a5e0ca46d285588e9f45ec3e187890e9d1abe5b08b3d0d5e2d2a3e7c7cf1256228652a917b0f8629343c48a43148a213e19488a09083186c42047cf909e1f3c32d92fd134d213e3e78b6f15fe2cd45a28493109d1f3e457917b0f861f3c24b865b05824bbc1008f351fa6050c1ed48af814e22bc0e7865b05820c1440582d709021f5484384db0b9a4454214925d283d235e1948558915f45ec3e18789133e1d3ea0c94250ab1029e32d80a70e9e358c2e0924b24691d3e05388d7115e29548bd89730f921ab48d8874e915f2d7c05395110c76196c1608b7516a6196c4574b5389ae2d4a5bad17b0f821c6c57b8b69054a085c15c813316952d7e5b7820122de2dd25a9c201165f45bc4d048d7814e235c495c65b25fa25ca46bc65b014e0b043e784cf0c7622be94985a504023f5a3e8c32321791f3e32d92fd133d179e142910c814f029c9108a4d0613161c52740a7814e5444184908f295e179c6d28201091e29122f3c55912ce4b048bd87c307b6114459f4309814e544432e87c90d5a0c2452a874f014e179ca88865d0612502495a8a550f961e0c3e090830cb618141608a492c36365c425474f94a2293c2e794848cb30594a4a93b509b618a4a304309814e179c32d8659061218143a74309aa2219743e18789168a24ac5b7832906111966053865b0cb21d3e2d282c1093e413a32cc0a70bce50e4a88865b0bf2181449582c10cb21f447eb910d0e9e0ddc0de87ce8fa317e4a1c865d0f921c0c308860906f60d8c3e781bd06023f2c3a782371fb23f3c33f856521a64b546a4474f8cba1f2c3c18da510961d3a3e7c30505ae1f543e78fd11f26070cab987d08f9f19743e090831b4a3c74b0d874fa81a2d5a32ccfd31ffe4de4af28f1d01ba085c75283af165d18162e084cd12de) (ReplayFast.packedGroup 6 0x26564cb899b0c7e45fa4aac63f138e45fc4e1491fa522245680e88fb852242e2432c34b0c4e189443248e38582048c1858d8890cb15ac94c85cd2bb120f612687fd0bde27aa3f7c49527e505b62728a06818b03144ea816d0b2a164406287f911022a720b6c0c513aa1fbc062816d0a8626544f889c1251e1b542e694eb13e91fbe44087f882db03143fc81fd22de27ba089c5c10bbe52a2062c865018a00742c885870b2a044c4f389e30fde2782089c40b1319031643287f903fa03144f3916f13c2264c36a89be818b1fe40fe886502da044c41e916f0c8a197c3e187c107b658c43b0810d064639944718881018a513c5198a23141a503c50c48e39452284ca978a1e907b1fe40fe89bd22de26dc4c786d51351044e3fc81fd107a191432f81130f8520f621c898e82db1fe40fe816d1356191441e416d91c619148b788fb0cbe1f0c42789ff02da270a47dca0506524b8a471c9ad065215643c7875d020226ba432c7f903fa45bc43285910b2a262444089e113260e3c4df488185260822432c7f903fa45bc31f867d22f642443e187c90a76186c30e87890e261db4356855906460ca4158810d10ca399485e8867110221ac33e917b0f861db443387cb0f06031447180ab251e0e242e69355238e281a471c9cf138a47dc5244881939a268450c80ab10df0e249aa486b8b3e52f2433c9c9133a2854504956b0155219629d899713fe270c947838f0b9a51d450046ff854e1bfa414c631105121462cb8a788ff300f43fc89de9083190c9bf445986521162062c99d018a100c4d1483d93ae4dfc4ec47f9807a1fe44ea482f8b9e1c323fcc03d132626fc2e2824d115e275c194936d13c24b6c9a4838f13ce17344f1863f123d0bce36a82f28fdf170446347e1a8ee4a3a3e3c2a522651ec62e080c705024f723d0c583107113e6a368471271505b6174816c89eb131c91b961d09f214d431482fb09ea4142386c5890f8d1bfe2a4870c82d3005c0b4439f8a8e0e7a345c63b277919762a392388bcf122c44045e587f21ec22edc5dd107916ae2c389148a0b09d46bd4169817605a2225d32522a1016e13d805a8123024412ac7f90fdd07e6324895482b3136c7da40ff81c22142053c4c901fe1faa01ec0a704aa112c174886b014e112c1768255007a4da42e2939524fa449201ec0a70816095422582e902b24ba417e82eb05da07e432d85a5050a4d447eb90031f5a00f4892419b8a0a063201ec3d120ae09cc33e85c503360fc476d83f50b76412442e825901b6176c75487a1007a4fda0cdc3d120ae09cc030867d20a61f840cd852d07ce217482484af0bb6036c9964505832203ecafb4159814e112c17582550816056426685c5052219ec98b86230f65115631695ca8897095432d80a70816056414881f91256112c9a89477038a506a225c5c505160a4441786910d2a188c3158657276a16dc2dc85a50a5a087c7b883f105ba09640c4843121920e0212ac0a70816056412a81f90cb617ac2f9844b05d21412225c65b0be60a740e5941a87f71a4493194f90c4656d4aa2425584aa07e4053840b02b2196c22582eb05d20fec16092bf0cb61152282c2c108ab28fc894845487f70ba443082ed26f6141488a84fb01c20fea282c0e311c60c3400b95f688971a4434a926329f2188c282957d26f63304ada4427893e36f212ac0a708160564266921903f2196c9b3825505d60ba443082c11236112c34584ff0f66072c93280e1031a21bc10f84270b4a5772213ce6f084e19d42d544558b4a179a225c255014e246c32d82c1081605640fc9367099a01ac34785a5050a18b47eb900320ae3d7c82984bd1b4a0c6481e885d08f232cc69194311571095632d80a7081605640fc86910d2a195c3f385a528720b0473f92e515d107e614980a70bbe112c2fc80a708160564917883911f61704925884105da0bac17485e5050a0bf497486111db207e434782550c46043489b867b030e197451f820108a919767ec8f931d223cd47df8fd11faa036c03c805f0dfd11565e492ad0cba1f0c3ab845483f3170423683f103f1095617485c111f61a3c311862b27b60ee412a801925ee3bca22ad2ad08aa307a420c5c111f61a448f284b30c564f84782846c8897029c2058159264a134c949844b0c464b12205c65b0b0620e46b1948d0cae17ac2a1827f0d22102c2dc8675229120e641c85df0b820a4c14782970c26450c176869123ca18bc3118f0f0a0243349e7415982b2029c5818a811352029c0ac88651082080454086450cbe45bc3e1871310ce58c4a438323021a2734732944e96071c3c4bb486582b221945408aef0cbe1f0c21c886695df19144d4482fa6a220ba540c1590e1e029a435c2ed0be24d448924865814e0564420c70f139520be34a84fb09fa4492387c2e90c330934900944882b3267c05381590c3225cc38782e913211c3e100916f131e268c907899d132a26843e486570d5a513230cc159014e535c4c8415982b226422bfc4fb09fa3b62225d16723c905664b9865b014e0ba4225816d28721694a7c92632a0a056413e926529a5112e174950522be0324160857e82b30ba434a84fb0582112a053c0a702b21c3c2c885950c3224ac1498a7c8c3305643878591014e196c30c8293139d1c3e05381590e1e24ac1498a790b2e3122387c65b014e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31402185c321c21fcc95482fb051e0a0416e91090b6d0a0606280430cb6170c87082fb0502506a17dc0c50086170c87087f32552095410484d925260fec1d887b105f607148c98dbf1b3a36841dd8da50a2a36ea1ddc5c30c160eec2db43958b8643843f9839487f7031402185c321c21fcc95484d907621ec4a2d82fa8763010c06285c321c21fcc954831f038a0e561c694031db10c7e32d941a84ab031402184d9039e0c7c12a83fb013e14940c683b1036a0e5448f937a87f7031499284d90b86468c84b862312060ec427d84fd07f6025421291192c2a4c3cae743fba26a51dc1fd43b1a64a4454710841321a1095606280430cb60ec412a4395839e136404f818d036a4c941ca43b189b2027c0e7818d261e4264992891f076206d41ca82f687634a64afb927e84ab010c0628255090210743eb42558cc61f0c3b68757063e03140e7804309b2196c2e190970762566426d825524fd0ec60e794e684ab0b5c12a8408850306ec17d828105124b0a18fc0c5264a073c02184d9084646fc3de84810526219433187c3039e46fc24085c721c21ef421184d91032136c0e7865b05824a8c14b82d709ea163a127c2c12379010e06286850fa21a14127831f0086031430a9252808700f40fe86630f861e241ed85550ab214fc2a08043049e1a8433187c3007a07f43c489670f961e0c3e486ad0eae0c7c34280c50762112c30ac2e908d754143a7444b98263084a778c1c863f1a1401e80c512120996130924a84bb0a2c225424f807a07f4062825d0902093c132831f0c2a197c3e183db26de58c218fd0910c7e19143f78be284cb196c8dc424f84ba093c32d8242849f0974240803d0d0a1a8406284d3039e49c410681ef0f9a1f5c1f5824f213a404a127c5c50dd6134c0e787d72b6e49c4313820d03d6093c14885bd11de1ed212ec03d0dd650d40fe8685018a198c3e1878907b604349f985590a760c8c13284d71cca11ac2e288a100d209742de85b907e60c7a375c02f28b9099601e81fd0d42099433187c307b61e2406286eb27e6156429f85410087010c087811711ea23cc86e46eb807a07f433187c30f82420c3e486ad0eae1a141d893f30a761bac73a89131846340480e88fb11c51bae33187c30eae0ec467888690dd61fa2132c03d018a07f434286630f860f6c086961504ca492c484c0c5007a1a140e784d304be34c2427d4772c711bae8bd87c121061f0c3c4884f12121714495824d03fa0a4484985550dd633ac16b87fd2b7246da471c24d2c720b442e681651c1e338a3f4ccbf298e33b21ccc39921d11dd695d813905520b3a37cd1f91a610c36186922305ed1a861498685841200f21e2c5c328ee500a071d2db04fe38fa062c0c5078a038c74643c58fd2038c8fe8fc5018b038c06283c5132626fc36a80970df2278204bc5c3049a13a404e80970cba0204840912b12b64c54a3b83970b750f1607183c50fd21a8434240ff849a13a432e8081013a4204895894901fd1a864f386450cbe1f2435689e30bfe264c2e685cf0ffa2782342c0e313550f1606283c50d0a48bc3f4824d0c3248c417883971f651a163ba80e30d0a0f143f4838f13ce038ca88865f0f82420c4ed89dd09c2383c35091848fd3038c4df477581c61a1406283c512de26fa342c0c501c60f1426889bf049a45e49e5862913d50f1607189928733094c89540e381c616442c180c50cb60f14149877507321fa42f585430ad615da1ccc65b018a038c2c88595078a007414987750fd2150c0b48399049a407414890b905a2055c9ff43998b22273a0b4c5430b86132c4b78685073a0e64733800b0152092c0188169236e104493b47e98b0e164451947758b86134421c88e30cf515de2f585430aed18162ef9432878b038c2c889a301c6031420f83098b2a160c8fd830881c70f1407186050e1e2bbc3ba8605018a197c3e187570fd227244e1848f138e44042d5944f13991fa63e187890fd20c8c2ac820112ed1dd606286050eea26a44e1864529b1181630280c512aa247c4b789bd0c8a197c3e18757140a287c9908a2892df132c4b78090923f172c268919f0cf618a4312891e92ab18144e947e98b960e741a59305262e188c31280970b7a091c3d940e381c60f1634580c481c7181406283c5134e26442e18997133a123c3318cad0f860c8c3ab876d01c6266c21b8e712a0e16ac1c48e6f1341038e17495050996374c3f490db260a0d2c27f80e30c52188ca7880cc878b26440628605233e269c26891a30c4618a42e182e9219a3f24a7894ed0d2206d42d99089216a470c1e2486790ce0724180915e90cf1ef421184d110cb58a427d8ed88d0b027419e93048c0b27c44ca8865018a170c8bd87c121061f0c3b6863f10ce181470784e10b9a1a1416b9639139e173c4e6854313aa10ec4e24605a2f61f048418a1b138e18143198543252254b450c46058c0a4a3a433c9f110ca255443349f58b9a1ff2433d17b0f861db43c4867d13062894991853b0c36219a4f8c293132b21944aa80c5132a268c4cd917b0f82420c4ce8e0f0b9e27c42a189a093e345ec3e090831336267470785cd0b861f0c3b685b70712489a4eace0f2a024d524cac0c51ce65064597486590ca0312048c39d0156209c318809092ab03142e184d110ca468c92786290c4a467c4ca891f12a9) (ReplayFast.packedGroup 6 0x242621d84eb2485240e37588a091eb187499148f3a1020b52471ce4308e637da458d00b08e63d12434c191031a03ec4a34865846237ca430ce331c72128c6ff48078b32010c25947b59a7e2f5c10b8ac889671ed496e8d208833106425947f7828e052470644898912523a3f7c2e90e9e1862204c40928d91fa695b863301551ef63e187c10eda420c4ea45d9a3f217623dad2dd23191ec609d813d002e02d485645b1a72616c4a2c85f68e8f031c3a34795abe63ac43ca8e09029a37aa3caceb11bae376218ec31d24f51e2e243848b154d1dd623c8e4a8e8f02d414f4723a82643e427e94768de7032c8d746a18ea2031c331432186420e92346ca6102662ad2331c0eb053d1976a1d84688c7f3b542344615850a248c87c460d842e04cc75a43e387ca0f8c81d458f89a618e44b891a3014916061f685f68af33fe41f090008a7f0c2c73485cf11d1148e240880b048505b6270816c8a2f132c44d450989b6436227dc6392b7513d620184f489f30c8c66c44f589ca1464487946c897718342d244b38b820e3430944a9a94e262a23bc5c12021112e3be84aa885f37ec03a832307125192212c5a30cdd10862e787ae8837135c08e90eb2349104608e833f2349102e08e93fa83734aec0dc83c48813459487f43cf999a0ca468143c58992110c93743bb81de033420d829c873718fca5143978b824f72184cfb90b7a0fcc03842f781060214040931904cd0b863ca87d909f10a669228896838f1c8c743819480d3071c03488590189071e034841f00d20c2403480430b86031432d81c726560af410482e12b6a18a431293132aaa206414c929f13d6363c13f8dad05ee36d415983379e3a28f217bc94905f249e48a542998b8656d431288190c521364074932b2b0610bc09383b920f60dbc88c41c7818a010c03481c705c2382c2e1833d05320e64ad092c68533170c1cd83371e0d071e2e184d9227657e40e3840101d212cc312923f077211dc95c8298838f148c96492f880d3010c06282f700d210741e787f70b8601d404d8397286a1b84808809f0b86136469895fd038d01a61dd80688137136404d945480d356a4034433d89b2026ca00406980860314204806927e256ea034c0c5008610241e787f7013e0bdc26c840b0a5e149c3459099286a37ec03a92cf25320cf41cb83c500d1102e04f84d9092e34c2204c04305350bde021865b19220bda1fdc39b00610bde02180c50cb60bdc1e781fd07f60024240819529ca47721fdc09f057e10241ce930507f601d2204c3cf286a027c2e184d9249634c4967818f00d205743a843cf813e170c26c936b10a64a840c68247049651ac07d829f26764e041e743fb86d20dac82743c5849a197480f912a85ef0bdc1ddc63b1046031217bc043018a0bdc17d8b0085ef010c4588aeb162a191417b811724d10bee2e184d928ae0fea17bc6630f861d5c157910116310b860218b0085b7108488c424f8b020d8c2bc404385b60a4c17082db0526010c16d824f0b2a164432d840b1ac62b442548a7d25e21ff42e691c685b71a14127c0c500860b6c2c1865b05ee181417d824e85ef0b6c170c0c50086164498642db8086170c2c880c505b60a4c8ee924b0b2a164456892e121361f0c3ab87130666045c9f48551290d0b6e06284d90086161c32d82db29b64a4c160849f1b7a39cc170428189b2170c074924b1d460a0216dc2db00850a06a7b88610b860c1487082f684ab44f418240a98c76208a021c0a90d16010a054c0c5008602a412a828103db13642e5931701d242ac314839521c2426404f92a1031a03ec0f695f70ad61a3494c439585d2560ca7691cb0d21095605480c50086136432d8255038a072c99f82c1072a438407483c522990bae1fa83f70d29095610480a9063e0954062804309b20bf41ca867b1b8236746d08da505d6025487380ef22321bcc07d95ce85d71364074867b05fa0ba417682eb226a0a749208fab07e236ec783851706de36f21cac5c300850bde17482ed05ee02541e2913485ef13641ca86f283db03a43498691036a09f476d82f709760f2a054c0c5008607b414080a8876316946e0428189b24cfc0e2828b224a10441cb8074848b1bac6d841ed818a010c05481ed0c4a56ea0f6c0c5008602a4149809f09b206340418245036649cc1488853051644f4938820d03da1d1a122c0c5008602a404f84d9031a020c3a780c5008602a432d825524a64a8404f84d9031a03ecae792bb128e0b046fd95dd06ea418c7d440a9818a010c26c85c3050202a4122933f084a196c16081cb038a170c26c83b10b4a2b12122c0430b86031426c84250086170c122921d26710916054865b04aa0a0402185c3018a136416088b124c609142d283b1012a439c6e486f302c204921d8d1b7077509161048fd7209e36947d682450762414c28a904908220ddc17287752bb902a602185c3018a136420480a9084b189433d44098502196ca7343fb873a568a1ddc5c3258616dc128948a8763170c284916b2805091626c839d0ad61e2c1228806815303140e581c5037a095402180a924a6198c3e5878316222c2c4258b08815315ac054801302dd0e560c680fb2b9e4c1417b42818086031414082fb8b8643843f982fb05ce4a9c17387f30b8642e41c6940285f713649498629059e0a5c0ae83948503)) (q (ReplayFast.packedGroup 6 0x1e40028ffd0df63e646d686a100b607147fa8007033e40142ae82752145004e0028ffd06ee00147fe86fb1f32004c29490011ffe0db47fb837906c2400c7fc87e50e6e1cbc8c491d91dc601047df40138df63e6400991891dc5004e7ff80051ffa0db47fb86fb1f322814086814308a23d040d590b112d6437c00984d9099a05ec7c4801f1ff6021c8a183e71db2495a00fcfff00223a5c1d68c9f1942128c6549001217619c2009c10d0df63e647ff81431e8242c400892bb031d00460028ffd00220f0437d8f990026061450a40118df63e6400981811dc6004470f81411e82053c7ff80051ffa56fc73f900106ba06ac04083752006001c18082a1200a1a542ae941f1fea44348e640118df63e6400981791f1201ec0c08ee301ea00147fe804706da0ddc1bc83611fee3ffc8018ff908a2018c1838010802700147fe86fb1f32281489c8e1f002607542978fff274a053c00f8ee2802744e40328e1e800b001400991391c3d004e0228013000a1bec7cc8a0501ee075429584d11ffe174c4f840f7800a019637d8f9903563d040a092511dc5011650280130df63e6402280f700ca074a07bc00522721bec7cc81ab1e82004c70f93a502823b8c050c497024501960228013000a1bec7cc8dad0392019470f80f7225e02847718017028204e47a040f79b5a0014131867a80cb498485586a8808b001489c86fb1f32281400981d503563d040028dad1c3e050477185d5215644ba009c0050df63e640c08ee3008a004a02bce7f2001011689c8004803f013c39340139c3e05048ce8f40800b01147fb833100ae387c9d28357008a3fdc19880571c3e4e941b78e970df63e6400281a91f1206bc800805706623d040228ff71c3e4e940a08ee308c203dc0d68ff501761e9402f80d500f236b480180130246060c0e291410da6007c7f94057808a3fdc5028108800b0cc47a080451fee3a5c1fe86fb1f3228140028fff274a387c1b9900306b6015c7fa827b06020be40e983350ea1015e7fc8475003a1e9402f80d500f2068c02b9001221240142ae873b22b60d3202bcff901aa01e42888013026a3fec1d590a0802740142ae85fb0a0900160228ff706623d0402f8e9701aa1bec7cc8a051b5a0dc470f81411dc6016c7fa801303a61d4403281830a4e3e2433d900101ee0012009cdad0df63e640228ff706623d041b88e1f02823b8c02d846100ae004c951812880271bec7cc83311e8236b450280451fee0dc470f81411dc6016c7fa81a300be3a5c06a81d502ee4acc7c480f700264004002c3d7000a45047fd85ad1fe5004e06a8079140a0d5c7fc83d522823fcc13b801305ba40147fd82750dea4b4219ad3a50f02387c00e8a0686631bec8ce8f9884d33ffc0a78ee323da4e92122d311048904de07c88e0808b3a5c1d7832307fa1bec7cc8dad008a09a402d813684d31bec7cc87a51c3e01741d780d500f236b402d8ff504d2496436486c10ea61f4c206850f0bf21a8419891bb032606ac3668f41274a396c0a0825b1dc6117c33d43318df63e6492c86bf1fea1e946d681c5224a0cc472d827504b6401433d92b322120fcc0bd8ee320023fec8c18f8886633fd406a8079066109a637d8f991b5a016c7fa87a51c3e01741d780d500f2281492c86bf0d921d4c20685f9053a09a4198ca290f0904de0439505078e22b2022ce97008a005400b804b00923efc7718a3f200615441d7803f026e0cc47fc873106ca0cd42288ffe86631b0c92c4137875e00fc37d8f9906860c1c74583310aba1cb488487352002394c23c81371e8128fe1bd83671ffe0cbc7fc47a587b20f5c802910920011bee50286fb1c3e1e947a0813f22d23b8a022ca05215900468eb92f71f7e3fcc022855103c600423d2c6fb1c3e28143d28ee3029a3ffc91983711fee466c800837706ca3ff42bc80db0a2a28d489c8e968f4b1bec70f8a050f491bee03681bd02963b8c49486fa946b0ebcab492589453067c0d18f8925763d0250acdad0cf526561ec8994940f0dcc8014a05940a039c70f4a0581d63e64502814b1dc5281603680b5226e1bea4f8c14f1dc5278e6c5867a93bb18942b549d59dc237a41178ef092d3419c0099084813750d4369922b013624c2172cc9516e60a4c1728a34909f58e44139201287e0fcc84e42e596e60a2c1728c4f16e61f6c1728c4f16e625a44ea91250172213a4eac15d049a0b423edc5c525220934319939c85cb357c62782e91ada0b9416b8d6916e62fbc4b485c5049a4e7431886330c4a18ac2a482d302ae1f6c2e685bb146a56d4495816502c2354c18982451a7e46948bb8cfa8fb7313c29d82e91ada2fbc32582d70d061f643c4932315c11f162ab875d27051bb63c882a50dd912264c28acd156e122c56c8acd156e12243be877f0ef61db43e290831caa54dc2e68ad70b8a499c1c4907715861334ae693ef15b5122656c8acd156e139432489d509562b6c54d87db1caa54dc2e68ad700160e241ce8ac308764abc2fd84888fb72b6c55b8acd0fb61f1437349d595b22b3455b84e510ae2a6c24584aa847b415411e8f608df31be410449d3a6ea01a49df49c98c9e191c5fb49c789ca455c72a49ab8c6218cc08549a38032406a4cac5fb081914d6250850287f3001c1fc853492df072c06649558412243c6d543cb81de0f2a487d4df16d9) (q (ReplayFast.packedGroup 6 0x445c066827b0d211bee31c908a8dbf1df43bf87570dbe25946ac81528deb3cc471a4693837a3bb409f814b1e92388c95d92488327064c79146418c7217f40c08bc5022e4c7c3ad88230f1a235c5d345fd95ea1f444d945a7840202ca2cec48b2755116e33c94ce84bb045c4be4121887613ac8b9946d0fb21e243b6812121fd063e3ae86208153262456c80a915ca010c54740a994ce294431c80a90f9e2ab2054c0a9031e043412e8a8f14a22b6453e8a9d15a20ca4248845b0ebe1c642fe9486831f1a4c31d898910462a3c53e89890d26135c31d825d0c822b940c7865305d253b4348859d0b4e45740ae818a831f2aec5338693131204cc12e8ad114fa135c4a582a50c762b9c27287e305ae167456385031f623af41578157031e3cf2320c641151d02a60548693951e1a4c53386f515ce09745568ad12a262aea37aca8f155a262453e86530c72097456882e929da167426d8ac7022e12444168389104e2942366c6452a491b0698492148d7b0dcca5543978fe60e5a081c10302751ade2e091a88d53021486b461980da397a2f3c6490bcd0f361e694b08bcb18ac9f045a7839e1792286c5430b4d0eee29e83292265097630c8a8e84371f343eb8e7f101618e426981cf0cce0de43ca811b023a1aa431a844304ba086c09a818c84bb1f343eb83eb24f2143412e961f07751aa626981cf2766119230cc98909a61864349cae50c83010c56c4619ab9a29422fec1fd1255176621b933d2c25063e2ec818e8b6b57045f045ad82823de2134c58904d101d61ce8eb9234e01d22ced3b5096a05944044421987a0afe53b859d08423104ae482bf22c606022cecc3d0b3a0afe15f8c43223e147a2cec181090e30a22acc5930402156499882b08af33be43358f148adb30040218c3c8a3f10846208b81187e193c29e8a77042e147c0998c288a3f572499184f785721c6c3c3442198020a4c5854413884243fa15fc0431801095670e859c83bb4bb475b417b842e05cea1c800482bf173c2c594ea826b1f5c43c95b48143057c0bb825480e30284038849d03b902860b982bf00e2587405081dd098e0ddc0bd93c2814301c40ee80a1026a188c0b984f7098e23ac6c9829a826b01c4b0e9329026a104c2b68ed6882701c4b0e813509ee1a4c994841303663b5a209c6270a3e13dc26384c10b5256d2193c0d5146901c60b988ab00e10c369df80c526e901c60b9932900e21bcc80f407181d613dc26386930d2a18b413e84bd07e64ca427b906d00e252e44964173864e15e40b981cf132105ce0b9857909ee5874209830d0d29104eb0e85790c1609f492d430d885644d20b9c57909ee0c9c26380cb017203242d6961d07ce104ca4d83ed061a05ca2d6c0c909ee0c9c26381cf074205ca2bcc4c72652364c311813505221eca2aec49b0aba2d7424d855d0c761f3c50e455d8b5a15742bc82e90baa135c30c4579893618ec3e789d08abb157424d84810bfa31e42da85788bfb126c24b8c8c8b5b16b424d849716c916b6240849b0aba2d44486877f0eca54bc57e455d893615743e885ac8bab18ec6c945ad93ca1c3c4e8455d837a126c2ae94f5164515e663c952f1739157624d8b0e8a5f51dc498452baa7a54ba294c7ab0bf914263eb87cd07fa1422170c3290a7a161487f87bf0f120b82288c653093a4b4a285d5fd22d90f7e882955687bb0f7c1ee83e520c10f7e82f83df20d114161188dce89eb3a5474c822f1ba911d6b028fd488c322c411788e288bf52fc5b74451921e3682206c90f1fad0f1e8db87fc87832e845de8bbb09ea2eca1d5c51d220650f21add34f28790c36860830d0c5a23ba06ec0dd10d10d3610b8004868f440c25543438922222219ac49b0e110cce76f8eef045e379a198d5f9227641ea094d4f902510be608b89b521be2ee2144c8b31c79060659d8c6305260602134d4391f8d06065538bb7051233ac674853d04d2318c67681812646194c3c38c1d0f260ba4999870c851309a459d95cd051213344fd428984d22edc2d08cd1026619543368481167633742bb843b19e2574cac685cd05110a862e293ec85131ff460e426999d233bc0218c628353133487241939c5a380a0c0ccf119da2a9c1008ceb12ae57d45db417ba57639fcaa184be82f3134426987f882b312a4517413589ee147c144869282530a74890915881ef3cd470881451f2503d666984911a21022e9d6830480cb05647dd906a80c70fdc1f6837c80bb19044e44057800a21749c240479e3e3e0c0a19070808b02dc13e93b68083142c281401fa4c2505406e4013a1020b4a008c5970665001637d8f990026387c13480111d2e004c70f80d100ba01e40028ffd0df63e64502852f003e07548f38193035a06ac8008ff51e820dd41ae836920063fe42bc8ff708f20c1c1a3915b0e7e1b3c35e82751cb638a48028f910c16077a00fc0051ffa0dd41ae8369003e182c7fb8ff92006004474b80131c3e00d406890051b8a4fdc39b401f800a3ff41b48ff706ba3fe418383752006007437d8f990a5e004474b80131c3e034403c8a051b5a01047148f910d42016c00f81df038a3fd47c48e5b000e05dc8028ee309e605040d380571e8101060088e970026387c01a80d1000a3ff450286b50d6e1cd436092bd011640141d383ed0861007e00e8ff900223a5c0098e1f01a2) (ReplayFast.packedGroup 6 0x4c0c2c083e9201a3ef42899058865b349c5e78cdb1a32163410b8491202d06e6149855b0b4643bc32982970962134c26690bb0cf250e40dc87b10ab647cc85691690036491c1b0832d0c164032196c4b30b1208047f68ee102863cfa0dcd4e30b46156c14b81b926163ebc05241b98ab612c426b805305fa0c0c87785a32872134c317820909e206e495d82cf065906e621e81b9040203d2196c92902e906e630c8e011c46085c78e40a189a6073c3eb818b06f24aec3ca4053a98a06e40508053078219c4317862d214e02a41968737042e2fd45e58efb0676048c4058bdf09ca2e1c82680ad21750cee40d929524510cb6a6280a1015206e402986710c5a220c196881b28720d345e5848717790cb6054817b1796122c5ef4219a86a4b3a0dcd0a90b4606e40508053110605ec05441b9837202845f341b9814206e4a628afb014206e4a6290a70ce218ac3178883078a2e1a0dcd0a90b060f041918053065a1e4438c948704020284a6280a88143014c854858301420c8c0dc85cf04320cec2fc80531106429c0bd8985149a202c090433b8372014c2e780a12152160c21f833b1062136c27284eb17b62f4c263947e8677014c0dc90a90142173c191858304331ebc87f41b980a6429c441821902f62b7429e8abf054a18e44c681331016295456a95bb091612942048f5b03722b2a10cd0a717d6014c29e80a1064642a42c18553214e2f3c1e0821909122f8a10cc7890f5a1e3c3ae896517820cec73a8bb08143014c1e086710c5a429c0508219179e2fac29e8a6b26461e3c3ae848917c625945e0846509ae26f2244c80b1379086602980a1087e12241e086710c5a0862244c0a100a619c4315862f1106429c2d380b3066e0f1452b443f94ba169c5e34219936a202c9cb8bdb11f22ee20b6c257059904862448adc814342a4338862d0142014c1e085830c7a220c853817b024208649b29295131a05b44bd4219931a25fc47c897c8243220c33883c100a605ec31680a10c7a18bc8539439000a018410c939702422b7455b88f91551048631c8823054a0484204cabf154225b455841218a7a02cc10181210f3610248b9946d060e100c3ec8a97106e1ee447c843e8243143c27295d1015a29ca050c0530ce218bc3168883214e18e40bd80a115aa2ad4566898314961084add80ad1532048456040a18c5a202c40d898d130a0a944be897f086a0b84453897b0a4a5062029c0530ce2220c8538a4f0c5618bc1e28a7a80a719c4315862f1106429c0298af9078a2e12029c0530ce218ac3178883214e02845b18421078b0a4c80e928f23fe4a42050c3c52152160c10083c107b61f64050848b00a619c43178883214e34945a695cd0e76442c11184cd14191cee16b9291185902867e9943507823bec02a80a10ce218b49cc43c58142014c1e086711106429c6a48d1b1ac213941e2904d21764a5447c8cf2878b346c2458d48814342a42d180a10782220c5b8832316d22be452782a50ab1028631c80a1078a520c99795bb02450f1605090a906e60f148ef813b041d0f1602983c11106429c28b83c4814319c4945862b1106429c05095cd0b8a13241498778878b140c1118efc8143220c02983c1214e032419f873b0fd60f14a44816501411cee28182232b9a118c77e405380a610e4338862d00a6206c40594c50782220c4b9832316e226dc152855916d1014e40588830e7627fc40583c12152160c33888830ea2202c5068435134214944f78329089a07f49f380531de91d464418a2a8e77202c44189cc889b0ca4aa8845887830f04226888311d2215c1e0844d11061cec08b8ca48e770f04226888311d2202c39d90a9214e168c08b8cfd19f2060420184e509164114983904c878342a42d1810d0ce218b42268883214e20743f58223240a55dc39d83c1144627bc50c8a3308061cfe21d859c8e771134338810d0c5a220c08b8cd52aee2832226c44d022e0f0485490a70b461cec6698aa319b6335c100821712ad1cee85485a3089a19c408685830c7a18b4abb881d240a1fac23483230e7e283c2098d1102da32c2226c88328721cec2268117078219c4086862d1106429c002821712fa20743f589630a065744245904c889b045c1e08671021a18b4441880b2aee06042729439000a085c6ac848b08991cee08b83c10ce2043431690a70e7e55dc39d8ab08e7f0f0444190a702f6263239dc2170e6f220c0b94733957621cc68e444da38241321e0c117078211344d643c18e661134a628737110618e4405811717662ef40c0848b17720f0405995bb066d1cce2268883022e2eea226c10d0ce218b44419577136e19c4316810d0fd6481440e84692aee1134a6287370c7a42a44d98323214e04344dc858302da2e8c3998409175105b62e7840302da436239bd0a7137a429c338810d0c5a55dc08b8bc08e67139426e8bc10fd62f62398c483089a18e439f873708961cec39995bb0e611cfe149873ba74e2bda39bd3a717cd1cce73f8483089a13ec09193751d7604cc4da444b89064ea49d3875708962ea2398c12326ea3c62397d01f1ecd1cb626e8a1e8e4f135c0c592bb217a125c3eb836d0f2912967d8852b094a1d9a302c7270b22181497547278e4e4f5c0998d1a8e4f161c2c593d70c0b04cc39940678c0a0dbc07080668e1f13f49fe96288e1b)))) (q (q (ReplayFast.packedGroup 6 0x19407a84d7091620ac5318a61039e1f343eb91cf09b60ff4054821b22e64444535426580ca03d488f84d7091604cc0a481470d1a20ac5318a65039e1f5c8e7842b0e4e02a410d91690b0a3832102c6931f39080e95d8103059d07a6326865114c903d642b80f503d2246c95d8103059e29ba0f4c20310ae03d403281e909f618e47958a43040a02a43e782a5106620dc3288a95086a045c48c86dd0e3a1d8c3d6815521fa0ae423e847f01ae066413883e10d9e3abca1485fe840b215c0f480f514860994102894d024a0efc54a420590ae03d4879826503d2006c18b8a95022e3aec4a3932f03c7168c8ea40f58c72078c8d6820503c6099442b81e909f6006c0fc90f30b460a5c1a3894701e90d1e3ca913902123a149d08f6b075a395c7ba43178c7246b2102c1e304ca215c0fc84fb0c7246b409282050f29099642b90f309f645540158017005a42dc8ef85a323aa081614b90ac83f304ec14985d883c713ec42b81e312364aec494813b027a252c73f8189005a502c06380c90cf2504c72883a5243d078e02982fd03d213ec05481e324c645540fc80071efe215ca7c930327c603bc3918a4f0b9e29520fcc2091e761f5c7bb84031b49078e27d81e91e560a4413281f91e760c5c34d8df9068e035c131825b1d0a3d4404481e304091a6e084916921be3aec08b8aa8862f13ec148820303d2019418b9139021245a474290df1ed64e84b0a8329075a2a942958180862f07a427d81f91e760a441328f2b1eca37e406b834704c6096c7428f51011209b40f18316868f13ec3ca81e910ae18e49259203276a520c99781871ed63a141d6869b1ee907e6148943503f1099601990ad1bf200dc01a8f3b04be3a12101c1e910ae01945318a590dbe1c1414982650152080c1a38f3b04c2480a132c1e909f601943828f2b10ae1b7c1328a59052602a41a3920304c63a140c880d3011245a43618df90d7238a21a3c4cd09ae134c52f8a5b14c213741a393208e0b246c95d8103059e295a36fc209066e3cec09d85d9802e372a132c1e9016a04f41328209066e3cea132c0b9016a13ec8aa912483d313ec8aa81e90412099405a80b9224909960f49435041204ac27d81f9a3e61e5413292ce83d3019427d81e903f225c42ec41f981de1f5a0f4c065026604ac27d81e901ce0a4419b93ea83d313ec032813314c6215c52c868d03f245542ec82930152100c0f48f950a3a0abc36f8ec92496047452b825b2a360a620f4ca59027e05143828e470862526c1f583ed03d229aa382c10922d2437c784832914b51766099812b066e4fac7ca9169027e104a0fcc1f901520a4c51e41f985ae019420181f914d60ba452b441384123aec76e834f82660cda032c06510ae1c12032c065156e019454b870715460ca408b8a5d054a18e41a78abb21e6170455c864f0a7a176455993b512fd0d3e0328a970e0e2a8c1a793e515710d3e19481170b0a14f47668413069e124455f944700e22ad2383c0650e0a135cae68a468e0b01944bf4701859e25da032d3e500c90cee19d8e23028e37ba19dc33b0606186219dc14902a24f4a032c06506762832376c589286d0cee03289af141616244cc833b0526283a0e3c1230092071a360c1230961190609d8017282115e6016813b0f2915be1008b2c8a4b3b141178dd88a13034c04485090d7e01860308e888a27376c76e81511d8514266ee8eed02a23b1227dc30300a512c6181879483e708b40f987208913045c4d6445b85a61c1c168443f9c4605340a18e03233a37ba204c20106520ac438a87170f1a1f121a1c5430ade14b42db432d8f5a39d217ccbed1aba33e410081170dda331a032c06505f20cb42c185a11a3608041a183c590ae32ca1a1d5cd12e2133426b8d131a12554c66a432d85f2019433691110c5e18ac32a83c518590be603282f90b422d3217cc0650cda19545a641b984022d2a032c1b900ca2d3c5788b4b0507163419d40f5a9064cbc8ea40658372156c029863900ca44e407a866d222218acadd90c90606039c8eb93a10322062408490ad0cf2116c00d8e570b6e018e031828281eb156c029806522721b042c1866706f20d9c6a280f521920be201cc2d700710be60dc8583065a1f5c1b990df05f20cec5d9811706850be61b9913905f22ee49b182171dd6403c0a1814d1e8e449c7cd42f98812085c5d48bdb05f2124420185788813045c77580011dd23fc4773423984022ef432782a5042e08e21e0d5051001019603280530cce160c0dc80f50c8e0cb42e783c1178e0d0c10081a1021a142432084e11786045c3f58bb28783014c0dc80650b06199c07a832d00720cec16b89270e9e30aa1a1c5cf0c8e18e45e3820107b6142432087ad10460fbc5d1432d979634743998217040210cc19683db0e0208da196c10d022e55dc66b40f5837203d45e58d1d0c9e0a9410b8201047308e44b340f58c7217149da832d0676348468384fb249656d465880f519a63444a3881171cc50cee10b82a50c9e14f4100932304731e1c3c8871b0e0a1c6415c82390282521a196c639178e2f3c10084fb249656d43208ba306862eca032c5c50c7219b4add91110372156c02993b5249621dc85d830305fa50e4145832d00ca2f2c1108cd71a2a085c248901480cb16342e78065178a085c7cf8e2702a2405a032c55b00ca) (ReplayFast.packedGroup 6 0x52242334029809a01949f1802909a6133c09180a100da1ec40818047222218541b3813504024dd4515860d1369087624488e9042e04cc7a48f451e8639e41978f46826b048c14c40478052040c03280a10f6244e403684cf09a6048c26393e300c6013402385212b120424856801b247a22ec14c820102464dd420a89ec808f014c050804706f20c0c29b40478052040c03280a10f6201b426784d302464f8c0268135018e0724115853707fa10a41b08581043a0a640d3937511d214fc2c48046834f228c1188eed08e222c209ac66d0c5600a433c80a1098e018c09a8429082e10ac856801500363b5c34c9024832742e416741358cda18ac014867900a6028426380630a6e0bfc0e890af07820424ad2801b1cae1d22081d1d7014302840298653271a00a426784d30d81028601484cf09a6048c0c98265032604d401484c7099e134c9f180530a6e10a420b82fd024602842bc835281434274a1c812300c601340328103075a02841c1853f061e477c09d4103a13a014ca1c83fd024601342c1866706d6040c9ba848911d239a429f830b0a5220ba081c063009a019431c8de10666069c18792bb0206190419080010a2612dc35285250a120f841ee430fa6e2118423c84711d75064e01484cf09a6014c8ce86c0826b014c1818063005204d426785210dd61c240f3837e826b131c47e867927c614dc214841703be42749fc40a1824640344748de720e63bba014c317061e13ec2998539239e014c05093e30c7200a433393b3026a50e417e83c106360d546c99263236a4a54091818d02ca064c816804d00ca014c78e833b01ea085c2438c2083270134032902d1e3a064c099822f1bd504d618784fb0a72028431c867b10f2013c3ca4029861e00a427d853908564f8c031804d0c7219b48ea862d076e119c19f9439077a04d42e943bd89e22cc427a83bd1b9a08cc74743bd846a14121dbc0a100c64cbc3ca430f861e13ec29c842b00ca02849f1804d0c7201b489c926b23e60de445e96151b26506414c43ada8720ef2014c4fb0a7210ac00d90ad014200a419c94830f29086e11889448053006c27d8539085642b4187802907060d541a2821b29050d560508794863713ec29c842b0a66473c02984fd288a04a2187c4fb0a720284187836106aa00b400d831b27321e521d2cddd0462376a18bd5cd04110c3e9f181e706a6105c29842b38456032c4014299a6e212244749375042e1bb20d7c1af252d071e78c8f7b027e3eda031c6fb00c502868ce8e7f0a65018e031820927ca018c42b81c701420a642d185c71c4a107c14b95a5248e0fdc00d90ad11bd0a66029943905fa0194a0c9263027a07a476e8fdb1f863cec159848884d3550c0818636843b3c349ba8e69061645cc4744063838e018c8eb820380a650d409d84b080c7573428b85cb10ae071c050804d00a6087489c87b104ce0a4c17e80e7021209a4031829906ce168410193750912509c43988e884070194281804d04063c3410084b2853319b431586550b6e0edc92a40638b661af4336865500c509a688890f90b661af210ec5170142071c42b85cb043a18e4a52850704cb39fc3ca421d80a60874124c2fd2825087602680530492080c10e82010cda12cc19985710b42404c1144249a6ea122410082490cda509c43985a111d1092624486670caa23a410b8268843b1954329804d04060804a1c84b30665080e0328edd03d3121c245818083cf0fd491e85a10f75071e05088570245028642b80a082a344e48c491812c220632050c4d511360654494911f038e02844c780651252268c114848b00a608240268065060603d609986191bf102861048da50bfa0194029843d02660c0c790404d80ca03d4026848b0142260c21c8972809b028403289750266013449489a302a243dca0c8f3a82a3028402680f5251625dc3db88ae809b014c0508975054a019407a87eb1302054408a810f03ce260c97784cf103a429431a8447009a1e5417f81c902e21c020f3c1330ca21fc43f6952f094a14ac3b4830f0d6243f415c827103ce1a8c898821d0a7a26120a8c7eb130225d40998ebb1cfe4bbc78c84dd130503d603280a101ea25f412e8123287a1d5438d897512ee04cc15290fd1d760b5c10140f581420194243897c8143014c03280f5090e02843c5883b09a6073c3e687d72722473c21593e309b60ff40548aab02a2520c935923d03d2063498781b52b9e454c1c18aa90cce45ccb0f8ab083d3013c2c7415189a6252c0e7961522721e52050c06501ea122c26b911f03d2054423390df08660c8c22e858301422b345308acf0a7a1f1a0a8d0c9023a099403280f5223e122c0a8884d14ca2b3c14c82a50f9a136c10d866d222218bc57186ab149e0b5c53d8249059905460298065023a03d488f848b02a20bfc0e7817707822b3414c802f20fa147a0a8c31704ca019426b894b2496047407a911f03d2122c8aa9439053200bc1d283ad086610ec2378ac102a20c6491e95ca875b2b3429e810d075a52dc05487110b923694a4343ad8b0a0a9429e811d077e0eb489941519e5205446fb43bf854a10cc45381fd29c245f421043ad86464e5a1d2d155062e099426b894b01ea1f349c891cf09b602a410d866d222218bc1a3858515ba0a9435582d7149a29e4ac09124868f37f40a88f2e862f)) (q (ReplayFast.packedGroup 6 0x1aa40094027810a021c05e80bf243d005600a802681832794032c0c513bd01660178058804f009c03240598b8a152402c40a78b8a08340f7805984960162032c679041a4df2031c08707f501662dc8e6b0b79014e00b805929aa46940b8404d9c9a1fdc1a340479b1219ea01fd58b1cb234a2012d3e5008e43240328047014e44441b3837906e61854014802503d21ec489c8063009a014c10e80011d763c547768f091e160a1c03c8131026604b406a83af007e0f541838bab0422085489f405380a6011c0538029018203d417f80e5038a43e41e0947681eb194c89c93a1031252940da90ad2aba457400b8ef28183014c12480a78182014c0328029004a07a402387b12272018c026830326ae432407a93a1040a140c0e380a7044603f410b84e52a1903d6023805301ce42b400d8065009a00a401281e902120bf41e090c926ae475c18180c10f6244e403680630206071c07a836106f252cc0038135023a069a07ac05300ca01340318029004a011c89c87b103d2030417e93572192039c08490ad0036040c019830301ea0d9c18c93611e26041408ec30b26ea39a4474858520b104160008f1527ea0f4a07ac05300ca01340318029004a011c89c87b103d2030417e93572192039c08490ad0036040c18180f5292d040e0f39307250a087478d80011d763c547848f0b1e0609d41e440f5843a160c9fa80fc8183170402380c10b06444414b90ad003208a400d8065005200940f482930f6245a4209804d0c72491c1b080f50b124dd49da85030966419207ac053008e0194014802503d20a4c3d89169082603042c191110c7223a49da850304460c0c0e340c180ca00a401281e9008e1ec406081330b463df2060c8810b460194014802503d201341498f1d1fd9028632882a50e79011e032804d01ea160c08181050182014c0328029004a013403180a101ea160c07e8103020a07a429e8201008e199c11c93230f0e1e3c3c8878921061e0c38c9537023a302c5d08cab03e604cc10b938d1e9104760328029004a07a420194710a3a391c5e0814b290d0416081805300ca01340318029004a028407a858301fa011c333863903d204745dc8ca319ea04cc10b84031eee0414807411d80a6019402680630052009405080f50b0603f4333873109b6139408e8c4929da359208ec06500520094a1e87570efa1d6c3568053009a018c07a858301fa1cc427281e90cce0474626812f181d04760328029004a50f43ad86ad00a6013403180f50b0603f439884e509b6199ca768e751989040e0298065009a018c0148025014203d42c180fd0cce0be40818cf30896136c2728c4729da3582081c065009a018c0148025014203d42c180fd05f2080402381e902062eec6528c210266100c7bb8fe5257604f422d825724c5040e1008435022e4d7c22682a5175503f60c0843501fa352465e8201022e113207ec64d01822f6ca1e82a50266085ca1140c1a9421e3c3ae943c808f03040129435259e018c01480a1296604f402340c180ca014c0318029014252cc09e9257045603d41af8025009a0c0c98183eb03d240b430c80c10206118207ac0a1004a00a4031805301fa03d498183e90706477cae784b081eb014c0318029014203d414882fd078219b4315838511be0c6406485c50e9103d6a7c80f482071dd46fc40fd814200a4031813d019203d698188de814f08842c682228143018c01280a723be573c05040a7814e00942d191d52906011a053c13b005a078a012c05306064f9401280fd21be04748aa8897272e029c03284d7129600a402694392b9a1bfc0a880f5205903f6094805301fa0dcc053802500ca135c4a58029009a18e4181902d1b2603d678e8da5091603d207ec02508ba55dc864802508ba55dc08d84d723d20ce407e802509ae11748f4866d01d218ac31780a70052018c0298639060604a4077922b22aa10c4a7c90b704b607ea07ec02509ae19b407486550c5618bc05388df070a032c05c90bf020607ec12d91b10539029e01284d7062d009601291d7004a1edc10140a18276011e2588052804b02840238053004a029c07e865d08d2550c2588029009a0194029913906f20d9c132820109660c0c08f81c684cb0a647f38fe11fd63a4c1978fde81fb432427d80651252013401280a7008e40b407e8201005212cc060811f8916288207ec9a304490286023802900a60094053804d00ca028418182fd02524f9419f82650566047c07e80fb059e40b410089ca856702840298129009a019401280a7008e4f9401484b104cb24a4132829994121394396426581820ccc245814f12c610fa094d3e52871040e15986550ae619b2050c0e70211011e012824900a50096029802509920bf41e080a1005e006c1a280470c7d02860148025099242ec3368053294a140c17e80632aba1a5c0f380a122d2118c1bf40a180ca00a401284c9217619b4281805305fa43e430485cd00c655740da83c12982160ca5284db008e11a431a819302060afc4e789c109160282081ca21091628b44f680a188061802023c029217619b40298e7f06e612c2012c053005218e4012862d088619b428194a505fa1b5c87c402580a6011c01480252b9a130c31c82fd0cf64a4c2d4926321f249ba012d1e908ce047c01280292176140ca5290ef2b9a04a2023c85f23d2) (q (ReplayFast.packedGroup 6 0x18bc09495751712010c5c141298ca604a2082c65728720c1407e8653020a073c0e4919d22be358c2d292e5025326ec02189b4820b195ca1c80050ca618f408284db0d2a1734094812f052604c40a895c50fba2f7a0a8c151159e35442cb87dc82a30d34054858b0fb904d66a48acd042e2f6a098c12f0cae50e408283050526195c32980050252010c0de919d1ac616949728bd3125e2f1a097c10509b61a5413e830501d6177c14e412985ca1ed42da84dd0251041632b9439060a194c082813514a6195c3299439000a04d418281bd020a04bc098821715f904d618281bd0cae50e4082812f11ca0c140de8657287204140978131026a001410b8af4826b0c1432b9439020a06f409788e5149504c632b865305ca2d8c4978b58825f50e4096cb4d000a291c10b8af082532f341a68abc820b195c1498129008604b40828d1a825b04a40de8657025a23945e88ac1069a34b2096c12900860a4c0de8657125e04146a441298526194c32b810505c9047e82985612075041632986571ac61694082905305d642ca082c6530cae358c2d290530d0e015a07ed50526a102fe55280bd9836337c05e8ce50086318205eccdf0402164c31c8bb5054a03f40c08c61199e194409989f9104602fc0828ce10caa168405e854319ce140c13494671f010416849821709ed03f624e802518c102fe3198b39120624aa05ed4ed24f2457204dc3eb1da501fe12685ec80fb1624a50407b89b2170c429808d013501de1e19319032203ec470401380fa004c02180bd00fe01ec009807712c245ec2c180bf095e39b442340778026227432280bd0b8201ec03e8077116a535c8088867121624943d08844817f39cca5e40bd817a004c082807c817b004c03e807b017e010c05e40bf8026190c322889080ff01fc03e40bda64e211a03dc07d017e047c03d807f80fe010c009407f916a205c22780bc80f71f0c3b6801300f601fc094804301fa24d2094c5c12496004c0218816823f004c082c04312b102fe03e8013008602fc08280770fde22d2082c0bf0026010c3e0908300ee22744b08645116a093440b810505ae1d3a082c68325ea17349a484ae817f004c021887480fb218c46e8013110a191403e88e700f601fc06285910cbe1f0c3b688a903522354256843b119d01f6402807d09a6218c0468d9280fb004c00488dc80a3120ca56401380a2004c402407990b2381a028c01311da004c05f88631152215c08280510c7201e408f86532a1e0c84126807d0592385208fc11f00a204a4007959482530144082807900fb13a4b1c85af120501e6028807900fe01f41268e9a823f041402884e9023b0164936405180a222a207ed2751215014607e80510126026403b8101a56e093415482d105e214ba07ec09f01fa17244a688c311e2231446e807b00fe01e40808933030249d419488b88203235403d807f00f24aac3b8874b076a0ca446440fd813e0414473811d11b201fc03c80fd0e8a040208ec0510126026446c807700f601f495b85c50fd2093431982a9111e3ee47c582d106123d547c285151f1904160d488a882034a0446240fd91aa1dac03d807f25563022028c17f2b99004e009805101eb127401240bf889e21da028c81f002601dc028887b2b6e189448a88be80a3004c45f887b2b6e18a4948401380a2004c05f893f089e03d448b924b103d02fe05f80f5004a01fc24d88ff0a56222a07ac07f00f649d43b78759264102fe48e80bf120a204c227924a817f0094240863900fe01e408b943d0eb61d7c3a586e3112a204c09993a71046054c1d988f680a3004c4a7893312420094240807b0842014444c865329da136c98d405192a622644908025090201ec275931a8027004c0288639017e113c9da8815104a2044a8987fa817f18e405f844f106902fe22793b51019014640f8077117e34340b2887b049a24ac95b8e1500a2420205ec165099a01dc03d807f00f219eca4a86291b3235f41f880e10325004e00980bd117e0ba425c881f02ca568c3f382d10b661a4205ec44f0c724ed441a87fb101a1ffc32994ed09b64e9c4084013929e205431c844f276900260218013001203d403494fd0f8602fc07e8b13017a2c5207ec76d00d2031402180fd17f206a40818c5881fb1db40628043017a2fec0d4810318c102fe00980f500d2010c62d80bd0301004e07a848d008653f43e0871b0f861db407a80c500262c6c5ca81330d9a0b5c2108827101e09341c48c7d017e10eca7440138f821d8406280f5008603f4009810115d654bc58c4101818a010c00987c30eda1f0407a810302022e4a081d549010a41da080c0c50cb6010c16184d71296093438d80f529f602fc0998f4d054a1b3415c82d704da08fc41396390e16087c2e687251eba471c27382de81fb031402187d1160103d602180c5162e03d463781a917f903d6021806918ae128407a800918be3dcc9ea94fc81eb010c6388b91162e426c3e0908317fa03d43578c7a81eb010c0628069162e31c462b863b09ae12545c8909b0f961e0ca7d8bfd01ea06fc0e087c90d5a0a943e088cb119e1b5473d8c7518ee14f42c3936d22de12ac1f786a706560c940ff84df0ba2110489f40f58a3a45e463b40bf85a20b4c16b82a321f9004ea818012817b190c0808485223502160ab83890fd1004e2058d0d02ca) (ReplayFast.packedGroup 6 0xe2429d8b1501562fea0b8c4dd0b39004e00986fc82db004c89f40af802602ba0acc013218905464ee834a82630ca410084090c3a187c2ab947b08b104be9a382e4820f4c4417b40fd8b12159a069c4e109d62f12050c0072259022624c802480bf009415d403b803a00ec04480a11a86017c24e80d281bf1e3403e405f80be34da069c0251905017e0698d3d0a7a320c0128ac70902126c2c48d0b19c61efc5ea8cbb0266017a069c5a10aed028600e803b0112044469c80d30222170491788c705ca2f5ca6880a081a7044464285c10526492c4cd40a190e62b22044c0a10112010c50b80431a0e512c66f894d16ad02860448c39127a1fbc5ad408997fe022405080691a6d028632d8e7303ea01a415e80a08113022458c40a197a634d41a68ac28113381c641403b803a00ec04480a101a6037c63f8bff01fa07f48b786d5190103f60bc85d502f216444ed933f2b5e0b0c2e284e91b26370407480e10c4a36f41ba870f0fc1037e069800918fd034e06880431869034617495050fdd0286044801d007602844a087ef1875028600e803b1909022658c801d00762d740218b5680c30bcc004405f8ca64e3431c882300c2048c08b8ebe807700ec02f8029893a00a4288405f8ca6017c63e8181004a12046828bd10842194409994ed09b60d6a02fc05f199e2acc08b849117860a949af8d0680bf02fc2458653287a1d5438d805f00c215dc2fc808929da457417484db036a4e9c168926304ae24ac4d8408996fe29d40508c3680c3009432985a10cd6185437b800516fe518c53a405f822e2a245c982a526be31fa01dc49b004a18e44ed87cf1631007601d8d47003a004c5ec82a50076351c240849d0936343c6998ce7275219440998435022e4e9c48c875f0eba139c27186dd0e3a1d8c38c862102a6055415c90fd08fe0ac406b82710ac61a7a01dcd3b0086321a00ec025190d0046aa781228003475c2e29139052242b40248109003a0034149826700020ddc01d805f022e00440ca90df007a056202fcfad029a413a008c01119fd00ee77f8ed1046209fc0024001a2720a4485680490032042400e800d052600ec77f8ec71da23bd40008ef91ac608c42a8925901a60ebc2ad80051d161b2477b875312ba2654780403ba2720a44856804902120074006803b114a0cf44e9403b801a00f401d8fd727460804661403b801a0a4c01e8d630ab6045c67f90111cca00ec1b290df02b100ee1be855d0a0616647ea8ea72076411c81882011d15007602f800d052602a489c803b05220a2c8eb8109215a0064024801d06c20ddc0308117011200f44c590df155d0226076819504b901867688ef51df6154456d803d092a124c760841d0eee060200ec01d060a01847688ef500023be42a885fb075e3c0454d8f5504de510c5664061822e018401e898b0db62aba030c5cb114a0cf412e403b80be156c7d6829122723aa408490ad2066012477f814d0076413c361837706ca456c82481072079017e89c805f1f5a3aa414890ad002e012477f814d027e00ec8278f5f0d8a0ddc8cd86ef2092070c829405f801a00d61498d62801b0a4c203934b004a120401a805f060a50e414882d7000a00343d8867323ae42b4024806101a202a2030c2311f263cd409f8ed0801b009424e866f00be0c1416b828b052200d401284810c564d2c2038293011201840098293080e4d2c337862b006a017c148828b25da0224a1c8005004a443411981df04c2097c7028dd11be20034715819701a638f406f85fb1c6a0d741b48e3109e638ba06fcd2302662fb2044d439000a157c044910d0466077c130800d1c79022604480a881a30184044c585024101865328ae315722b3c09987e309ca187c8ba405f8cde0a4401a805f00c20984315934b080e0a2c14981df273901869a59439004a101c149910d015203d4090849b0b0a2b8c55c8aab159e045c2f3405f80be00d4012934b080e18e4149837125da50e48ec918906ee126c3398365051601842e2808880c300140d790c30bee015c03088e91da23bdc4328ef481130c04002801d038a4ed493285031a820f449cd90291faa40c481d8231229d018611e90351d56412c7f8903e80bf44e49a5943900be097c886405f880e0a4c9a58035015203d431c805f038a04842c2898680bf037c02f81d4806b00d40a8813125da4944a03405f830a364a01ac01326960544a1c8005025e38ec09892ed1ebe017c012840705263aa401a80d105220a2c180902b01fa09c40d1867302da071404491250d7e0f44030416d9d52479c86190530bee015c82b835706ba0f949d1873882a3004c012813106e240cc9768f5f00be4d2ca1c91d9231244e41bb80051fae3bfc9738ea906ca41240f080f3207a496418391aa82634bb47af8fad052204c48568049027e3bfa098d2ed2bb904be9a594390cde18bc97695dd06024b94532910d02da2e12011c6570ca60b9431582bd069a09fc49180228253194c1608105820a01c432b9439000a0c143298623025204bc098867b106a132c0b882931ac605420b8c209007a0b9410b898a82a3194c32b85a5266904c609481050cae50e418280fd0ca6188c33c84bb0262358c8ce92e482630a3c369869509fe41e2097c0eb0cae03f432986230c5a3c449da919d09764b946b1911722c23b62094c1050ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x57f20bdc63912a905be91d8d7682532fac2e78be6822718e41604105861a011a080c55b02f5035623a8fd880f7093403d40a7886e138427c918a813f24ac14881fd00fe02cc172409591f6150c80e405b80b6008a03cc2a721d9016e03c805b0097012c02c829a8097016432d85c50352093436a808104ce4c242d28adf057a555437590211d52001413581e5241238ec0258823014d02060408093013204040b0815d0a5d016e02d800900b2300a03cc059003e177c1c8868f03764b24033805900b6002458e4067835201e202dc01f0046016c033809509a6364c02c82f30cb60b0c1d8409589a6364c02c82f30cb60b0c9c686051b1d019e02d810500ce02542c88059162e21040348b12812b0164590406780b22c7202dc023003e049c269807100b2177c1c8922f0b82016c34793f909fa4ae44b481cd1091016e26884230e1e1c3439780671b29008e062805913bd007e01186232116007c02c809f004601c432b863d0cfa016c242803b030a10dc04a8b1d0b0e2e4462b82a50775025600f809f00b612140118623012a56dc0628c2a80b7007c02c80230c46016c04a95b7018a300a02dc01f00b22c74011801f00b6188c49c80c480b7007c02c809f004601c432b863d00b6016458e86610f861d5c06a85910aa23e9206ac887195a2c9c576854f2add016e9348b1d0b562c7a00fc0230c46422c0b785c10c56177c2db802300e2188c0898429003e0dbc7b891e500b614da00fc16f004601c433e803b0b82177c32b862b0b6e0c641c483b9045a04a432982e5013e007c1608117090e0014416856509b63c04494823c803f05bc01184290b82177c32b862b0b6e0c641dc822d0252194c172809f0a1e188c00f80d50582045c81b8ef705124bec06c8e9f213e28d206ac5c10bbe044c32b862b0b6e0c64329837b0582121c81c401f8bf2143c33e900920b641741ec82730bae1cac3a6840f01b20354720801f1d5905be01180710cfa00ec094865329a2195c172809f0c7a188c08b943d090e1d54845816f17d22fcc7668bae82df1d8438d82a526ee04cc15c856308fd04a6329802300e2534432b82e5179a347c4398abc820b016458a409f804601c43298657013e0b94a688bbf19ee21cc557409f80b20182011c02300b2018404f802300120414094805918fe277c3f38c02825310dc02c863d0cc21f0c3ab876d08a604a462e8c7309ba385c83b412980b23222082c02300b2170c0828009013e18f409486610f861f2c3ab876d0f06524c229832302de31cc9b989de82df008c004805918fd04a6011805900123222083c01529ed0416315862d0ad61a1c94c40958c5618bc9488689251d008e3298105020e2b6c5f48b6d012a008a083c6531895041608381290ca62abc55e82a5013e0414329865705ca14f431e93448253194c32b82e510e6534409487e7140610d450841298ca6195c1728873025210d461241298ca630c2083c6530cae0b9429e809f0c4629a45df8bcd0b121efc5d788231375041654f86530c46208c4c5409f8ca6090a04ac2e90251005600a86570bd61a4417f887f002a195c2f5869105fe0ba402c80950396274204ac6570bd61a44174934d00d61e8c8a64015812a041c08288391ac60054174828500b20b945c48005042e29fa00ac0591b82047404f8d93002a3a8a08ec2090819041608380950b4a041417492e8820b04141c8410785820256329809505d2541475140e98b5a392204ac65326a23a8a02cc1bf00b20714176831e80b301640df865b012a13648d193c505820a0204ac68500b3016404a409f8606041204ac1bf012a171404f810703da44942f8839f0d22179434a409f837e072c2e2828b01d200f49be84d9013e033202cc2e925d206fc083912500b2027e05c8d9328ee188c312816e80b306fc08e8099013e041c89280950cf2054402c416f8d1e0fc4150405980b206d208ec1bf05d202540cd84d902de062408e803c836b0e7c018416f837e0254174819b09b257dc0a8d435007903a61808303262204147514095808606d44e584cd02de140427f8151012a171498b80e928ee4484348409582de0254342415182de02541488684812b133428084ff00e205441ce85c3234617cc71b80cd012a0f2a0b7c1b5037e071c05a816f037e07040e38685016a3a0c89241c783823a0c89090d10d2a18b4788947683830e8422a87a8837f010c4e581b585d2541432d82c102521b420d7c1ad2b29069e01295e083470da4af041978d223d2c347419595220b9410b8b9c830b31d468d8185004a065424d8cd4832b28340c28117157204c41e2418585ca010c68d40f189c245ca030cc6502f231ac0308c6d032a319c0c28c690b222e3c322865f0f921ab458a80f117f506560c28c690b222e3c322865f0f921e644178a8480c305e46358c65030a31a42c88b8f0c8a197c3e0800900e23dcc15286a7162a14f40308c6682f3065463385a12ab6065463393e318da2e3c152818118be05e43f189d7099a2fec16b81652aea12d4168863505520944952954f241a0b720cacc65171e06146348283150906165428c650402061463381950b122a120cacb8f030a319c29e85550f0e1c6c3c98b15150a193c87d856905ae19645fd418597f60e3c58a417f8ca204cc38d876121fa54d423e417998be0a94630852b094a) (ReplayFast.packedGroup 6 0x71c00e4205897a00720ffc0091326134c0ff41fba5fe164442841e998962db468f8be9054a07ec0f4809f145d07a600e85c5049a07a46b386491a9a080c2e685bb07124a3c29d8908840710ec72a92d70fb2055c3b6886f0fd107fe0da829a83d3324c5b681e912be1fba0fdca2f16da06a462541f7810213a20f4cc0300b2312a07cc025132501f601289be80d301a403e8c73162e172407c8c5711a209540c2853d17fa27640e3817b00ce09344a6801d1ee631c463d806109c2191c19485a303d24fe42e686810fb21e24156855680fb276458b806912e231c46398c7701f2315c543807d0b260cb207ccb17031e2762034c06918f101f63c480f900fa0612034cc7329f6196c03481f718ae07ec03095ad110d07ee4ec84d703b22c5a0fbc5910b0e002463b94cd030903e60fb8c7117fa1db43c48b17071e09342a186d50b8a31dc2de8c7b26460e2430d935501f227620fbc1f727c631e20fbcbfd0b2a2c5c1c786d50ffa31dc1cd85cd0fb9004600882aa83eb004413441ef80221d0a0f6c0112561078e00886f883c3004418e41df802209120ecc0111b2507560089236839b00443cb41c780224ed20e0c0112bd106fe008893883770044a0a41b580224a4a0d8c0110da506760088314833700440fb418f802256ea0bdc0112b6905e6008840082df004484a415f8022505a0acc01122450556008938882a3194439441378022208a081c6e721ea040a097c5cb02250466a5a8b3c8227004433d41058996007207fccb302662eaa07cc1a90039035e88791f4817f010c510408d8202061201dc435031e50f200ec01d0076127401293e3190203e404694c515122e4c1418c82811b00ec00e849d00bd00ee008801d01fe009424d84810076023405f8bd117862ed427293a90eae2bcc3be88230a320a4c5d2840317a902fe00e80ff004a126c24080f900760a9405f8ccf022e2d1c559935f0526342a05fc0110c960a9400e80250902023405f84e509de13b4ae98133287a045c21a89190eaa1b7438e88230d4e054c0aa90fd057232e42a0853d01ae0b642048158817f192c00e8025090219f428180bf030204cc1ad40bfaa2600440468133104602fc55281f90402220479e40ff807619f4281801d011a31bc63e8b9309ca122c09993a702f2135c24d894b1ef503e601d801d18fe341c012849d093634ac66f951317a502fe05f8ce2813f0044adb401d81f2004404f801d011a24e4004401d81f20074008809f0b8a0234ada8008803b007414d40f998fe007604f804316ae30d41498d37013e016400e8937011a0a4403f815f1a69027e6428c3b007602345ae8d391282027c1498d4281df17342e7812e81d700449124097812e03fa06cc011211902f600f86f6811b266c4ed808d0526286a046c08d143a276c50b8981004a12044d882a50936458c05e408d942e010c4ed4047822e0602008d3c500210116956942e80230044022804706060412023c0eb037e074a022c011008a03bc07c80eb0c7206fc162957103b606746e181131b0235fc98980471b7a0d8c1ba8db91b7603643fa800504f243c40468662822718e41628113008e36f2089c50f06c60dd41b7852707c636ec1938db6808f19dc33a8149029e363c8f6804681df18e431d830301dd03e631c863b06e60dec1b38379227203e418185231b7903e631c82c5279a1d046d38dbc802319dc31d80f9002244e443440118c720b04008813681f318ec09186770c7219d407c82c1008d03e631d8639061902de16093c2802335dc6ce86770c7619d40b7814b0362011c07c8010808b18e40229195008a02dc31c863b020a078c077c1cf0a46109a022c0ef008a02dc312867502263704afe80cd038207a456f40ef808a18e40df811905820324063863b00b619dc18281bb036604140bd914b2a9e10740a8404581de06fc0228119860607140824045808a023408981d4808b03bc0df80b7008a044c0008305036e05ba077c639016e03bc487808d0336033414f8119058206d20e0c0b70cee18e431d835129860fb41fc949c836b000409bcd9d038e35da08cc08d0c7219dc31286230c7619d41818dc11ac633fc1a881170afa011c92881d881df18e405b86770c7619d4077808d03360a7c08c83031b8236840e08cfe823302dc0cd80cd0c7219dc31d811909024e44121411981de023431c80b70cee18ec06681191afe50d48f992cf1a6204e40da93bf0399046633b86390c7636ac6d48d63093e0d441fc94c281df02dc31c86770c76082402281d526260a3c21683031db24c7486383f9093e36a205bc6390cee18ec05b80b50172039c07580ef01c24c740f682970522078408c890f1b3635d40ef814b226e361a08cc6770cea00f41e681190cee19d46bc8d9f1b8e052c0a289e3026e36420f6c0eb01ce02d431c82c51b3a55c40a5816f226e56c20f1c1bf0c4a19d4afe80cd03d20a7a0bdc6770c4e0c140dd81b31b7e12fc0f140458c4a188c31c926329f20a740bd80451ac507a606480b90831079e2cc80090965078e31c880683c34c44892820883bf18ec0a581451b0608646c6416f82de363a0eac639041211420e6cd71028a36120e3c6770cea052c0a28047226e363a082c6770c7218ec33a812302090706a1a92cf022e011a0dfd1ef0e8d06d631c863b061a360a0cdc6250cea)) (q (ReplayFast.packedGroup 6 0x5960b2801c839b112400e41af899a00720cdc4c9003902569ca809480a701540294111a72a0f1a058c301035d026e01480ae80cf580c1ca40398bf209bc01c884e8017044400581bb0136019c058409b8136264c005c0b10016535a04dc09b0b4609d20cbc4f1120e065c0a5813f1bda08c46f74197874a08d4759409b813602c2017c02f00324a241a0409b8d6e002c73d819b05e202d406380bb0c1e182c0cb86950c5e026c16a90cd0661066e0cd85e90c5620620cdd22f0859049e6ed82331d9d03ae091825d1de902c6088802880e3085c025402984d20a4c12f400b81d600a40058223005209f2005c07100520e9c058801f024e17042ef800b10520e449fc829305d2066a058c5df005240442e481bb005240442e481cd024e1a4489a80b105824b620e6d0110b9218bc42a857f1199002e1d381cd04f2002a0e6c5df074e01c423b801f253a1a440e6846d05de0b1c12985db044e0784137820904da0af446d400b80e2381c6aa8127001506a60d48293236203020d4c27d1cf60a4c06081a9049a46cc13780090a7a0a3413e82d7052627ac151815b003a079c121803f0f3d09f62e4817b04e909e699b801e84eb0a4c06041e993561b820b1c1630039002600481e881df002407741958012065208ec009023909ce00495ea807f002401f426f80120b92136c009121d09a60048c0684cb00241e7425f80122c3a12dc0090951095e0048c9884a300244d2424f80122742125c00928f109260048cca848b00241714243801255ea11fc00929b908ee00488208473002461842378012345a116c0091919088e0048b32844300244c5421f801227ca10ec009144d08560048a36842300245ce41ff80122b4a0fdc0091685077e0048b7683ab00245b241bb80122c8a0ccc00910f905a60048d5682b7002464d4107801235ba081c009199903b60048c5481af002469440c58012356a05fc009182902be0048c50815b00245c440ab80123092053c0091181025e0048afc8123002453f407b801228ea03ac00916a101960048a5280b70024548405980122842025c009137501160048a0280870b04083403da8160072011c4430039002e2e282470bc64fe2004c04b00460a4c005804300123122011c0090086300a005c0230096027c022800b014e165c7a987c90d5a17e4021800900b23134623803d08410166011818f0097010c0048b0c808b01640218b0100461f4402d40438046010c02d84d7036a012a021c0230086011409b819880870114011804302f21a12021c043008b008c00580090cb60934a1c804503760a34149829513d60af470581a900f618cc002801d203a02ac9478397026a4e3c29685cd0c12182c0ae810306fa0b4424082d7210e3482022c0230016029c32d8d630b4a3d4c3e48703008a24ac0fe824d0516097c11b823b0fb60bf43639020808b196c0058d6300121694a1c80a7057a323c9a981291286415a021c0091639008e01180091416002402185c5008a019406c81d50ff21bac03a848513f901d600480d7003a00244e588a1146218cc0ad4065808601940048a31017e471c46985cd05ae58e44e54045808617140049011273e1a2c00480430b8a0194808800b27b228c45108293012100f66248e61181d002e0058045007a53340cc403d808a002c053865b00ea025c01e87f905360af48d9886b0b3e09fc20590ca812f002c10440918012139486a89ed080628b203ac00b04120024005804500b61fe403a91b30bba21ac2cf827f113e3b2c31680ad161901d6022800b0331011609b800b008700244cf400b8012196c9ca81ff00161ff42e680430d16024403a891f05220114259807f0d6628c203ac54303fe002c3fe85ef008602ac04b883d286a18d431782a70626077c07680648087002c2a1838f049a010c00486eb114206a44ef93950a861bac450824d203a0a4430b9124808700f4021400b815e00241498c49001207fc062868b01b2196c02280d703f61f2435687c30eda029c2cb8075003a129c1c4800b0b9a514c6264075a72a01d40b441fb801207fc0578293018a1a2c06c865b008a035c3e486ad272a029c259901902d2165c03a40c583fe02bc14985c5018a07540fd8009189a17140ea821109ca1082108c009185507ee0048fa30ada07ec32f87cb0f0631240048c0f149230aa062c1ff001231340048fa3003a02bc14985c50a86085406284eb03f6197ca2987c30b9a1db41084215801230ac057809f003a00247d182930b8a150c21d81fb08421ef432f41ff8b8a150c02c805b0cae17ac07186d50d161a74883824f06b24a541a141998d0a0a6a062c009141502be0048c02814f087400480a715ba016454640a7818a087c10a8009014e443c3e58783015e0074266816503321f5428d82d7037a2a34168818d233200f20ccc4e5156d02be062910f0f961e0c3e090830f861db43ab8009014e2a6c421821509c24784707884b0faa12ac1ff8405033209d405480af0dd247ac8d88aa8818b125410a40a7842a002411081ff15ba443c3e187cb0eae1db43c189850b86088c00e80a70189088e004898505f6087a110c2150012123c062421f801229e210ec009130908560048acd130a027c52640c58d162aa2021c5c50a16099a004c0c50086027c0044211907e41d20ffc68b00b5010e02181fe838f) (q (ReplayFast.packedGroup 6 0x476472e401180120094af080090b46135c267802503ae007c338862d004600441b981a50e8e04f2011c00909ae03e200fc05f0011004640d87770022002402f8009004a42a43088de2802311940cd9397003e008c10680c50021008e234802321920e1a011c0090b4611949f286790eee4e5c00f941d08d2009413b942b0de60dfc1a28352803f0024012801b23d219e49f2833f08d2012402a804f23aa099c2d1827723421bcc9dc401180fa0026040801f0022007c00484cf0046044c2e280968047097c08e80098206008c00480d7003e1a2c0328421047202b4041873e8047002412f801f0052171401a81e103ce0024081868b004600fc053819b129610440328421047203b4041848b138e17340779013048e00c4049920702c6046c085403f8012093a01cc02705b900d6011819b0069002600f868b012e01d401f810300521ff42e68065043a016403d821f0806139486c825b001100d601a927d008100d6011820480231a2c00840298052004400f84d5025e02da014c0b70052018c076402984de00a401a82210012016c0388956806b040c03240298206022c03a806504de002404882730341009e0639112803f010c127801f00860c3200fc01f0102014c021804b006a087411d80290bf201ec12685c501de0a4411080390ffa46dc173802705a2099c0ab816b03fa438c3889486806b0204029803500860114025822101b20a9410f84090011014e1288043808601ac0448053022e02aa035c0290112027c02980ab084203b412582730472259494187570b9a173c3be826f0b8a146493383fd00d6020a044c07504bd020e2108403017d00a601480810112020a014c08300ea00a2041c08100cb026c032821481030204060406b885e08d200fc01f008704dc008401f849e020c06040118022007c02181ba803f097c008c0a3013a17140058269016a007c0358011011501ae2e2809d017e02d4055801f001602bc210932109221d5c3be94710956136c0358d62816b492c127409d8b8a0274051c6d52872034415e81950009027608981af049d023e7088f3502823b42031c05300f5009e12682cd054e0aa4b1c882707e60b442e28027011e02d40b580a3013a018a051c0a30036115a05ad639104e0fcc088909c811f093416682a905a2209c05a808f1e5a07848404103852602da062c02b054e433c0f5895b1e5902de12f809780ea0942040c08104d102561f9845680f3115c90f407580a606ec032c0750012014c03c81df02f6170c03285930446025c01a82c1016e082413682a50ab23a441ed83af26b901e60df807580ea0ff40628079299609ba03cc053001201e40fd8095086e025c4398064818b01d402980c502de091203ac053018a01d40b7822280eb0024029809500f201d2062c09500f2014c2e185c104460914004807583f6075403a88b709ba0f7a04ac07900a607ec0ea81af038e06d42e181df04460914004832900ea22dcaab87a70eae0e243be9529031501e60298199012a071c2e18078812b04dc02981d52362025c1228075010f10ec0b8407982ca008c20d84d702ca021c03c91c92a39024e0e2896e810f07340f082528107007c16086f6810306ec029c05300161b540fb824d0102358ca1c85a526221fbc15e800520423aa413581e52412475c71d4053813e014c02ec1af03b1014e029805d049a1fa495b82d1010e18cc0d4891504ad017604985f900a6171412692b7004e0b440778633122a08b4101806880a7014c0ff809302ae031402981690012035c11b81a125ae27d41374053812613840ae815700a6209cb1c83890b9a4aac3b987df0d020174325826f04220a440884053818a04dc04984e102ba565416b85c502c2057404180091256025448a81fd04de384c318850d11261f640298d63049258c2062c1570526024c11684e103520e3c413963904de0e242e6805d29024aaa049c093018a0934168809502b5024e09b80c502ba059412685430b8a044480e85bd0126115c37584e8818b0314149815a818b002409b81030b8a09bc29e80c5020e35ac73a87ad0f12154c92582648197032c820418b82ca06bc13c411d813e093a045c11d01b2022a08ec08b013e087c04584390012022c08e809f006a04c4022411d813e0882045cd630b4a0b0408e403581ea022c01a830c816f073c26982c10099022e08681cf09a6062cb0a80f5257644e405b408985260942026c11301c2098c0454035821a133c85e84972a46111c0448f4f276614e48cd836d006a0132044c089021a548c318862d217a125c19f81a703a207240e090ad041d069ea918447092e42f42678f4f0a720db48cd93c28113073c044810d03920bfc85e833f0672548c83f907d049d068e7ac813f1f4d032e82384a31f1d00d60d180090196164c0328035013e00240d3825a8197069c01a80cb034e077a065c09f042900d60d380350d164c0a01ac3e707d200d42c183ed0af6032c8a3827f0a8a16fa102c19b0409069e8d8827504a1016e1008008806b069c13780090b1201940d3826f0012162401a805a8347068c13ec49b0049068e2c181a2834f160c1b481a6847f0f9c22b40d7847e031426e80d6802317d4737801108ad007625f801c84f3130400e425389860072121c4c5003908d61ce801c83cf0e8400e416b82d600720f0c3a30039) (ReplayFast.packedGroup 6 0x40424440018012008400a80550246007c0008035000a000c0068eff130e15842af8ef71e024d8401686eb02763b441a78eb68007002407a8035000a0004010801500aa048c00f801d004a168c1ba837b06c60dbc77c8ddf1dee03ac1ea8027060e000c35a87350692159478085f70192430c09e806e800300dc004801500aa048c0188ef7004a03d4010801d025611e477e920d03e201bc1bd91f3000250647684037802a015409181dc804f031c013813d1dfa11e475b4035803e50e2018c009004a007c00a805502460d941b18ddf1dfe08cc0b9402180aa00c40108aa28063045c004801f030a00c400a8055024600d450785a31416162477f4035802a0074509801f030a00c42d38a0a806300544bf4021803e01540c281011765007e43f8008803b007402a80bd002a270c02189a8803b005402a80bd138900560048021003a215c00a401d801200d4010813700aa06f40128481003a007c01b803117620eac5e04037801200d400e887f026e0154012848119b6061465b81171d9a3482018c01f003a00848ce8035026e00dc02a8043026636bc655401f803a00840e78055030234640218be2803b002443f803500aa00840e78025090200740c0801f0072002401081cf006a21fc00e801f006201540c08bc517ba0b845ed4039830a011c7668d10806301540218180803f00840e78055030204dc5d38043195d0076004887f006200d400f8021039e04dc01b81cb004a120400e84db007100c6323864903090076004805b003e00848ce887f006a073c09b803703960094240801d0072411c7ae864700a50076004887f006a007c01081cf026e06f401284810062139406985cf174606bc0b2801d041618b4a4f405b801221fc01a801f0042073c09b803703960094240864b0072136c27081c7035e059400e9451031500e68ce81bd0a3624ec3bd82d7210651b401c90471eba014e20180fe807300e429a81af02ca0b3c31a8252806b002402a8021039e06f40358025090200d40c08d01177a0a9443f919d19ae33e427281330a363d743bf8e4f004e4a3438f8f571ec215940a84035826e01ac0548035022e010c5d6804d82622f9a01ac00900d602a443f808d179500a66068c2b026229ca00fc01f0b9a00a409b805500d600d45c38c23008630ba01ac0350042073c210805518162df4a898c0c806b002401081cf084206f401284810806082c4e38583001a2c1a014c009003e173401081cf037a01ac012848118a62c44210818f001a305c2c1820a803f007c02a8c271716010c619401f80120134012887f06c6007c014943900aa00840e78a7b11b60abc2108a7111f229ca014c0090042073c03580a910fe07f41048121016629ea00fc009009a21fca1c800500424674012837b006e015400f86f50432090200fc009009a0084012837b10fe014c02d919d06de0d8c02a8035286a4b3c058802103da00dc0e7801f04c2071c29a8029278d00d60049439000a0084012837b0b060c047e58271006a08047e68fcf1e6a023c1e492511d2100d60048021039e06f40358025090204d401a8c490806040460840538042072c0e7806b00aa0824180829d004e014a02dc009004200940358055031e0824a7c92cd0602014e06a81b91e3a08040218b3c809b00240068b070012003402a8b05001200340218ae8806f002401081cf00d604dc92b802506ea00340e5829c80430024010805322aa21fc07a8137060a09ec035805524c653e414e930324ca033c070818d031206bca4180652322501422b90f72be221840658005056a03dc117803700e61ad435d86e50dde070c79292cb1f0d0086029806b004201340c64021801200848aa8291004a0034332914d2a1e015405e938d06de04dc02d8063030e3a7400480f500aa1b6426d842116fa302c9d38c0c804301c400480f5035e14d4012800d06ea0dbc1b183052322061c010800901ea14d4012836f06f6015403182b51b66145406d81c307ae06046a786f10652401a038c0090cf2014c8aa887f060a09ec035818904b202649ce891b03d1014e00492bb00a6003403b80092b9a014e004830500e20b2c0b28055017a21fc09b827b00d601d433c805280eb4e742a394f900f1014e0048055026e037403880bd01ea059429a92bb041203dc02982b480e3002495d802500e2101c1bd80750522082492680f680eb00240128071080e0dbc182827b22aa06cc05092bb00d60a74066950f00ea044c03bc17d00b501d609b805504c63a845be8c0b00863032038c30504f645c2035c0090b4605e421281f9052618f4035800905265584a1c812d00125584a1c80050526082402a8071066e3f5c03a81171da2520c9978fcd06522bda03acbbb14b62ee42b0855f01f901c61048055008604cc08c8f3480d72bb4593805500862c92031c58306f60dd4031406580aa54ea031c00910e247c43358e49028a3de202fc4570195016e004885b004901664ea821b024d015613e800880a7117c2708da4809f002411581550c6251a2025c15904490116181819100ee463a021c0090ca204cc15280250902045c48c86dd0e3a054c6cb82b6808323d49af403f800a081c9e084731d0100d661e8be517523124094820a80530b5c81195e30cfe00a2018c18517ba13945f84029847a40fc7f88eaa804706845cd401f9bca)))) (q (q (ReplayFast.packedGroup 6 0x6411281f9032d00be00080070c0e071c01a830300620a4c104800b006e0024000829304120074012866b0cd20154017819d265e08940ba8196806f002400e8025000219ac33483810a6a07bc2ba8392806b00240128001000e181c0e38297060600c42e6800b0052120402a913922d20dc43d890ad0312006c0ab80950d96105409f8117008e166c61340318c16001e0148055003a00540038bbd022e0132003c029003a005402a82a5000e060402384091a95001e00e8007054a00a400a8035022e10240188d1c806b001c3aa8761002a01545a08cd72a5e0172003c0090052015400e80150002009401a8037122233d40c0820119ae04cc003803907fe101401d8041008606bc0e3894b1e6e477c4708044808704cc328801d04020a94a97852b094a3ec43b187690716150438986b1290e0ae487e8115021e084c0cf816c8083002402a8029006a00dc0c0801519ea001c01c803b19ae04cc00e8001004a19ac10486eb286a0cd409d8f6f0b1233e402e84dd0b8a038c29a8f6c8077015400a8cd7026633d419183a9075e14ac0d781c7129600ec02e82088077002400e8201002a0004012866b00aa3cfc73b8589227233e41c08ded06a208cc2e28f3324c63912003c00900aa00a401a8015006e33d40c08cd7026600741008913004a0004335866906ee495ca59836906ba04f401d80411e7e37b41198f33000e013a020c009000200941bb81330cd6015410c93af00120004a208055002a33d448982a5003a009433585890a9633e4252857b035e44740f1403b8012007400080250cd63cdc6fa8f6f288208cc7a14039801201540148035002a00dc67a818119ae04cc00e8201004a01043758335007600e2020c009003a0094000866b0cd23ce43d8919d1cfe550c02583928077002402a8029006a005401b8cf50302335c09982a5000200943358209286a04ec7bc854b094a017201ccfdd1ed250d409d4037806a0a9400e8015022e4c7c2048d1c806b005402a8bbd022e4c7c5e5402980aa00540148ca7022e00d498f8cb4806b00545d682a500aa329c08b801d006232d2014c293005206bc0da402980122bb400e856f004a1204014811701864402014c0551649007600a80a90b8200740bd8028803b0054054801d00530a4c4b9401d8012005405485c10052045c00580250902071c880875f0e320074525803508be521c53540358012009424080010052045c8808757002a02a43358051148d00a602a8a45003b005414980a8802b0024014801500aa00740c08137007200d44cb89ad113604147d880850a5500d602a8015138500a600a8055005200740c08c0b17420a9464e89e9164a034465587e305ae11aa014c01500aa00a401a8b37002a015400e81811832100c01b80d119b500e600a805513ed00de02a801513ee005402a801d0302240460c85c5038e0a44078807f030900d6014801500aa334a014c01500aa00740c0840300522ee404389fd038e171459e4029802a015400e81810806002401485930402000400e8055004a00542fc866b006a04ac099888d006e3fa41bb835d24ae386c7f18f6308f23fba01bc0090002015409580250cd6086401b8f1701d204fc8ec8870806f002400080250cd600da01ac0090052164c1008001004a19ac02a8035043250d409d8f79006f0ddc1818906806b002400e85f9000200943358fe91e7e52cc09e402980aa005452d801d03022a8c4be8137152a100c014808700b900a602a80151489009e02a811880431d6c3c68040802b045c0048015004a120401094c9004e027c0c780350052517c004818f004a1204a64875f0e321d54a43803708062a5ca89800d154100de0fe809f12561082014c009002a009c04f818f004a120401094c9006a1d5c3be80370eb61ab43018009004a120400a802129921d5c3be80010cd200a452b8a5d14c2179c28c951f14d500a60048025090253243af871900721d5c3be80010cd20a94a43854d268600ec32580291b46548455f40398aa20ca4a438a58806f00240c7809f0bf20094000866909022b3453c8a9b0956136ca768120806b00240c7809f0eae1df43af87190eb61e340128481008200dc15881fd006a00c44958028806300243af871905621b8c3aa871b004a1204018403580120004012866909022e0c5ed8ba90956136ca768034806f00240c7809f00020094334848105460a945c18bdb1752019c255803597d613945e34027801200942408015004253243ad878d004e0a944ba80411369009e00480250902005401094c90ebe1c6437187550e360ac4004800100aa048c012866b0cd2009c01a8975130a00ec099854d0a7607d475f403580120094240935f136a00c6099955f02a1008630f84350042009e0048025090225fc9af8a0a804310dc02e401d81ea002200ac00901ea00240128481002a2bd452582a526be2d8200ac009002a000c0128481003a50f43aa875f0eae1c6c37187190efa008457f813709ca12ac57640218012009424082a52a2604cc0a894872abe295200ec009004a120400e4015801200942408015003b2bc452382a526be2d2a00ac009004a120421a943d0eb61d543c6800d147a010457b400d8012009424082a502fd000e0048001004a19a44c8898f133a2664a8993a72a3e269a000c01f002a015400088e904ba) (ReplayFast.packedGroup 5 0x16403d89512576449c09c818902ce01a2043c0230452248c8094085835a06dc0d2404f80b2008c0039439000a005410b80188047013c012401180220d4c188844508c900060008022810700049ad400982fe0022040d4c5001101feab0800880fb0004aad800880f70004aca40798002278203bc0010de501d600085b080e70004536407180021d1a036c001129101ae0008bfc80d300044df40678002277a032c001232d018e0008c0280c30004602405f800225e202ec0011285016e00089e680b3429c004405580025682029c49d001101468548008809f1954004404d89360022025c5a3001101260008c8a808f00045c64045800201a2021c00100c101060008a828077000417a40398002076a01bc00103a500d600081d6806700045cc403180022e5a017c001173500a6000829a804f000454540258ce2002200ec001172900660008b9e802b000464b401380022dea007c0011481003600680151c6900360078fa7001a41140a3814d1eb2254477c400d8012003489c800f06e2126c1bd84070026068c77c8049128e520c09190ad01f64c6405c82db241a017c01e40138012000424d9139001e254495d8ef903124d6a007c0090002039489c9189224e476485681091df23d647e88019006640bc0a180f3208a12741bd836503ae583c3ce9049206e451c0078307000a409c9d8823100250056000806d002a3e9c00681d72c1e0074000800921e2057ca4c81ab0306090200ec001002a3e9c00686a0802b01b40a591f112523be2006c009093a41140068ef912523d640a381491c6a46247d3400d829a053c0a18fa71c6a449c7ac400780022a4a001c2bb0003000402a80070526265c0038293001203d40008002800f00940038029001a0074a898026801b0154000801506160094003802912ca1d5421a800b0002005400689b88053000400a8a0e804f000400a89b8804b002407a8001002a289200ec001002a28e2003c055000200545004001801203d400488570012009c00080070526082400e80250cd6015412a85c1036a071c3098377005250e402c82fd051e520c0be823f0b6e4e1c909402980120004012866b000e009c2e0861306ee0a4c104801d021a0c0c70e819703f2001a013c0090002001c1498209001600a400e80250cd617340188303052e181c8aa81c7005e09541c685e11c3a05740c982a3006a00dc013810d031244e41c98e7f032d009e013801d00aa0ac438a8b3f01be2cf201bc01d022e4c84098875516de420c57b84e12a5500d600e80550302011c0988b60805f10840048035000e0094000866b03620a5c1818293041200740178187014a)) (q (ReplayFast.packedGroup 4 0x14c00392bb2a8639fc48d813d017604ec00b802d001a00ac03f80c7044e03241a9804b00ae001408f805b09ca13ac21082430b6623ca006c007027600b40158017123621b403540098022001e00f80230036000402680070012011402193a700021204019864d287a004c3aa875703e6420c3b0877d000a11ec2b28e550032002c09b802f0956011a003c01b000e00260248027003a0d340f98420800f000401180250012001c005807d01520dd40068403001e063c02040098002013424080450086002400c800b287a045c0178021006100260008481054a194421a8133287a24643aa871d00120ae410b8014804b139402240238002013400f801b000200d4091805f010601e403385891dfe0dec037401b80a60006040802900020204008c0710279000601f8059000201b402a803b010a06948338037041e05dc02782d2800300fc040802300b2000400880750349004604f80250c5e4a440344001807e008c000803900220d4c016801b024a083a01cc001007e02e4064805100720692028c3f507d214dc29884d300c9000604380232c72000201fc0810046021c02c807100ee0174073807b20f6022401f8001059a013e3178024807f0d9c028400181020014027806b00c201cc01f821709b600040314089a272039c040807700e2) (q (ReplayFast.packedGroup 1 0x1e2000c001000e04ec015800900fe04f40638227000a0034064802d06a6005c05d891b1cfe012c029811f00160e6401e84dd0841002e004800b0002) (ReplayFast.packedGroup 0 0x60004003813b005a005c09e80bb1236002403f80610732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34532 : (runProg 6 (evenMask 217) (s34532,get4 s34532 0) p34532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h84 h88 h90 h91 h100 h107 h114 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34532 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4068 u14 14) u29 29),(R Z7594 u28 28),(R u1 Z4 1)⟩,⟨(R u26 Z879 26),(R Z5018 u14 14),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2038,(R (R Z5514 u29 29) u32 32),Z2038,Z2038⟩,⟨(R (R Z2903 u24 24) u64 64),Z6779,(R (R Z2903 u24 24) u64 64),(R (R Z2903 u24 24) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4314 u29 29) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5114 u29 29) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R Z5627 u32 32),Z2242,Z2242⟩,⟨(R (R Z3232 u61 61) u64 64),Z6911,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4556 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u88 Z1640 88),(R (R (R Z5222 u22 22) u29 29) u32 32),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2443,Z5787,Z2443,Z2443⟩,⟨Z3509,(R Z7136 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z689,(R (R Z4913 u14 14) u84 84),Z689,Z689⟩,⟨(R u100 Z1867 100),(R (R Z5424 u29 29) u91 91),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2665,(R Z6062 u28 28),Z2665,Z2665⟩,⟨Z3761,Z7290,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4116 u14 14),(R Z7650 u28 28),(R u65 Z26 65)⟩,⟨Z942,(R (R Z5036 u14 14) u114 114),Z942,Z942⟩,⟨(R u100 Z2069 100),(R Z5546 u29 29),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6813,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z294,(R Z4358 u91 91),Z294,Z294⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5147 u84 84),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2295,Z5710,Z2295,Z2295⟩,⟨Z3323,(R Z6995 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z488 u76 76),(R Z4595 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5244 u22 22) u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2482,(R (R Z5806 u107 107) u114 114),Z2482,Z2482⟩,⟨Z3578,Z7188,Z3578,Z3578⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4932 u14 14) u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u117 Z1911 117),(R Z5454 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u100 Z2700 100),(R Z6362 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3820,(R Z7444 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u84 84),(R Z7754 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u57 Z2102 57),(R Z5569 u29 29),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3020 57),Z6856,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4416 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5165 u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2345 u125 125),Z5736,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,Z7054,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z548 12),Z4644,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1763 u114 114),(R Z5274 u22 22),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2516 57),Z5831,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3663,(R Z7217 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z4968 u14 14) u29 29),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1966,(R Z5472 u91 91),Z1966,Z1966⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6562 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,⟨Z3858,Z7496,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4200 u22 22) u29 29),Z7822,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z1115 88),(R (R Z5095 u84 84) u91 91),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2177,(R Z5609 u32 32),Z2177,Z2177⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6889,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4450 u32 32),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R Z1578 u32 32),(R Z5185 u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2404,Z5763,Z2404,Z2404⟩,⟨Z3437,Z7093,Z3437,Z3437⟩⟩,⟨⟨Z631,(R Z4691 u114 114),Z631,Z631⟩,⟨(R u100 Z1851 100),(R (R Z5292 u22 22) u114 114),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2623,(R Z5856 u114 114),Z2623,Z2623⟩,⟨Z3716,(R Z7256 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4986 u14 14) u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),(R Z5492 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2854 117),Z6739,(R u117 Z2854 117),(R u117 Z2854 117)⟩,⟨(R Z3903 u84 84),Z7549,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4078 u14 14),Z7605,(R u1 Z13 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5022 u14 14) u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z2051 u36 36),(R (R Z5520 u29 29) u32 32),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u88 Z2911 88),Z6789,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4330 u91 91),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1175 71),(R (R Z5119 u32 32) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,(R (R Z5632 u32 32) u114 114),Z2248,Z2248⟩,⟨Z3255,Z6920,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z431 65),Z4564,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R (R Z5227 u22 22) u29 29),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2451,(R Z5791 u107 107),Z2451,Z2451⟩,⟨Z3521,Z7148,Z3521,Z3521⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4918 u14 14) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1871,(R (R Z5429 u29 29) u91 91),Z1871,Z1871⟩,⟨Z2670,(R Z6130 u28 28),Z2670,Z2670⟩,⟨Z3776,(R Z7322 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4130 u84 84) u91 91),(R Z7738 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5041 u14 14),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u100 Z2073 100),(R (R Z5552 u29 29) u107 107),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2953 121),Z6817,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4371 u29 29) u32 32),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R (R Z5151 u84 84) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,(R Z6999 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4602 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1729,(R Z5260 u22 22),Z1729,Z1729⟩,⟨Z2489,(R Z5816 u107 107),Z2489,Z2489⟩,⟨Z3613,Z7195,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4952 u14 14) u29 29) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1925,(R (R Z5458 u91 91) u114 114),Z1925,Z1925⟩,⟨(R u117 Z2748 117),Z6386,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3825,(R Z7449 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4170 u84 84),(R Z7761 u28 28),(R u65 Z63 65)⟩,⟨Z1054,(R (R Z5065 u22 22) u84 84),Z1054,Z1054⟩,⟨(R u121 Z2126 121),(R (R Z5574 u29 29) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),Z6876,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4431 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1485,(R Z5170 u84 84),Z1485,Z1485⟩,⟨(R u126 Z2380 126),Z5746,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,Z7078,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z555 12),Z4655,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1788 u36 36),(R (R Z5278 u22 22) u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5838 u114 114),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3674,Z7223,Z3674,Z3674⟩⟩,⟨⟨Z794,(R (R Z4972 u14 14) u29 29),Z794,Z794⟩,⟨Z1973,(R (R Z5476 u91 91) u107 107),Z1973,Z1973⟩,⟨(R u126 Z2813 126),Z6713,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3862,Z7500,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4213 u22 22),Z7831,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R (R Z5100 u84 84) u91 91),Z1129,Z1129⟩,⟨Z2186,(R Z5614 u32 32),Z2186,Z2186⟩,⟨Z3107,Z6894,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z367 71),(R Z4460 u32 32),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1583,(R (R (R Z5208 u22 22) u29 29) u91 91),Z1583,Z1583⟩,⟨Z2411,(R Z5768 u114 114),Z2411,Z2411⟩,⟨Z3446,Z7100,Z3446,Z3446⟩⟩,⟨⟨Z638,Z4704,Z638,Z638⟩,⟨(R u100 Z1855 100),(R (R Z5298 u22 22) u114 114),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2635,Z5866,Z2635,Z2635⟩,⟨Z3724,Z7267,Z3724,Z3724⟩⟩,⟨⟨(R u65 Z840 65),(R Z5002 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2010 71),(R (R Z5497 u91 91) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2860,Z6746,Z2860,Z2860⟩,⟨Z3943,Z7559,Z3943,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4087 u14 14) u107 107),Z7624,(R u1 Z18 1)⟩,⟨Z921,(R (R Z5027 u14 14) u107 107),Z921,Z921⟩,⟨(R u100 Z2057 100),(R Z5537 u29 29),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u88 Z2923 88),(R Z6796 u28 28),(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z286,(R (R Z4335 u91 91) u107 107),Z286,Z286⟩,⟨(R u88 Z1222 88),(R (R Z5125 u32 32) u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u12 Z2255 12),(R (R Z5640 u32 32) u114 114),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6949 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z444 12),Z4577,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u65 Z1689 65),(R (R Z5234 u22 22) u29 29),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R (R Z5796 u107 107) u114 114),Z2459,Z2459⟩,⟨Z3563,Z7158,Z3563,Z3563⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4923 u14 14) u22 22) u29 29),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1895 u53 53),(R (R (R Z5434 u32 32) u91 91) u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2677,Z6226,Z2677,Z2677⟩,⟨Z3783,Z7398,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4140 u32 32) u84 84),(R Z7745 u28 28),(R u65 Z34 65)⟩,⟨Z974,(R (R Z5046 u14 14) u114 114),Z974,Z974⟩,⟨Z2080,(R (R Z5557 u29 29) u107 107),Z2080,Z2080⟩,⟨(R u121 Z2961 121),(R Z6841 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4386 u29 29) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5156 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2323,(R (R Z5719 u107 107) u114 114),Z2323,Z2323⟩,⟨Z3339,Z7038,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z500 12),(R Z4618 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1735 u36 36),(R Z5265 u22 22),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2501 u128 128),Z5821,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3635,Z7201,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4958 u14 14) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5463 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u117 Z2758 117),(R Z6454 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3829,Z7475,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4180 u84 84),(R Z7765 u28 28),(R u65 Z67 65)⟩,⟨(R u117 Z1064 117),(R (R Z5070 u22 22) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2151,(R Z5584 u29 29),Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z6881,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4436 u32 32) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5175 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),(R Z5754 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,(R Z7085 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z564 12),Z4670,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u100 Z1797 100),(R (R Z5283 u22 22) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2576,Z5844,Z2576,Z2576⟩,⟨Z3691,Z7234,Z3691,Z3691⟩⟩,⟨⟨Z804,(R (R Z4977 u14 14) u29 29),Z804,Z804⟩,⟨Z1977,(R Z5481 u91 91),Z1977,Z1977⟩,⟨Z2832,(R Z6721 u28 28),Z2832,Z2832⟩,⟨Z3868,(R Z7526 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4227 u22 22),Z7851,(R u12 Z155 12)⟩,⟨(R u7 Z1146 7),(R (R Z5105 u29 29) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R (R Z5618 u32 32) u107 107),Z2194,Z2194⟩,⟨(R Z3120 u128 128),Z6898,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z387,(R Z4467 u32 32),Z387,Z387⟩,⟨Z1595,(R (R (R Z5213 u22 22) u91 91) u107 107),Z1595,Z1595⟩,⟨Z2423,Z5773,Z2423,Z2423⟩,⟨Z3475,Z7105,Z3475,Z3475⟩⟩,⟨⟨Z647,Z4730,Z647,Z647⟩,⟨(R u100 Z1859 100),(R Z5304 u22 22),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2646,Z5958,Z2646,Z2646⟩,⟨Z3738,Z7273,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z849 65),(R Z5009 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2018 71),(R Z5502 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2865 117),(R Z6754 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨(R (R Z4051 u14 14) u84 84),Z7566,(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4100 u14 14) u114 114),Z7630,(R u65 Z22 65)⟩,⟨Z932,(R Z5031 u14 14),Z932,Z932⟩,⟨(R u100 Z2062 100),(R (R Z5542 u29 29) u107 107),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z2941 57),Z6803,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z290,(R Z4343 u91 91),Z290,Z290⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5141 u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2280,(R Z5650 u32 32),Z2280,Z2280⟩,⟨Z3318,Z6969,Z3318,Z3318⟩⟩,⟨⟨(R u26 Z460 26),Z4586,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u65 Z1698 65),(R (R Z5239 u22 22) u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5801 u107 107),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3570,Z7167,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4928 u14 14) u22 22) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1902,(R (R Z5438 u32 32) u91 91),Z1902,Z1902⟩,⟨(R Z2687 u36 36),Z6270,(R Z2687 u36 36),(R Z2687 u36 36)⟩,⟨Z3789,(R Z7413 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4150 u84 84),(R Z7750 u28 28),(R u1 Z39 1)⟩,⟨(R Z994 u28 28),(R Z5055 u14 14),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2091 57),(R Z5563 u29 29),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4403 u29 29),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R (R Z5160 u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,Z5725,Z2334,Z2334⟩,⟨Z3353,Z7046,Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4630,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u100 Z1740 100),(R Z5269 u22 22),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2506 u128 128),(R Z5826 u114 114),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3645,Z7210,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4963 u14 14) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1953,(R (R Z5467 u91 91) u114 114),Z1953,Z1953⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6542 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3835,Z7484,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4194 u22 22) u91 91),Z7792,(R u65 Z71 65)⟩,⟨(R u88 Z1105 88),(R (R Z5091 u84 84) u91 91),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5600 u32 32),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6885,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4443 u32 32),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1571,(R (R Z5180 u84 84) u114 114),Z1571,Z1571⟩,⟨(R u126 Z2394 126),(R Z5759 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3427,Z7089,Z3427,Z3427⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4683 u114 114),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u100 Z1847 100),(R Z5287 u22 22),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5851,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3710,(R Z7252 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z808,(R (R (R Z4982 u14 14) u32 32) u107 107),Z808,Z808⟩,⟨(R u7 Z1987 7),(R Z5487 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2850,Z6733,Z2850,Z2850⟩,⟨Z3882,(R Z7530 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4243 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R (R Z5109 u29 29) u84 84) u114 114),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2207,(R (R Z5623 u32 32) u107 107),Z2207,Z2207⟩,⟨(R u126 Z3207 126),Z6904,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4535,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1604 u91 91),(R (R Z5217 u22 22) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2431,Z5780,Z2431,Z2431⟩,⟨Z3501,(R Z7132 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z680,(R (R (R Z4908 u14 14) u32 32) u84 84),Z680,Z680⟩,⟨(R u100 Z1863 100),(R Z5311 u22 22),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2661,Z6022,Z2661,Z2661⟩,⟨Z3756,Z7285,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z856 65),(R Z5013 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),(R (R Z5510 u29 29) u32 32),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,Z6760,Z2878,Z2878⟩,⟨(R (R Z4062 u14 14) u91 91),(R Z7590 u28 28),(R (R Z4062 u14 14) u91 91),(R (R Z4062 u14 14) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4070 u14 14) u32 32),(R Z7595 u28 28),(R u1 Z6 1)⟩,⟨(R u26 Z884 26),(R Z5019 u14 14),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2044,(R (R (R Z5515 u29 29) u32 32) u114 114),Z2044,Z2044⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z6780,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4318 u32 32) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5116 u32 32) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,(R Z5629 u32 32),Z2243,Z2243⟩,⟨(R (R Z3233 u61 61) u64 64),Z6912,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4558,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u88 Z1649 88),(R (R Z5224 u22 22) u29 29),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2448 u107 107),Z5788,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3512,Z7141,Z3512,Z3512⟩⟩,⟨⟨Z691,(R (R Z4914 u14 14) u84 84),Z691,Z691⟩,⟨(R u100 Z1868 100),(R (R (R Z5425 u29 29) u91 91) u114 114),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2666,Z6102,Z2666,Z2666⟩,⟨Z3762,Z7292,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4118 u14 14),(R Z7733 u28 28),(R u65 Z27 65)⟩,⟨Z943,(R Z5037 u14 14),Z943,Z943⟩,⟨Z2070,(R Z5548 u29 29),Z2070,Z2070⟩,⟨(R u121 Z2949 121),Z6814,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z295,(R Z4362 u91 91),Z295,Z295⟩,⟨Z1235,(R (R Z5148 u84 84) u107 107),Z1235,Z1235⟩,⟨Z2310,(R Z5711 u114 114),Z2310,Z2310⟩,⟨Z3325,(R Z6996 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4598 u107 107) u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1712,(R (R Z5245 u22 22) u32 32),Z1712,Z1712⟩,⟨Z2484,(R Z5808 u107 107),Z2484,Z2484⟩,⟨Z3579,Z7189,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4934 u14 14) u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u117 Z1914 117),(R (R Z5455 u91 91) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u100 Z2709 100),Z6370,(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3821,(R Z7445 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4165 u84 84) u114 114),(R Z7757 u28 28),(R u1 Z44 1)⟩,⟨(R (R (R Z1047 u22 22) u29 29) u53 53),(R (R Z5062 u22 22) u84 84),(R (R (R Z1047 u22 22) u29 29) u53 53),(R (R (R Z1047 u22 22) u29 29) u53 53)⟩,⟨(R u121 Z2115 121),(R Z5570 u29 29),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z6865,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4418 u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5166 u84 84) u114 114),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2346 u125 125),(R Z5741 u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,Z7068,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z550 12),Z4646,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1765,(R Z5275 u22 22),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5835,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3670,Z7219,Z3670,Z3670⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4969 u14 14) u29 29),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1969,(R (R Z5473 u91 91) u107 107),Z1969,Z1969⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6566 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3859,Z7497,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4203 u22 22) u32 32),Z7824,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u88 Z1118 88),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2180,(R Z5610 u32 32),Z2180,Z2180⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6891 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4451 u32 32),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1579 u29 29),(R Z5186 u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2406,Z5765,Z2406,Z2406⟩,⟨Z3439,(R Z7097 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z632,Z4698,Z632,Z632⟩,⟨(R u100 Z1852 100),(R Z5293 u22 22),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2629,(R Z5860 u114 114),Z2629,Z2629⟩,⟨Z3718,Z7258,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4988 u14 14) u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),(R Z5493 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2855 117),Z6743,(R u117 Z2855 117),(R u117 Z2855 117)⟩,⟨(R Z3915 u91 91),Z7550,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4082 u14 14),Z7614,(R u1 Z14 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5023 u14 14) u107 107) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z2052 u36 36),(R Z5532 u29 29),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u88 Z2914 88),Z6790,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4331 u91 91),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u88 Z1210 88),(R (R Z5120 u32 32) u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u12 Z2249 12),(R Z5633 u32 32),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3256,Z6926,Z3256,Z3256⟩⟩,⟨⟨Z436,(R Z4567 u114 114),Z436,Z436⟩,⟨(R u1 Z1672 1),(R (R Z5228 u22 22) u29 29),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2452 u107 107),(R Z5793 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3522,Z7154,Z3522,Z3522⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4919 u14 14) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1876,(R (R Z5430 u29 29) u91 91),Z1876,Z1876⟩,⟨Z2671,Z6162,Z2671,Z2671⟩,⟨Z3778,Z7338,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4132 u84 84) u91 91),(R Z7739 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5042 u14 14) u114 114),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u100 Z2074 100),(R (R (R Z5553 u29 29) u107 107) u114 114),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2955 121),Z6828,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4378 u29 29),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5152 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5716,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3333,(R Z7000 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z493,(R Z4603 u107 107),Z493,Z493⟩,⟨Z1731,(R Z5261 u22 22),Z1731,Z1731⟩,⟨Z2493,(R Z5817 u114 114),Z2493,Z2493⟩,⟨Z3620,Z7198,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4953 u14 14) u32 32) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1928,(R Z5459 u91 91),Z1928,Z1928⟩,⟨(R u117 Z2749 117),Z6394,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3826,(R Z7450 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4171 u84 84),(R Z7762 u28 28),(R u65 Z64 65)⟩,⟨(R u117 Z1056 117),(R (R Z5066 u22 22) u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2128 121),(R (R Z5575 u29 29) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z6878,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4433 u32 32) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1487,(R Z5171 u84 84),Z1487,Z1487⟩,⟨(R u126 Z2382 126),Z5750,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,Z7079,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z557 12),Z4662,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1789 u36 36),(R (R (R Z5279 u22 22) u107 107) u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2563,(R Z5840 u114 114),Z2563,Z2563⟩,⟨Z3675,Z7224,Z3675,Z3675⟩⟩,⟨⟨Z798,(R (R (R Z4973 u14 14) u29 29) u114 114),Z798,Z798⟩,⟨Z1974,(R (R Z5478 u91 91) u107 107),Z1974,Z1974⟩,⟨(R u126 Z2818 126),Z6714,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3863,(R Z7522 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4215 u22 22),Z7844,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5101 u84 84) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R Z5615 u32 32),Z2187,Z2187⟩,⟨Z3117,Z6895,Z3117,Z3117⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4462 u32 32),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1588,(R (R (R Z5209 u22 22) u32 32) u91 91),Z1588,Z1588⟩,⟨Z2413,Z5769,Z2413,Z2413⟩,⟨Z3447,Z7102,Z3447,Z3447⟩⟩,⟨⟨Z641,Z4706,Z641,Z641⟩,⟨(R u100 Z1856 100),(R (R Z5300 u22 22) u114 114),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2642,Z5867,Z2642,Z2642⟩,⟨Z3733,Z7268,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z843 65),(R Z5005 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2012 71),(R (R Z5498 u91 91) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2862 117),Z6749,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3955,Z7561,Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4091 u14 14),Z7625,(R u65 Z19 65)⟩,⟨Z922,(R (R Z5028 u14 14) u107 107),Z922,Z922⟩,⟨Z2058,(R Z5539 u29 29),Z2058,Z2058⟩,⟨(R Z2925 u128 128),Z6798,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z287,(R Z4338 u91 91),Z287,Z287⟩,⟨(R u88 Z1223 88),(R (R Z5126 u32 32) u84 84),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u12 Z2258 12),(R (R Z5641 u32 32) u114 114),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6956,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),Z4580,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u65 Z1692 65),(R (R Z5236 u22 22) u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,(R Z5797 u107 107),Z2461,Z2461⟩,⟨Z3564,Z7159,Z3564,Z3564⟩⟩,⟨⟨Z705,(R (R (R Z4924 u14 14) u22 22) u32 32),Z705,Z705⟩,⟨(R Z1897 u53 53),(R (R Z5435 u32 32) u91 91),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2679,Z6246,Z2679,Z2679⟩,⟨Z3784,(R Z7401 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z35,(R Z4145 u84 84),(R Z7746 u28 28),Z35⟩,⟨Z980,(R Z5048 u14 14),Z980,Z980⟩,⟨Z2083,(R (R Z5558 u29 29) u107 107),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z6842 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4394 u29 29),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5157 u84 84) u107 107),Z1358,Z1358⟩,⟨Z2325,(R Z5720 u107 107),Z2325,Z2325⟩,⟨Z3341,Z7039,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z503 12),Z4623,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1736 u36 36),(R Z5266 u22 22),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2503 u128 128),Z5822,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3641,Z7202,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4959 u14 14) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5464 u91 91) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2761 117),Z6474,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3830,Z7479,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4182 u84 84),(R Z7766 u28 28),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),(R (R Z5071 u22 22) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5585 u29 29),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z6882,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4438 u32 32),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5176 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2390 126),(R (R Z5755 u107 107) u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z7086,Z3388,Z3388⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4671,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1817 u107 107),(R (R Z5284 u22 22) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5845,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3696,(R Z7248 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4978 u14 14) u29 29),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1981 7),(R (R Z5482 u91 91) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2834,Z6727,Z2834,Z2834⟩,⟨Z3875,(R Z7527 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4230 u22 22) u114 114),Z7852,(R Z164 u36 36)⟩,⟨(R u7 Z1148 7),(R (R (R Z5106 u29 29) u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R (R (R Z5619 u32 32) u107 107) u114 114),Z2196,Z2196⟩,⟨(R Z3123 u128 128),Z6899,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4513,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1600 u91 91),(R (R Z5214 u22 22) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2426,(R Z5774 u114 114),Z2426,Z2426⟩,⟨Z3491,(R Z7128 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z649,(R (R (R Z4904 u14 14) u22 22) u84 84),Z649,Z649⟩,⟨(R u100 Z1860 100),(R Z5305 u22 22),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2649,Z5970,Z2649,Z2649⟩,⟨Z3739,Z7278,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z851 65),(R Z5010 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2019 71),(R Z5506 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2866 117),Z6755,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨(R (R Z4052 u14 14) u84 84),(R Z7568 u28 28),(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4103 u14 14),Z7631,(R u65 Z23 65)⟩,⟨Z938,(R Z5033 u14 14),Z938,Z938⟩,⟨Z2064,(R Z5543 u29 29),Z2064,Z2064⟩,⟨(R u57 Z2945 57),Z6804,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,(R (R Z4346 u91 91) u114 114),Z291,Z291⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5142 u84 84) u114 114),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u100 Z2282 100),(R Z5652 u32 32),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3319,Z6976,Z3319,Z3319⟩⟩,⟨⟨Z473,(R Z4590 u107 107),Z473,Z473⟩,⟨(R u65 Z1700 65),(R (R Z5240 u22 22) u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5802 u107 107) u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3572,Z7169,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4929 u14 14) u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u117 Z1903 117),(R (R Z5440 u32 32) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2689 u36 36),Z6294,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3799,Z7418,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4152 u84 84),(R Z7751 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5056 u14 14),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u57 Z2095 57),(R Z5564 u29 29),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6846 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4410 u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5162 u84 84) u107 107),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2336,Z5729,Z2336,Z2336⟩,⟨Z3355,Z7049,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4631,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u100 Z1749 100),(R Z5270 u22 22),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2507,(R Z5827 u114 114),Z2507,Z2507⟩,⟨Z3647,Z7211,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4964 u14 14) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1954,(R Z5468 u91 91),Z1954,Z1954⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6550 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3837,Z7486,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4195 u22 22) u91 91),Z7798,Z88⟩,⟨(R u88 Z1106 88),(R (R Z5092 u84 84) u91 91),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5601 u32 32),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3071,Z6886,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4446 u32 32) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1572,(R (R Z5181 u84 84) u114 114),Z1572,Z1572⟩,⟨Z2401,(R Z5760 u107 107),Z2401,Z2401⟩,⟨Z3428,Z7090,Z3428,Z3428⟩⟩,⟨⟨(R Z625 u29 29),(R Z4684 u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1848 100),(R Z5289 u22 22),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2613,Z5852,Z2613,Z2613⟩,⟨Z3712,(R Z7253 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4983 u14 14) u32 32),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1990 7),(R (R Z5488 u91 91) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2851 u53 53),Z6734,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3883,Z7535,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4247 u22 22),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5110 u29 29) u84 84),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2210,(R (R Z5624 u32 32) u107 107),Z2210,Z2210⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6907 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4546,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1605 u91 91),(R (R Z5219 u22 22) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2435,Z5781,Z2435,Z2435⟩,⟨Z3503,(R Z7133 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z682,(R (R Z4910 u14 14) u84 84),Z682,Z682⟩,⟨(R u100 Z1864 100),(R (R (R Z5418 u29 29) u32 32) u91 91),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2662,Z6030,Z2662,Z2662⟩,⟨Z3758,Z7287,Z3758,Z3758⟩⟩,⟨⟨Z859,(R Z5014 u14 14),Z859,Z859⟩,⟨Z2024,(R (R Z5511 u29 29) u32 32),Z2024,Z2024⟩,⟨Z2884,Z6761,Z2884,Z2884⟩,⟨(R (R Z4063 u14 14) u91 91),(R Z7591 u28 28),(R (R Z4063 u14 14) u91 91),(R (R Z4063 u14 14) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4071 u14 14) u32 32),(R Z7596 u28 28),(R u1 Z7 1)⟩,⟨(R Z887 u22 22),(R Z5020 u14 14),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2045,(R (R Z5516 u29 29) u32 32),Z2045,Z2045⟩,⟨Z2905,(R Z6783 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4319 u32 32) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5117 u32 32) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,(R Z5630 u32 32),Z2245,Z2245⟩,⟨(R (R Z3234 u61 61) u64 64),Z6913,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4559,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5225 u22 22) u29 29),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2449 u107 107),(R Z5789 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3515,Z7146,Z3515,Z3515⟩⟩,⟨⟨Z693,(R (R (R Z4915 u14 14) u84 84) u114 114),Z693,Z693⟩,⟨(R u100 Z1869 100),(R (R Z5426 u29 29) u91 91),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2667,Z6110,Z2667,Z2667⟩,⟨Z3763,Z7295,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4119 u14 14),(R Z7734 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5039 u14 14),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2071,(R Z5549 u29 29),Z2071,Z2071⟩,⟨(R u121 Z2951 121),Z6815,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z296,(R Z4366 u91 91),Z296,Z296⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5149 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2313,Z5712,Z2313,Z2313⟩,⟨Z3326,(R Z6997 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4599 u107 107) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1718,(R Z5258 u22 22),Z1718,Z1718⟩,⟨Z2485,(R Z5810 u107 107),Z2485,Z2485⟩,⟨Z3610,(R Z7192 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4935 u14 14) u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1919,(R Z5456 u91 91),Z1919,Z1919⟩,⟨(R (R Z2714 u84 84) u114 114),Z6374,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3823,(R Z7446 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4166 u84 84) u114 114),(R Z7759 u28 28),(R u1 Z45 1)⟩,⟨Z1051,(R (R Z5063 u22 22) u84 84),Z1051,Z1051⟩,⟨(R u121 Z2117 121),(R Z5571 u29 29),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),Z6866,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4427 u32 32),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5167 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z5742 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,Z7069,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z551 12),(R Z4650 u114 114),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1779,(R Z5276 u22 22),Z1779,Z1779⟩,⟨(R u121 Z2548 121),Z5836,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3671,Z7220,Z3671,Z3671⟩⟩,⟨⟨Z787,(R (R (R Z4970 u14 14) u29 29) u107 107),Z787,Z787⟩,⟨Z1971,(R (R Z5474 u91 91) u107 107),Z1971,Z1971⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6682,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3860,Z7498,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4209 u22 22),Z7827,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R Z5097 u84 84) u91 91),Z1121,Z1121⟩,⟨Z2183,(R (R Z5611 u32 32) u114 114),Z2183,Z2183⟩,⟨Z3105,Z6892,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z365 71),(R Z4458 u32 32),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1581,(R Z5190 u84 84),Z1581,Z1581⟩,⟨Z2407,Z5766,Z2407,Z2407⟩,⟨Z3441,Z7098,Z3441,Z3441⟩⟩,⟨⟨Z635,Z4699,Z635,Z635⟩,⟨(R u100 Z1853 100),(R Z5296 u22 22),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2632,(R Z5861 u114 114),Z2632,Z2632⟩,⟨Z3719,Z7261,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4989 u14 14) u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),(R (R Z5494 u91 91) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2856,Z6744,Z2856,Z2856⟩,⟨Z3935,Z7557,Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4083 u14 14),Z7615,(R u1 Z15 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5024 u14 14) u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z2053 u36 36),(R (R Z5533 u29 29) u107 107),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u88 Z2917 88),Z6791,(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4332 u91 91),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u88 Z1212 88),(R (R (R Z5121 u32 32) u84 84) u114 114),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u12 Z2252 12),(R Z5636 u32 32),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3257,(R Z6936 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z440,Z4570,Z440,Z440⟩,⟨(R u1 Z1675 1),(R (R (R Z5229 u22 22) u29 29) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2453 u107 107),(R Z5794 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3524,Z7155,Z3524,Z3524⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4920 u14 14) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1893,(R (R Z5432 u32 32) u91 91),Z1893,Z1893⟩,⟨Z2673,Z6178,Z2673,Z2673⟩,⟨Z3780,Z7340,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4136 u29 29) u84 84),(R Z7742 u28 28),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R (R Z5044 u14 14) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u100 Z2075 100),(R (R Z5554 u29 29) u107 107),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2956 121),(R Z6839 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4380 u29 29),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u26 Z1296 26),(R Z5154 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5717 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3335,Z7009,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z497 12),(R Z4610 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1732,(R (R Z5262 u22 22) u114 114),Z1732,Z1732⟩,⟨Z2495,Z5818,Z2495,Z2495⟩,⟨Z3632,Z7199,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4956 u14 14) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1931,(R Z5461 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2755 117),(R Z6410 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3827,(R Z7451 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4172 u84 84),(R Z7763 u28 28),(R u65 Z65 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5067 u22 22) u84 84) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2136,(R (R Z5576 u29 29) u114 114),Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6879,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4434 u32 32) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5172 u84 84) u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z5752,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z7080,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z559 12),Z4666,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1790 u36 36),(R (R Z5280 u22 22) u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2564,(R Z5841 u114 114),Z2564,Z2564⟩,⟨Z3689,(R Z7228 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z799,(R (R Z4974 u14 14) u29 29),Z799,Z799⟩,⟨Z1975,(R (R Z5479 u91 91) u107 107),Z1975,Z1975⟩,⟨Z2825,Z6717,Z2825,Z2825⟩,⟨Z3864,(R Z7523 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4218 u22 22) u107 107),Z7846,Z141⟩,⟨(R u7 Z1143 7),(R (R (R Z5102 u29 29) u32 32) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,(R Z5616 u32 32),Z2188,Z2188⟩,⟨(R Z3118 u128 128),Z6896,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4463 u32 32),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1589,(R (R Z5211 u22 22) u91 91),Z1589,Z1589⟩,⟨Z2418,Z5771,Z2418,Z2418⟩,⟨Z3449,Z7103,Z3449,Z3449⟩⟩,⟨⟨Z644,Z4707,Z644,Z644⟩,⟨(R u100 Z1857 100),(R (R Z5301 u22 22) u114 114),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2643,Z5868,Z2643,Z2643⟩,⟨Z3735,Z7269,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5006 u14 14) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2013 71),(R Z5500 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2863 117),Z6750,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R (R Z4049 u14 14) u84 84),Z7562,(R (R Z4049 u14 14) u84 84),(R (R Z4049 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4095 u14 14),Z7627,(R u65 Z20 65)⟩,⟨Z924,(R Z5029 u14 14),Z924,Z924⟩,⟨Z2059,(R Z5540 u29 29),Z2059,Z2059⟩,⟨(R u57 Z2939 57),Z6801,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z288,(R Z4339 u91 91),Z288,Z288⟩,⟨(R u88 Z1224 88),(R Z5138 u84 84),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u12 Z2261 12),(R Z5645 u32 32),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6957,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4582,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u65 Z1694 65),(R (R Z5237 u22 22) u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,(R Z5799 u107 107),Z2463,Z2463⟩,⟨Z3568,Z7163,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4926 u14 14) u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1899,(R (R Z5436 u32 32) u91 91),Z1899,Z1899⟩,⟨Z2681,(R Z6254 u28 28),Z2681,Z2681⟩,⟨Z3786,Z7407,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4146 u84 84),(R Z7747 u28 28),(R u1 Z36 1)⟩,⟨Z986,(R Z5049 u14 14),Z986,Z986⟩,⟨(R u57 Z2086 57),(R (R Z5560 u29 29) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),(R Z6843 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4399 u29 29) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),(R (R Z5158 u84 84) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2330,(R Z5722 u107 107),Z2330,Z2330⟩,⟨Z3351,Z7040,Z3351,Z3351⟩⟩,⟨⟨Z519,(R Z4627 u114 114),Z519,Z519⟩,⟨(R Z1738 u36 36),(R Z5267 u22 22),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2504 u128 128),(R Z5823 u114 114),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3642,(R Z7205 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4960 u14 14) u91 91) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5465 u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2764 117),(R Z6534 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3831,Z7481,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4184 u84 84),(R Z7767 u28 28),(R u65 Z69 65)⟩,⟨Z1070,(R (R Z5072 u22 22) u84 84),Z1070,Z1070⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5586 u29 29),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z6883,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4439 u32 32),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1499 u125 125),(R Z5177 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2391 126),(R Z5756 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,Z7087,Z3390,Z3390⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4674 u114 114),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u100 Z1845 100),(R Z5285 u22 22),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5846,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3707,(R Z7249 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4980 u14 14) u32 32),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1984 7),(R Z5485 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u53 53),Z6729,(R Z2848 u53 53),(R Z2848 u53 53)⟩,⟨Z3880,(R Z7528 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4231 u22 22) u114 114),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5107 u29 29) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R (R Z5620 u32 32) u107 107),Z2198,Z2198⟩,⟨(R u126 Z3204 126),Z6900,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4515,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1601 u91 91),(R (R Z5215 u22 22) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2429,(R Z5776 u114 114),Z2429,Z2429⟩,⟨Z3498,(R Z7129 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z651,(R (R (R Z4906 u14 14) u84 84) u91 91),Z651,Z651⟩,⟨(R u100 Z1861 100),(R Z5306 u22 22),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2658,Z5974,Z2658,Z2658⟩,⟨Z3753,Z7279,Z3753,Z3753⟩⟩,⟨⟨(R u65 Z853 65),(R Z5011 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2021 71),(R Z5507 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2868,Z6756,Z2868,Z2868⟩,⟨(R (R Z4055 u14 14) u22 22),(R Z7588 u28 28),(R (R Z4055 u14 14) u22 22),(R (R Z4055 u14 14) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4114 u14 14),Z7632,(R u65 Z24 65)⟩,⟨Z940,(R Z5034 u14 14),Z940,Z940⟩,⟨(R u100 Z2067 100),(R Z5544 u29 29),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2946 57),Z6805,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,(R (R Z4347 u91 91) u114 114),Z292,Z292⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5145 u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u100 Z2285 100),(R Z5708 u107 107),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3321,(R Z6993 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z484,(R Z4591 u107 107),Z484,Z484⟩,⟨(R u65 Z1701 65),(R (R (R Z5241 u22 22) u32 32) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5804 u107 107) u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3574,Z7170,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4930 u14 14) u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u117 Z1905 117),(R (R Z5441 u32 32) u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2697,(R Z6310 u28 28),Z2697,Z2697⟩,⟨Z3800,Z7419,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4154 u84 84) u107 107),(R Z7752 u28 28),(R u1 Z41 1)⟩,⟨Z1023,(R (R (R Z5058 u22 22) u84 84) u91 91),Z1023,Z1023⟩,⟨(R u57 Z2097 57),(R (R Z5566 u29 29) u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,(R Z6847 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z325 71),(R Z4412 u29 29),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5163 u84 84) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2342 u125 125),Z5733,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,Z7050,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4640,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u100 Z1751 100),(R (R Z5271 u22 22) u114 114),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2509 57),Z5829,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7212,Z3649,Z3649⟩⟩,⟨⟨Z758,(R (R Z4965 u14 14) u91 91),Z758,Z758⟩,⟨Z1955,(R Z5470 u91 91),Z1955,Z1955⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6554 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3840,Z7488,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4198 u22 22) u29 29),Z7802,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1108,Z1108⟩,⟨Z2164,(R (R Z5602 u32 32) u114 114),Z2164,Z2164⟩,⟨(R (R Z3092 u58 58) u64 64),Z6887,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4447 u32 32) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5182 u84 84) u114 114),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2402,Z5761,Z2402,Z2402⟩,⟨Z3433,Z7091,Z3433,Z3433⟩⟩,⟨⟨Z628,(R Z4687 u114 114),Z628,Z628⟩,⟨(R u100 Z1849 100),(R Z5290 u22 22),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2619,(R Z5854 u114 114),Z2619,Z2619⟩,⟨Z3713,(R Z7254 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4984 u14 14) u32 32),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1992 7),(R Z5489 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2852 117),Z6735,(R u117 Z2852 117),(R u117 Z2852 117)⟩,⟨Z3884,Z7541,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4248 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R Z5112 u29 29) u84 84),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2212,(R Z5625 u32 32),Z2212,Z2212⟩,⟨Z3211,Z6909,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),(R Z4554 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u88 Z1637 88),(R (R Z5220 u22 22) u91 91),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2437,Z5782,Z2437,Z2437⟩,⟨Z3505,(R Z7134 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z685,(R (R Z4911 u14 14) u84 84),Z685,Z685⟩,⟨(R u100 Z1865 100),(R (R Z5420 u29 29) u91 91),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2663,Z6038,Z2663,Z2663⟩,⟨Z3759,Z7288,Z3759,Z3759⟩⟩,⟨⟨Z864,(R (R Z5015 u14 14) u114 114),Z864,Z864⟩,⟨Z2030,(R (R (R Z5512 u29 29) u32 32) u107 107),Z2030,Z2030⟩,⟨(R (R Z2899 u54 54) u64 64),Z6762,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R (R Z4066 u14 14) u29 29),(R Z7592 u28 28),(R (R Z4066 u14 14) u29 29),(R (R Z4066 u14 14) u29 29)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4072 u14 14) u32 32),Z7603,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5021 u14 14) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2050,(R (R Z5519 u29 29) u32 32),Z2050,Z2050⟩,⟨(R u88 Z2908 88),Z6786,(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4326 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5118 u32 32) u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2246 12),(R Z5631 u32 32),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3254,Z6915,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z430 65),Z4562,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5226 u22 22) u29 29) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2450 u107 107),(R (R Z5790 u107 107) u114 114),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3519,Z7147,Z3519,Z3519⟩⟩,⟨⟨Z696,(R (R Z4916 u14 14) u84 84),Z696,Z696⟩,⟨(R u100 Z1870 100),(R (R Z5428 u29 29) u91 91),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2668,Z6114,Z2668,Z2668⟩,⟨Z3775,(R Z7297 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4122 u22 22) u84 84),(R Z7736 u28 28),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5040 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2072,(R Z5550 u29 29),Z2072,Z2072⟩,⟨(R u121 Z2952 121),Z6816,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z297,(R (R Z4370 u29 29) u32 32),Z297,Z297⟩,⟨(R u121 Z1279 121),(R Z5150 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5714,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3327,(R Z6998 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4600 u107 107) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1720,(R (R Z5259 u22 22) u107 107),Z1720,Z1720⟩,⟨Z2487,(R Z5815 u107 107),Z2487,Z2487⟩,⟨Z3611,Z7193,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4936 u14 14) u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1924,(R Z5457 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2746 117),Z6382,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3824,(R Z7448 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4167 u84 84) u114 114),(R Z7760 u28 28),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2119 121),(R (R Z5572 u29 29) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3029 57),Z6874,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4430 u32 32),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1484,(R Z5169 u84 84),Z1484,Z1484⟩,⟨(R u126 Z2377 126),Z5744,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,(R Z7072 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z553 12),Z4654,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1787 u36 36),(R (R Z5277 u22 22) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5837,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3672,Z7222,Z3672,Z3672⟩⟩,⟨⟨Z788,(R (R Z4971 u14 14) u29 29),Z788,Z788⟩,⟨Z1972,(R (R (R Z5475 u91 91) u107 107) u114 114),Z1972,Z1972⟩,⟨(R u126 Z2812 126),Z6694,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3861,Z7499,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4211 u22 22),Z7830,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5099 u84 84) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2185,(R Z5612 u32 32),Z2185,Z2185⟩,⟨Z3106,Z6893,Z3106,Z3106⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4459 u32 32),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1582,(R Z5191 u84 84),Z1582,Z1582⟩,⟨Z2408,Z5767,Z2408,Z2408⟩,⟨Z3443,Z7099,Z3443,Z3443⟩⟩,⟨⟨Z637,Z4703,Z637,Z637⟩,⟨(R u100 Z1854 100),(R Z5297 u22 22),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2634,(R Z5862 u114 114),Z2634,Z2634⟩,⟨Z3722,Z7266,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4990 u14 14) u32 32),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2007 71),(R (R Z5496 u91 91) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2859,Z6745,Z2859,Z2859⟩,⟨(R Z3939 u107 107),Z7558,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4086 u14 14) u107 107),Z7623,(R u1 Z17 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5026 u14 14) u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z2055 u36 36),(R (R Z5536 u29 29) u114 114),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u88 Z2920 88),Z6793,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨Z285,(R (R Z4334 u91 91) u107 107),Z285,Z285⟩,⟨(R u88 Z1217 88),(R (R Z5124 u32 32) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2254,(R (R Z5638 u32 32) u114 114),Z2254,Z2254⟩,⟨(R (R Z3258 u125 125) u128 128),Z6946,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4571,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u1 Z1678 1),(R (R Z5233 u22 22) u29 29),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2454,(R Z5795 u107 107),Z2454,Z2454⟩,⟨Z3525,Z7156,Z3525,Z3525⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4922 u14 14) u22 22) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1894 u53 53),(R (R Z5433 u32 32) u91 91),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2675,(R Z6194 u28 28),Z2675,Z2675⟩,⟨Z3782,(R Z7357 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4138 u32 32) u84 84),(R Z7743 u28 28),(R u65 Z33 65)⟩,⟨Z973,(R (R Z5045 u14 14) u114 114),Z973,Z973⟩,⟨Z2076,(R (R Z5556 u29 29) u107 107),Z2076,Z2076⟩,⟨(R u121 Z2957 121),(R Z6840 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4382 u29 29),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5155 u84 84),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R Z2321 u61 61),(R Z5718 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,Z7024,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z499 12),(R Z4614 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1734 u36 36),(R Z5263 u22 22),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2498,Z5820,Z2498,Z2498⟩,⟨Z3633,Z7200,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4957 u14 14) u91 91) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1937,(R Z5462 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2757 117),Z6430,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3828,Z7470,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4178 u84 84),(R Z7764 u28 28),(R u65 Z66 65)⟩,⟨(R u117 Z1062 117),(R (R Z5068 u22 22) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2145,(R Z5579 u29 29),Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z6880,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R (R Z4435 u32 32) u107 107),Z334,Z334⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5173 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R Z5753 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z7082,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z561 12),Z4667,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1791,(R (R Z5282 u22 22) u107 107),Z1791,Z1791⟩,⟨Z2570,(R Z5842 u114 114),Z2570,Z2570⟩,⟨Z3690,Z7231,Z3690,Z3690⟩⟩,⟨⟨Z800,(R (R Z4976 u14 14) u29 29),Z800,Z800⟩,⟨Z1976,(R (R Z5480 u91 91) u107 107),Z1976,Z1976⟩,⟨Z2830,Z6718,Z2830,Z2830⟩,⟨Z3866,(R Z7524 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z153,(R Z4223 u22 22),Z7849,Z153⟩,⟨(R u7 Z1145 7),(R (R Z5104 u29 29) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2191,(R (R Z5617 u32 32) u107 107),Z2191,Z2191⟩,⟨(R Z3119 u128 128),Z6897,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4466 u32 32),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨Z1594,(R (R Z5212 u22 22) u91 91),Z1594,Z1594⟩,⟨Z2420,Z5772,Z2420,Z2420⟩,⟨Z3472,Z7104,Z3472,Z3472⟩⟩,⟨⟨Z646,Z4724,Z646,Z646⟩,⟨(R u100 Z1858 100),(R (R Z5302 u22 22) u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2645,Z5872,Z2645,Z2645⟩,⟨Z3737,Z7270,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z847 65),(R Z5007 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2016 71),(R Z5501 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2864 117),Z6751,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨(R (R Z4050 u14 14) u84 84),Z7564,(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4099 u14 14) u114 114),Z7628,(R u65 Z21 65)⟩,⟨Z926,(R (R Z5030 u14 14) u114 114),Z926,Z926⟩,⟨(R u100 Z2061 100),(R Z5541 u29 29),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2940 57),Z6802,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z289,(R Z4342 u91 91),Z289,Z289⟩,⟨(R u88 Z1228 88),(R (R Z5139 u84 84) u107 107),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u100 Z2279 100),(R Z5646 u32 32),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4583,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u65 Z1695 65),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,(R Z5800 u107 107),Z2472,Z2472⟩,⟨Z3569,Z7165,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4927 u14 14) u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u117 Z1900 117),(R (R (R Z5437 u32 32) u91 91) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2684,Z6258,Z2684,Z2684⟩,⟨Z3787,Z7409,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4147 u84 84),(R Z7749 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5054 u14 14),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u57 Z2089 57),(R Z5561 u29 29),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6844 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4402 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5159 u84 84) u107 107) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,(R Z5724 u107 107),Z2332,Z2332⟩,⟨Z3352,(R Z7043 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4628 u114 114),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u100 Z1739 100),(R (R Z5268 u22 22) u107 107),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2505 u128 128),(R Z5825 u114 114),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3644,Z7207,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4961 u14 14) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1952,(R Z5466 u91 91),Z1952,Z1952⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6538 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3833,Z7483,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4186 u84 84),(R Z7768 u28 28),(R u65 Z70 65)⟩,⟨(R u88 Z1103 88),(R (R (R Z5088 u29 29) u84 84) u91 91),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2160 u58 58),(R (R Z5599 u32 32) u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3055 121),Z6884,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4442 u32 32),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1553,(R (R Z5178 u84 84) u114 114),Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z5758 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,Z7088,Z3425,Z3425⟩⟩,⟨⟨Z599,(R Z4675 u114 114),Z599,Z599⟩,⟨(R u100 Z1846 100),(R (R Z5286 u22 22) u114 114),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5850,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3708,(R Z7250 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4981 u14 14) u32 32),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1986 7),(R Z5486 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2849 u53 53),Z6731,(R Z2849 u53 53),(R Z2849 u53 53)⟩,⟨Z3881,(R Z7529 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z194,(R Z4235 u22 22),Z194,Z194⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5108 u29 29) u84 84),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2200,(R (R Z5622 u32 32) u107 107),Z2200,Z2200⟩,⟨(R u126 Z3205 126),Z6903,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4523,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1602 u91 91),(R (R (R Z5216 u22 22) u91 91) u114 114),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2430,(R Z5777 u114 114),Z2430,Z2430⟩,⟨Z3500,(R Z7130 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z679,(R (R (R Z4907 u14 14) u29 29) u84 84),Z679,Z679⟩,⟨(R u100 Z1862 100),(R Z5310 u22 22),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2660,(R Z5990 u28 28),Z2660,Z2660⟩,⟨Z3754,Z7283,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5012 u14 14) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2022 71),(R Z5508 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2876,Z6757,Z2876,Z2876⟩,⟨(R (R Z4056 u14 14) u22 22),(R Z7589 u28 28),(R (R Z4056 u14 14) u22 22),(R (R Z4056 u14 14) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4115 u14 14),(R Z7647 u28 28),(R u65 Z25 65)⟩,⟨Z941,(R Z5035 u14 14),Z941,Z941⟩,⟨(R u100 Z2068 100),(R (R Z5545 u29 29) u114 114),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2947 57),(R Z6808 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,(R Z4350 u91 91),Z293,Z293⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5146 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5709,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3322,(R Z6994 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4594 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R (R Z5242 u22 22) u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2481,(R (R Z5805 u107 107) u114 114),Z2481,Z2481⟩,⟨Z3575,Z7172,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4931 u14 14) u22 22) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u117 Z1909 117),(R (R Z5442 u32 32) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u100 Z2698 100),Z6342,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3818,Z7421,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4158 u84 84),(R Z7753 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5059 u22 22) u29 29) u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u57 Z2099 57),(R Z5567 u29 29),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3019 57),Z6852,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4415 u29 29),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5164 u84 84) u107 107),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2344 u125 125),Z5735,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,Z7051,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z547 12),Z4643,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u100 Z1753 100),(R Z5272 u22 22),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2515 57),Z5830,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,Z7213,Z3651,Z3651⟩⟩,⟨⟨(R u12 Z765 12),(R (R (R Z4966 u14 14) u29 29) u32 32),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1956,(R Z5471 u91 91),Z1956,Z1956⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6558 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3854,(R Z7491 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4199 u22 22) u29 29),Z7820,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 Z1114 88),(R (R Z5094 u84 84) u91 91),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2175,(R (R Z5608 u32 32) u107 107),Z2175,Z2175⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6888,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4448 u32 32) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5184 u84 84),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2403,(R Z5762 u114 114),Z2403,Z2403⟩,⟨Z3434,Z7092,Z3434,Z3434⟩⟩,⟨⟨Z629,(R Z4688 u114 114),Z629,Z629⟩,⟨(R u100 Z1850 100),(R Z5291 u22 22),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2620,(R Z5855 u114 114),Z2620,Z2620⟩,⟨Z3715,(R Z7255 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z811,(R (R (R Z4985 u14 14) u32 32) u114 114),Z811,Z811⟩,⟨(R u7 Z1993 7),(R Z5491 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2853 117),(R Z6738 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩,⟨Z3885,Z7543,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4251 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5113 u29 29) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,(R (R Z5626 u32 32) u114 114),Z2213,Z2213⟩,⟨Z3231,Z6910,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R Z4555 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1638,(R (R Z5221 u22 22) u91 91),Z1638,Z1638⟩,⟨Z2441,Z5786,Z2441,Z2441⟩,⟨Z3506,(R Z7135 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z687,(R (R (R Z4912 u14 14) u84 84) u107 107),Z687,Z687⟩,⟨(R u100 Z1866 100),(R (R Z5423 u29 29) u91 91),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2664,Z6046,Z2664,Z2664⟩,⟨Z3760,Z7289,Z3760,Z3760⟩⟩,⟨⟨(R u26 Z873 26),(R Z5016 u14 14),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2032,(R (R Z5513 u29 29) u32 32),Z2032,Z2032⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),(R Z6769 u28 28),(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩,⟨(R (R Z4067 u14 14) u29 29),(R Z7593 u28 28),(R (R Z4067 u14 14) u29 29),(R (R Z4067 u14 14) u29 29)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34532 ok34532)
