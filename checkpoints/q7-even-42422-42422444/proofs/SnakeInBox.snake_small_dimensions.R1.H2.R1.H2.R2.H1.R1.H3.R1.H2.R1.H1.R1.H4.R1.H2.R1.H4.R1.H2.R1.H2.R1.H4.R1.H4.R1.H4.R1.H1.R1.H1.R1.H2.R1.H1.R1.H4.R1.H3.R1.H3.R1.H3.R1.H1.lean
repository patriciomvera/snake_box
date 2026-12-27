import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s39499 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 972888576092618772) (lf 57349)) (node (lf 12013854883) (lf 981901276328181844) (lf 127555697705040) (lf 12013854883)) (node (lf 48933703852103) (lf 1026937269984591926) (lf 48933703852103) (lf 48933703852103)) (node (lf 127558718603428) (lf 1130534361642156102) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1138699) (lf 3195245) (lf 104465953931290) (lf 1138699)) (node (lf 1417261) (lf 864776894657511452) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8634031095177303195712) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962027) (lf 8560009900915381501960) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 792721505079361672) (lf 9060139048) (lf 7305676355290286866468) (lf 792721505079361672)) (node (lf 1466515) (lf 109955995058216) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 9150639022727563657306) (lf 118211661586583) (lf 118211661586583)) (node (lf 974951) (lf 8191264170624869285896) (lf 974951) (lf 974951))) (node (node (lf 1286173) (lf 125351036895243) (lf 104465954062378) (lf 1286173)) (node (lf 13624729795) (lf 963864884029112364) (lf 13624729795) (lf 13624729795)) (node (lf 1810589) (lf 1130534358689366042) (lf 1810589) (lf 1810589)) (node (lf 3326221) (lf 972881982512627724) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335429) (lf 3260743) (lf 828753600967917590) (lf 1335429)) (node (lf 15369347237) (lf 1035945571099918422) (lf 999910180702109770) (lf 15369347237)) (node (lf 119310502125765) (lf 1117019159478976566) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805324288167) (lf 7453115184498247565320) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293082253) (lf 3424633) (lf 909811792493494298) (lf 95118293082253)) (node (lf 95119232770189) (lf 1053928081825677340) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 9150639008433912496192) (lf 5704933395) (lf 5704933395)) (node (lf 7449960495) (lf 7969741112153366380552) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182981046450943836164) (lf 125351036780555) (lf 7453376408669798318116) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 900825483422728232) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901719) (lf 1130522262853320712) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315186392) (lf 747674506507747340) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120957017759884) (lf 117656804573242) (lf 882806693846089776) (lf 120957017759884)) (node (lf 117111478853827) (lf 8043681230626878980140) (lf 117111478853827) (lf 117111478853827)) (node (lf 122610177982670) (lf 1130525563267301412) (lf 122610177982670) (lf 122610177982670)) (node (lf 3293463) (lf 891795194289242132) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 972881983183716374) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1117018061242564708) (lf 909835981749305414) (lf 1035923583015338118)) (node (lf 1663051) (lf 1117002666804314170) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 6051207670890045292552) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187979) (lf 3408255) (lf 7453250305681208459296) (lf 1187979)) (node (lf 12819243183) (lf 9150485866255372320796) (lf 12819243183) (lf 12819243183)) (node (lf 51133264076869) (lf 8634103157169387765832) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753462165680) (lf 8560081958509419560968) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 12416376969) (lf 94561892663307) (lf 104465954029606) (lf 12416376969)) (node (lf 105565935485086) (lf 981901273039798312) (lf 105565935485086) (lf 105565935485086)) (node (lf 1117012018962530504) (lf 137999044263956) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 210014640652382) (lf 675616915288408076) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14966579351) (lf 900825483422728203) (lf 8191246178216592326704) (lf 14966579351)) (node (lf 1630279) (lf 8486484153190006341676) (lf 1630279) (lf 1630279)) (node (lf 1585317652275527712) (lf 1130514568553513002) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3162407) (lf 104464610787348) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3375461) (lf 7969714100451206758426) (lf 319495)) (node (lf 10920940892388331913224) (lf 1026906483658653724) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14832722061) (lf 1053967664244621370) (lf 14832722061) (lf 14832722061)) (node (lf 136904835915977) (lf 855768600722751496) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140957193) (lf 864776894657298443) (lf 882793493264105504) (lf 1140957193)) (node (lf 35737416572945) (lf 9150611967044938924060) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641470487) (lf 9150621005030519259220) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023603) (lf 1044939576282251272) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 1116987274648551468) (lf 882796791798988838) (lf 50029725442067)) (node (lf 141300197695649) (lf 1053968763756265512) (lf 141300197695649) (lf 141300197695649)) (node (lf 9224371956933029675162) (lf 1130534358420930582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 855775198061051916) (lf 3350935) (lf 3350935))) (node (node (lf 12953329821) (lf 1116998268757737483) (lf 891820490707484740) (lf 12953329821)) (node (lf 127007083520195) (lf 900825483422728246) (lf 127007083520195) (lf 127007083520195)) (node (lf 1876069) (lf 16845832272) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 111063023042580) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 127550328799252) (lf 548869)) (node (lf 1351717) (lf 1035944471588290644) (lf 1071978769453793374) (lf 1351717)) (node (lf 48933166964745) (lf 981902372551442486) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 138003608223824) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 3285391) (lf 972878684917268506) (lf 614411)) (node (lf 59926672416811) (lf 981870486713974812) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 8486466149786613104704) (lf 14966972619) (lf 14966972619)) (node (lf 1126030764498763946) (lf 828752500516749320) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1812127763) (lf 9328607272) (lf 7453277329477995986980) (lf 1812127763)) (node (lf 1458340) (lf 125351036895272) (lf 1458340) (lf 1458340)) (node (lf 135804116066455) (lf 16845881461) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 999873890375827464) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 128649974431755) (lf 972878685991010346) (lf 15944730714125)) (node (lf 15235375299) (lf 1053936877918699564) (lf 15235375299) (lf 15235375299)) (node (lf 778331) (lf 138001058627616) (lf 778331) (lf 778331)) (node (lf 3260687) (lf 882782498147827724) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3195211) (lf 747680006884605974) (lf 1335431)) (node (lf 1368103) (lf 1117010364392734806) (lf 122058542137424) (lf 1368103)) (node (lf 119310502125705) (lf 963875879145439290) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805726941383) (lf 8781280757807751200776) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10537246853) (lf 3539321) (lf 8781559990880253329434) (lf 10537246853)) (node (lf 96768634470540) (lf 7896071240443822080028) (lf 96768634470540) (lf 96768634470540)) (node (lf 14430150867) (lf 8486457146985404858440) (lf 14430150867) (lf 14430150867)) (node (lf 16040943847) (lf 828755799051681800) (lf 16040943847) (lf 16040943847))) (node (node (lf 30238650327059) (lf 126453166161960) (lf 8560181053094384680996) (lf 30238650327059)) (node (lf 11584825526706189451290) (lf 1026926274868150312) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426865737) (lf 1130491476795719692) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058409375531192) (lf 104463000043532) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6375612447) (lf 125353386082362) (lf 972878686393663536) (lf 6375612447)) (node (lf 125908377182403) (lf 9150485875051465343020) (lf 125908377182403) (lf 125908377182403)) (node (lf 122609909481630) (lf 138001058676774) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244315) (lf 999881586956746772) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 7969885235038023893014) (lf 4630618117)) (node (lf 26940786663461) (lf 1117019160485757030) (lf 8560262136579375169606) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 1035944469373550650) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273269289) (lf 855766401699463176) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695889) (lf 3539327) (lf 8560081971703559094304) (lf 1695889)) (node (lf 16040452267) (lf 8634031075386093895708) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 9150639012831959007304) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974965) (lf 891813890416492552) (lf 974965) (lf 974965))) (node (node (lf 14563942537) (lf 900814492534374444) (lf 101166210482214) (lf 14563942537)) (node (lf 175926223011888) (lf 1117009263874179112) (lf 175926223011888) (lf 175926223011888)) (node (lf 52232909840411) (lf 138001997414420) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105593) (lf 7305604284502109274124) (lf 2105593) (lf 2105593))) (node (node (lf 35736342749213) (lf 981890277923356683) (lf 8560199074089963962416) (lf 35736342749213)) (node (lf 47834058006599) (lf 8634103141776224976940) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181492323) (lf 1130534359763107882) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 101166210138132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3506533) (lf 828753601236353050) (lf 1368199)) (node (lf 58827831894059) (lf 774704901438930972) (lf 58827831894059) (lf 58827831894059)) (node (lf 13557596300) (lf 1117021358502264890) (lf 13557596300) (lf 13557596300)) (node (lf 16712016073) (lf 693629114774667272) (lf 16712016073) (lf 16712016073))) (node (node (lf 2214731785) (lf 963856091493089308) (lf 8560181050895361425440) (lf 2214731785)) (node (lf 11879702701) (lf 94561892663336) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 8634058128869695373398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 882780299124572168) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 9328607286) (lf 8560181054193896308774) (lf 85231410240267290920763402)) (node (lf 1153027620231119008) (lf 864785690750533676) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1810525) (lf 765696606900404250) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 981894678989979720) (lf 108863999836230) (lf 1335331)) (node (lf 127008023044291) (lf 1026926274868150326) (lf 127008023044291) (lf 127008023044291)) (node (lf 59930430971973) (lf 138001998397510) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260721) (lf 108864402407444) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 7453178242589612261398) (lf 548875)) (node (lf 55528357404677) (lf 1117009264881107028) (lf 999906882167226436) (lf 55528357404677)) (node (lf 44535120437257) (lf 1117010363385823286) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029808136231) (lf 1130534363252768862) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3359091) (lf 7305793443383040573466) (lf 1663115)) (node (lf 59926403964941) (lf 1116978477548355612) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 8486484164185122619456) (lf 16040845519) (lf 16040845519)) (node (lf 7315742821) (lf 8560027915313891016712) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013723795) (lf 109960491499560) (lf 891813892295540772) (lf 12013723795)) (node (lf 1396180759362289702) (lf 105557411708968) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9076770979996205891734) (lf 1130488177992351752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136356019618006) (lf 8560262102494514708488) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 85837127663781805736280076) (lf 136348770959414) (lf 972881984525893674) (lf 85837127663781805736280076)) (node (lf 55531042021443) (lf 7896071249239915102252) (lf 55531042021443) (lf 55531042021443)) (node (lf 778319) (lf 137999447359520) (lf 778319) (lf 778319)) (node (lf 3195157) (lf 8191246158425383026700) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3211601) (lf 792716003158392854) (lf 1597579)) (node (lf 56628540153895) (lf 1035947767908483083) (lf 1071978769856446558) (lf 56628540153895)) (node (lf 128106595131529) (lf 1053947873035026490) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266394310) (lf 882780298318872584) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 139275) (lf 3391869) (lf 7453223284083444187168) (lf 139275)) (node (lf 3288719403) (lf 8633941003393546321948) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 8412679177889687191624) (lf 14698602707) (lf 14698602707)) (node (lf 16040911023) (lf 8191120055436793167880) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044239291965446) (lf 136347495235591) (lf 1044925280483409956) (lf 10256777044239291965446)) (node (lf 4094124061) (lf 954873077803057192) (lf 4094124061) (lf 4094124061)) (node (lf 136903762043093) (lf 1130500272888872972) (lf 136903762043093) (lf 136903762043093)) (node (lf 893021) (lf 76971182817292) (lf 893021) (lf 893021))) (node (node (lf 10805829787) (lf 126450682773515) (lf 999903582692818992) (lf 10805829787)) (node (lf 125908377215173) (lf 8486457131592242069548) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376071249) (lf 1130514568285077542) (lf 6376071249) (lf 6376071249)) (node (lf 3490077) (lf 84667764260884) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 7969903249436533407766) (lf 11074084997)) (node (lf 57727649128487) (lf 774704900767809564) (lf 1044946171204337738) (lf 57727649128487)) (node (lf 14698504387) (lf 1035945568885194810) (lf 14698504387) (lf 14698504387)) (node (lf 66527500509225) (lf 675614716265152520) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302663) (lf 126452897726475) (lf 891817190561988640) (lf 1302663)) (node (lf 8781505959783715651750) (lf 8634040082585348653084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 120960776315090) (lf 9150548947436481200212) (lf 120960776315090) (lf 120960776315090)) (node (lf 974899) (lf 999900281473581064) (lf 974899) (lf 974899))) (node (node (lf 118757994446984) (lf 981879286095626284) (lf 1071957877524906022) (lf 118757994446984)) (node (lf 1441187618913386528) (lf 1053959967663112232) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765561280206010400794) (lf 1130496975025029142) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3187075) (lf 7305631306099873546252) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 1035933476472012864) (lf 107764891713604) (lf 2214830097)) (node (lf 56630151012419) (lf 105557411708982) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772459235) (lf 138000521101360) (lf 15772459235) (lf 15772459235)) (node (lf 3162411) (lf 91264834125844) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3424615) (lf 828755800259641370) (lf 9740061023700435124228)) (node (lf 90068884532267569981440010) (lf 7822194192156302082076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 8412616123096857378880) (lf 1695823) (lf 1695823)) (node (lf 59930565173323) (lf 6051252706886319079432) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 5436088337) (lf 1035913685262712860) (lf 8560199065293870940192) (lf 5436088337)) (node (lf 11879686289) (lf 963864884028997672) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748167) (lf 8634112172065223917654) (lf 119311441748167) (lf 119311441748167)) (node (lf 991349) (lf 8781532959386884407304) (lf 991349) (lf 991349))) (node (node (lf 87421711769747) (lf 109960491499574) (lf 8560199068592405823526) (lf 87421711769747)) (node (lf 4765294659) (lf 981879282806997036) (lf 4765294659) (lf 4765294659)) (node (lf 761941) (lf 138001461231642) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 104465953816588) (lf 3260681) (lf 3260681))) (node (node (lf 3422904355) (lf 1035937874518523976) (lf 1071965575314260038) (lf 3422904355)) (node (lf 8486466154191170060422) (lf 954873077803057206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678058756990325784612) (lf 138003206357080) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3408183) (lf 127556100358164) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 720658409120333846) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 981902372551442443) (lf 999907981678854214) (lf 11611185315)) (node (lf 57730333810761) (lf 1117012562409111606) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608643239) (lf 828739306377019400) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9887580933094851559428) (lf 3539315) (lf 891797393983979546) (lf 9887580933094851559428)) (node (lf 90673421238057828838834188) (lf 963856087936090140) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 8634103152771341254720) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999))) (node (node (lf 945853788618670227) (lf 117657073008680) (lf 909831589339938852) (lf 945853788618670227)) (node (lf 1581241) (lf 125351036928040) (lf 1581241) (lf 1581241)) (node (lf 5973401685) (lf 138001461084168) (lf 5973401685) (lf 5973401685)) (node (lf 1693419988264583256) (lf 675616911396077580) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 87971467575436) (lf 109960491499578) (lf 909820588586516522) (lf 87971467575436)) (node (lf 11953868501719538221060) (lf 8633941012189639344172) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6376087631) (lf 1130500274499485732) (lf 6376087631) (lf 6376087631)) (node (lf 3162391) (lf 8560199054298754662412) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 101165136740374) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1035953267681312868) (lf 8560181070686570725444) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 981894675969933370) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 972852292208459784) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385055) (lf 3506557) (lf 7305658338692754096160) (lf 385055)) (node (lf 7449468971) (lf 8043681221830785957916) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 8412697192288196706376) (lf 14698569875) (lf 14698569875)) (node (lf 16040927409) (lf 7305703361494888349704) (lf 16040927409) (lf 16040927409))) (node (node (lf 963857191810515078) (lf 94561624227847) (lf 828759099599880230) (lf 963857191810515078)) (node (lf 105565935485086) (lf 1035937872303685672) (lf 105565935485086) (lf 105565935485086)) (node (lf 16711885015) (lf 909804098395127820) (lf 16711885015) (lf 16711885015)) (node (lf 2105595) (lf 1071933684510261260) (lf 2105595) (lf 2105595))) (node (node (lf 10671579287) (lf 136347495383051) (lf 882802289357127728) (lf 10671579287)) (node (lf 14295801989) (lf 8412679162496524402732) (lf 14295801989) (lf 14295801989)) (node (lf 5973352481) (lf 138001058709546) (lf 5973352481) (lf 5973352481)) (node (lf 3277089) (lf 891800691847462932) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 828750302701420570) (lf 13221798021)) (node (lf 57727112224777) (lf 900805692213231644) (lf 1044953867785797712) (lf 57727112224777)) (node (lf 129207314768067) (lf 1035947767908483130) (lf 129207314768067) (lf 129207314768067)) (node (lf 136904835916005) (lf 8781325793804024987656) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 85771235541020) (lf 999903581619077152) (lf 1695903)) (node (lf 35737416622121) (lf 8634058096983858167836) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 9150566961834990714964) (lf 1761367) (lf 1761367)) (node (lf 13651122103079349665842) (lf 909831587460890632) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 118759605141640) (lf 1035922481624170540) (lf 999903582021730342) (lf 118759605141640)) (node (lf 141300197744817) (lf 1117012562409111592) (lf 141300197744817) (lf 141300197744817)) (node (lf 122610245066907) (lf 1130514567211335702) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 855774098549407756) (lf 3252619) (lf 3252619))) (node (node (lf 10805829789) (lf 1053947873035026443) (lf 118760007991384) (lf 10805829789)) (node (lf 98531217785703672605851654) (lf 125351036928054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007363) (lf 16845881528) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 909823886718533652) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205152083120300038) (lf 3359083) (lf 8191120065332397817882) (lf 9740205152083120300038)) (node (lf 8633859947400709554314) (lf 8486276978811053899804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 7896161332227578953792) (lf 7449747535) (lf 7449747535)) (node (lf 13355938164705535475786) (lf 7305631303900850290696) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 11879456909) (lf 1116978477548142603) (lf 7453232293481722200100) (lf 11879456909)) (node (lf 3959873587) (lf 1053936877918584872) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 8634103167064992415834) (lf 135804250415303) (lf 135804250415303)) (node (lf 991351) (lf 8191246156226359771144) (lf 991351) (lf 991351))) (node (node (lf 8043492070650799079562) (lf 117657073008694) (lf 1044926379995037734) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 1116987273641377836) (lf 13356277955) (lf 13356277955)) (node (lf 1810651) (lf 137999044706330) (lf 1810651) (lf 1810651)) (node (lf 3195149) (lf 972878683977744396) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 1053952273296474184) (lf 1044946176573243466) (lf 11476967587)) (node (lf 44535120453701) (lf 1035937872303685686) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425509) (lf 1130522266879852612) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 972886377069330452) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 999910174259494932) (lf 90117)) (node (lf 15235080355) (lf 1026937272333533268) (lf 130854232637520) (lf 15235080355)) (node (lf 57729796874311) (lf 1035944469373550646) (lf 57729796874311) (lf 57729796874311)) (node (lf 125909249589412) (lf 1130522267282505802) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 106507) (lf 3342701) (lf 891813891624452122) (lf 106507)) (node (lf 26941055131685) (lf 900805692213346332) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 9150539929242110165056) (lf 7449731143) (lf 7449731143)) (node (lf 131407411765419) (lf 8781370829800298774536) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1204243) (lf 9328574504) (lf 7453250307880231714852) (lf 1204243)) (node (lf 12416606373) (lf 116553870131240) (lf 12416606373) (lf 12416606373)) (node (lf 135804653068487) (lf 9150621013826612281444) (lf 135804653068487) (lf 135804653068487)) (node (lf 974935) (lf 8560199052099731406856) (lf 974935) (lf 974935))) (node (node (lf 18143888236565) (lf 125353654517814) (lf 891813892698193962) (lf 18143888236565)) (node (lf 14161600707) (lf 981879282807029804) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 1130494776672829472) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 999903580276899852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3293511) (lf 855775198732140566) (lf 1597573)) (node (lf 125905692565637) (lf 1035945568885194763) (lf 1044946176975896650) (lf 125905692565637)) (node (lf 128106595147973) (lf 1117021358502264886) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608413863) (lf 630578719991365640) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10537279629) (lf 3449251) (lf 7969903251635556663322) (lf 10537279629)) (node (lf 97318390243469) (lf 1116978477548388380) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 7896161336625625464904) (lf 6107619411) (lf 6107619411)) (node (lf 7449927759) (lf 8191102041038283653128) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243039678052057092) (lf 125353654517800) (lf 891802891542118436) (lf 1243039678052057092)) (node (lf 1414163272303001642) (lf 954868679756480552) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 66526426882121) (lf 1130525561388253192) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315186360) (lf 765688905285664780) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1302559) (lf 117657073008698) (lf 891813893100847152) (lf 1302559)) (node (lf 125907571876035) (lf 8412616112101741101100) (lf 125907571876035) (lf 125907571876035)) (node (lf 1004422578034032798) (lf 1130531060825522212) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326231) (lf 909809593067159572) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 7305793441184017317910) (lf 4630585349)) (node (lf 126455045701766) (lf 1053968765702455398) (lf 972886377069412422) (lf 126455045701766)) (node (lf 12175256455500754599946) (lf 963886874261880890) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 57731273498665) (lf 6124994647185017716744) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187975) (lf 3441023) (lf 7305703374689027883040) (lf 1187975)) (node (lf 16040468655) (lf 7896161312436369653788) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 9150611991234194735176) (lf 48933972254741) (lf 48933972254741)) (node (lf 15973810352) (lf 8781442887394336833544) (lf 15973810352) (lf 15973810352))) (node (node (lf 14563860617) (lf 94567328596012) (lf 882806693175001126) (lf 14563860617)) (node (lf 12819218590) (lf 1026937269984591912) (lf 12819218590) (lf 12819218590)) (node (lf 1794139) (lf 137999446966292) (lf 1794139) (lf 1794139)) (node (lf 25636552814) (lf 6272586616372495335436) (lf 25636552814) (lf 25636552814))) (node (node (lf 14966841503) (lf 954868679756480523) (lf 909823887121399856) (lf 14966841503)) (node (lf 43435608825923) (lf 8634058105779951190060) (lf 43435608825923) (lf 43435608825923)) (node (lf 1859683) (lf 138000118448170) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 891802890870751252) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3391845) (lf 855774099488931866) (lf 581639)) (node (lf 1400875) (lf 1035913683047612444) (lf 1400875) (lf 1400875)) (node (lf 14832672909) (lf 1117018059967332410) (lf 14832672909) (lf 14832672909)) (node (lf 16712016101) (lf 7231817306008113594376) (lf 16712016101) (lf 16712016101))) (node (node (lf 2214731789) (lf 864776899690758172) (lf 7453376406470775062560) (lf 2214731789)) (node (lf 91880723694654925561987088) (lf 9150620974244193681436) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 47834326425623) (lf 9150639019429028773972) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056419) (lf 1071961174046523400) (lf 2056419) (lf 2056419))) (node (node (lf 50031738724379) (lf 1116987273641295883) (lf 891803991053746214) (lf 50031738724379)) (node (lf 141300197630113) (lf 1117019159478976552) (lf 141300197630113) (lf 141300197630113)) (node (lf 9224371956933029609626) (lf 1130491477735243802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 7453232280287582666764) (lf 3449251) (lf 3449251))) (node (node (lf 106113677893777) (lf 1116998270033264704) (lf 909834889216999492) (lf 106113677893777)) (node (lf 118211393167559) (lf 954868679756480566) (lf 118211393167559) (lf 118211393167559)) (node (lf 59930430972003) (lf 138003608961118) (lf 59930430972003) (lf 59930430972003)) (node (lf 3178801) (lf 12348686356) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286727) (lf 3506497) (lf 130849266335764) (lf 286727)) (node (lf 55528088969251) (lf 1035944469373550603) (lf 909834889619652676) (lf 55528088969251)) (node (lf 57729259986953) (lf 1026938369496236086) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 138004279394384) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 3309935) (lf 999900282681540634) (lf 1155211)) (node (lf 24741897609229) (lf 1026906483658768412) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 8634040102376557953088) (lf 16040714443) (lf 16040714443)) (node (lf 1126030764498567338) (lf 7453223270889304653832) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5570224147) (lf 105557411561483) (lf 792723699739787300) (lf 5570224147)) (node (lf 1507492) (lf 126450682740776) (lf 1507492) (lf 1507492)) (node (lf 9076798002144061571270) (lf 1130480481410842632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 1044909887320621064) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888187405) (lf 128652189450294) (lf 999900283755282474) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 1116987273641410604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376054863) (lf 138001461280800) (lf 6376054863) (lf 6376054863)) (node (lf 3293455) (lf 7453376395475658784780) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3244363) (lf 8560036930209727168534) (lf 1597575)) (node (lf 30239321546787) (lf 1117010364661170262) (lf 127556100358224) (lf 30239321546787)) (node (lf 128106595147913) (lf 981890277923356730) (lf 128106595147913) (lf 128106595147913)) (node (lf 135805726941351) (lf 720650709317615624) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11610988677) (lf 3187075) (lf 6125057710773940551712) (lf 11610988677)) (node (lf 95119165653132) (lf 8043645193033766928412) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698586323) (lf 8634031099575349706824) (lf 14698586323) (lf 14698586323)) (node (lf 16040943823) (lf 855777396815904776) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832447049751) (lf 128649974317063) (lf 909817290051633188) (lf 47832447049751)) (node (lf 1414162721943142426) (lf 1035933474257109032) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120901705) (lf 1130493675819008012) (lf 8120901705) (lf 8120901705)) (node (lf 2056427) (lf 882782497342128140) (lf 2056427) (lf 2056427))) (node (node (lf 2080595991) (lf 125351036928011) (lf 1044936280431722544) (lf 2080595991)) (node (lf 14295834821) (lf 7896161321232462676012) (lf 14295834821) (lf 14295834821)) (node (lf 1004422578034032798) (lf 138001461329958) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277083) (lf 101165404733460) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 8191246163922941165590) (lf 2483200005)) (node (lf 22542605918217) (lf 1117019159478976523) (lf 8560289158177139441734) (lf 22542605918217)) (node (lf 13893198019) (lf 1053958868151468090) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738633) (lf 7231799291609604079624) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 9060024331) (lf 891813892027105312) (lf 1302667)) (node (lf 12819226791) (lf 9150539909450900865052) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 8412679184486756958292) (lf 119311307530437) (lf 119311307530437)) (node (lf 958515) (lf 909828288926007304) (lf 958515) (lf 958515))) (node (node (lf 14564139169) (lf 900814492802809900) (lf 972878685722574886) (lf 14564139169)) (node (lf 175926223011872) (lf 981902372551442472) (lf 175926223011872) (lf 175926223011872)) (node (lf 12765570287955625001034) (lf 138002265882644) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018049) (lf 7453178237092054122508) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846493) (lf 1026926277217255488) (lf 8781560002974881234992) (lf 2214846493)) (node (lf 56630151028807) (lf 9150611975841031946284) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913024067) (lf 138001461411888) (lf 6913024067) (lf 6913024067)) (node (lf 3326247) (lf 104464745021460) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1630343) (lf 3539301) (lf 855775199000576026) (lf 1630343)) (node (lf 58827831861283) (lf 774704901707366428) (lf 58827831861283) (lf 58827831861283)) (node (lf 14765605004) (lf 7822320312737077985344) (lf 14765605004) (lf 14765605004)) (node (lf 1117020816129425608) (lf 8191047997842755108872) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288473609) (lf 981870486713761803) (lf 909815091028377632) (lf 3288473609)) (node (lf 12953460911) (lf 864785690750451752) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 9150566962934502342742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 7969876220142187741192) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 105557411676171) (lf 909818389563260966) (lf 85232590831888008332066826)) (node (lf 1153027620231053472) (lf 900814488306368556) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 761947) (lf 1130496975293464602) (lf 761947) (lf 761947)) (node (lf 3178761) (lf 855780695619272716) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 981894679258415176) (lf 972886383511928902) (lf 2617548835)) (node (lf 127008023109831) (lf 1035933474257109046) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 111063426048074) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 111063425695764) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 693636811356061718) (lf 286739)) (node (lf 10773096719422698307588) (lf 1117009263874179083) (lf 909835989131280454) (lf 10773096719422698307588)) (node (lf 57730333745221) (lf 1026940568519524406) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 630578715964833800) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3391859) (lf 7453367395972985421850) (lf 1155085)) (node (lf 26941055082509) (lf 864776894657544220) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465225) (lf 8634058116775067467840) (lf 5436465225) (lf 5436465225)) (node (lf 7315742765) (lf 6494001586253917896712) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161207443) (lf 116557292929064) (lf 909828290805055524) (lf 14161207443)) (node (lf 1396180759362289686) (lf 109955995090984) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9076798002144061472918) (lf 1130493675550572552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 8781623031379431981064) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 105557411708939) (lf 999903582290165802) (lf 88521223397517)) (node (lf 55531042054213) (lf 8043645201829859950636) (lf 55531042054213) (lf 55531042054213)) (node (lf 778271) (lf 1130525562998865952) (lf 778271) (lf 778271)) (node (lf 3227925) (lf 909804095912099852) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3244369) (lf 104465953898518) (lf 1335443)) (node (lf 30239724199971) (lf 1053962168901124186) (lf 891820483728162884) (lf 30239724199971)) (node (lf 128107668906121) (lf 1116998268757737530) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266394278) (lf 891787497707831304) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 3416479) (lf 738678305187987488) (lf 253969)) (node (lf 3288719399) (lf 9150449837458353291292) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 8486466154184659615816) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994831) (lf 828759097586614280) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546408279781031942) (lf 136348502523944) (lf 828755801064947750) (lf 84023517546408279781031942)) (node (lf 4362575917) (lf 963880277192015912) (lf 4362575917) (lf 4362575917)) (node (lf 14564384981) (lf 138001058463756) (lf 14564384981) (lf 14564384981)) (node (lf 892989) (lf 972854491231715340) (lf 892989) (lf 892989))) (node (node (lf 10805829783) (lf 126453166161978) (lf 1044939578966605872) (lf 10805829783)) (node (lf 117111478853765) (lf 8634031084182186917932) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376071201) (lf 137999850012710) (lf 6376071201) (lf 6376071201)) (node (lf 3178785) (lf 972862187813158932) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 972859988790345750) (lf 13221568645)) (node (lf 57727112241161) (lf 85765531172892) (lf 1071967769371213898) (lf 57727112241161)) (node (lf 15772246211) (lf 1053959967663112250) (lf 15772246211) (lf 15772246211)) (node (lf 13282128667113555558440) (lf 7969669054559328321544) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1433735) (lf 85770966990876) (lf 909831589071503392) (lf 1433735)) (node (lf 1450033) (lf 9150548916650155622428) (lf 1450033) (lf 1450033)) (node (lf 118761551708356) (lf 8412697198885266473044) (lf 118761551708356) (lf 118761551708356)) (node (lf 811091) (lf 1044936277747367944) (lf 811091) (lf 811091))) (node (node (lf 118759605141654) (lf 1026915282369413164) (lf 891817190964641830) (lf 118759605141654)) (node (lf 106115691389105) (lf 1117010363385823272) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765570287405265141786) (lf 138001058545686) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 7453205258689818394636) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 1035933474257109003) (lf 108864403341382) (lf 4362346525)) (node (lf 56630687883331) (lf 109955995090998) (lf 56630687883331) (lf 56630687883331)) (node (lf 15369789635) (lf 1130525564072607792) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 1044926379994693652) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205138888510980100) (lf 3457383) (lf 855777398023864346) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 7895981168451274506268) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 8486403099391829803072) (lf 5436465227) (lf 5436465227)) (node (lf 59930565173291) (lf 6125039683181291503624) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 5436219409) (lf 1035913683047514123) (lf 1044923081460154400) (lf 5436219409)) (node (lf 12953460881) (lf 981879282806915112) (lf 12953460881) (lf 12953460881)) (node (lf 122610110881991) (lf 9150621006130030886998) (lf 122610110881991) (lf 122610110881991)) (node (lf 958565) (lf 7453376393276635529224) (lf 958565) (lf 958565))) (node (node (lf 120407194837147) (lf 116557292929078) (lf 8781559997477323096102) (lf 120407194837147)) (node (lf 5033730115) (lf 1026915279751790636) (lf 5033730115) (lf 5033730115)) (node (lf 761885) (lf 1130511268944838682) (lf 761885) (lf 761885)) (node (lf 3293449) (lf 891813890684928012) (lf 3293449) (lf 3293449))) (node (node (lf 6644129827) (lf 1035937872303685643) (lf 111063023091786) (lf 6644129827)) (node (lf 8486466157489772093574) (lf 963880277192015926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076771388835266596) (lf 138003609010270) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 891820483057057812) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 7305649325995941199894) (lf 1106053)) (node (lf 125905692565667) (lf 981902375839809622) (lf 1044943977952641094) (lf 125905692565667)) (node (lf 48933703852041) (lf 1035953265466703926) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777095) (lf 855760904141242376) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 7969885237237047148570) (lf 9887652990688889487364)) (node (lf 90673421238059478307602444) (lf 981870486714007580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839167571) (lf 9150611986836148224064) (lf 5839167571) (lf 5839167571)) (node (lf 7449960551) (lf 7305658325498614562824) (lf 7449960551) (lf 7449960551))) (node (node (lf 46731190509587) (lf 119852807553035) (lf 972881984123240484) (lf 46731190509587)) (node (lf 16711688377) (lf 126450682773544) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603593) (lf 1130512367248523272) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693419988130267224) (lf 693631310173995020) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 120957017759898) (lf 116557292929082) (lf 7969903260431649685546) (lf 120957017759898)) (node (lf 11953940559313576148996) (lf 9150449846254446313516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6376087583) (lf 138001058660388) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 8781559983183671934988) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3424597) (lf 999900282413105174) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1035953265466703883) (lf 972885277557784644) (lf 88859811120682653817520134)) (node (lf 8560262138234951729288) (lf 1026930672914726970) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870067985174806694) (lf 999873890375335944) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 3539325) (lf 7453232291282698944544) (lf 647199)) (node (lf 7449468967) (lf 8412616103305648078876) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 8486484168583169130568) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248936113) (lf 7453277314084833198088) (lf 17248936113) (lf 17248936113))) (node (node (lf 10805764233) (lf 94561624227851) (lf 7453277330577507614758) (lf 10805764233)) (node (lf 12886466734) (lf 1053952271081603112) (lf 12886466734) (lf 12886466734)) (node (lf 14564368585) (lf 1130514566540247052) (lf 14564368585) (lf 14564368585)) (node (lf 2056413) (lf 828744804203675660) (lf 2056413) (lf 2056413))) (node (node (lf 12819095707) (lf 136348770959418) (lf 7453376415266868084784) (lf 12819095707)) (node (lf 15369543813) (lf 8486466138791496826924) (lf 15369543813) (lf 15369543813)) (node (lf 1585318752055656528) (lf 138001461362730) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3391779) (lf 909815090625380372) (lf 3391779) (lf 3391779)))) (node (node (node (lf 1105927) (lf 3440993) (lf 855771900465643546) (lf 1105927)) (node (lf 57727649128457) (lf 954848888546983964) (lf 1044957166320730192) (lf 57727649128457)) (node (lf 8634058124478159274122) (lf 1053962166686400570) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608659657) (lf 5903651732698609958920) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695919) (lf 85770967138332) (lf 1044939577892864032) (lf 1695919)) (node (lf 35737416605737) (lf 9150566931048665137180) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 8486529211176512684116) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056439) (lf 104462732099592) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 1053936877918584839) (lf 1044939578295517222) (lf 1269787)) (node (lf 141300197744801) (lf 1035953265466703912) (lf 141300197744801) (lf 141300197744801)) (node (lf 122610245001371) (lf 137998776270870) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 7453223273088327909388) (lf 3260675) (lf 3260675))) (node (node (lf 106113677910173) (lf 1053947875249963072) (lf 122058542874718) (lf 106113677910173)) (node (lf 98531217821735768226848774) (lf 126450682773558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007331) (lf 138001998348358) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 96762392346644) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13490004101) (lf 3391851) (lf 7305703371390492999706) (lf 13490004101)) (node (lf 1053937981860438154) (lf 8633850931400998748188) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5302214727) (lf 8043735284817523802176) (lf 5302214727) (lf 5302214727)) (node (lf 13355938164705535475754) (lf 7453205256490795139080) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 10805715081) (lf 1116978478823964700) (lf 747687703466000420) (lf 10805715081)) (node (lf 3691405331) (lf 1116987273641295912) (lf 3691405331) (lf 3691405331)) (node (lf 119311441649815) (lf 9150612001129799385178) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 8560181037701221892104) (lf 8121147495) (lf 8121147495))) (node (node (lf 981871590655615114) (lf 119855827861558) (lf 8560262118987189125158) (lf 981871590655615114)) (node (lf 13624713411) (lf 864785690750566444) (lf 13624713411) (lf 13624713411)) (node (lf 14832853149) (lf 999883787524096026) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 1044936278015803404) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 1117002667811340360) (lf 1071967774337515594) (lf 12013838499)) (node (lf 48933166964805) (lf 1053952271081603126) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 1130514570432561222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 999907975236206612) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 1071967769371164692) (lf 155653)) (node (lf 12013887651) (lf 1026937269984591883) (lf 999917876880851032) (lf 12013887651)) (node (lf 44535120453641) (lf 1053958868151468086) (lf 44535120453641) (lf 44535120453641)) (node (lf 127558718357668) (lf 1130525565817438282) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 221195) (lf 3162479) (lf 909828290133966874) (lf 221195)) (node (lf 33538393350187) (lf 954848888547098652) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449862223) (lf 8043744292016778559552) (lf 7449862223) (lf 7449862223)) (node (lf 129207851638955) (lf 6125057697579801018376) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1543675923) (lf 9060171816) (lf 855780697229885476) (lf 1543675923)) (node (lf 12349489316) (lf 117653515976744) (lf 12349489316) (lf 12349489316)) (node (lf 122609976533143) (lf 9150639028225121796196) (lf 122609976533143) (lf 122609976533143)) (node (lf 974903) (lf 8781559980984648679432) (lf 974903) (lf 974903))) (node (node (lf 18143888236557) (lf 126452897726518) (lf 909828291207708714) (lf 18143888236557)) (node (lf 15235342531) (lf 1026915279751823404) (lf 15235342531) (lf 15235342531)) (node (lf 6376087639) (lf 1130496975696117792) (lf 6376087639) (lf 6376087639)) (node (lf 3211535) (lf 7305793435686459179020) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1138823) (lf 3342663) (lf 7305658333195195957270) (lf 1138823)) (node (lf 15369281669) (lf 1035945571368353878) (lf 1071967774740168778) (lf 15369281669)) (node (lf 110514274869385) (lf 900825483422728250) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143526567) (lf 8190984947447971807240) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11611021453) (lf 3473785) (lf 8191264180520473935898) (lf 11611021453)) (node (lf 792728653582860428) (lf 7379562406379015110684) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151123) (lf 8043735289215570313288) (lf 5839151123) (lf 5839151123)) (node (lf 7449927727) (lf 8560036922513145774088) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243039678521843716) (lf 126452897726504) (lf 7969885242734605287460) (lf 1243039678521843716)) (node (lf 1414163272303001626) (lf 963875879145439272) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 5973385289) (lf 137998104690700) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315055288) (lf 792710503452540940) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214846491) (lf 119852807700491) (lf 909828291610361904) (lf 2214846491)) (node (lf 14295802051) (lf 8486403088396713525292) (lf 14295802051) (lf 14295802051)) (node (lf 122610177982622) (lf 1130534359360454692) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162395) (lf 82468740972564) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 882787995705966614) (lf 1409392645)) (node (lf 126455515504774) (lf 1053968763756265483) (lf 1044943972181082182) (lf 126455515504774)) (node (lf 12175328513094792527882) (lf 981901273039798330) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66527500755017) (lf 6493929528659879837704) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302673) (lf 3473791) (lf 7453277327278972731424) (lf 1302673)) (node (lf 11745452199) (lf 8043735265026314502172) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 8634112164368642523208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17181819056) (lf 104465953783816) (lf 17181819056) (lf 17181819056))) (node (node (lf 14564139159) (lf 864785690750451723) (lf 891813892429758502) (lf 14564139159)) (node (lf 1581121) (lf 1035944469373550632) (lf 1581121) (lf 1581121)) (node (lf 51133398212635) (lf 138000118136852) (lf 51133398212635) (lf 51133398212635)) (node (lf 25636552798) (lf 828747003226963980) (lf 25636552798) (lf 25636552798))) (node (node (lf 8191210140627843104918) (lf 963875882433953856) (lf 7969903263730184568880) (lf 8191210140627843104918)) (node (lf 47833655337027) (lf 9150566939844758159404) (lf 47833655337027) (lf 47833655337027)) (node (lf 6913040483) (lf 1130525563669954602) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 909817289648668692) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122439) (lf 3424613) (lf 7453223280784909303834) (lf 1122439)) (node (lf 32438613270563) (lf 1053928081825529884) (lf 32438613270563) (lf 32438613270563)) (node (lf 14765605060) (lf 1053968763756265530) (lf 14765605060) (lf 14765605060)) (node (lf 15638241481) (lf 7305604282303086018568) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288473613) (lf 954848891969896476) (lf 891800692518862880) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 9150638988642703196188) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 8412697199984778100822) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 7305793433487435923464) (lf 2056403) (lf 2056403))) (node (node (lf 50031738740763) (lf 1116987274916986924) (lf 7969885243834116915238) (lf 50031738740763)) (node (lf 869299194036617376) (lf 1117021358502264872) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9224362949183415074970) (lf 1130493676758532122) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 747674509326467084) (lf 3514795) (lf 3514795))) (node (node (lf 12953329809) (lf 954873081225707592) (lf 107764488208452) (lf 12953329809)) (node (lf 127007486189767) (lf 963875879145439286) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139264581) (lf 138004682702958) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211569) (lf 118759604551700) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 828747003898052630) (lf 155659)) (node (lf 55528357404707) (lf 1053958870097805396) (lf 107764890861636) (lf 55528357404707)) (node (lf 48933703852101) (lf 1035945568885194806) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 138004682096720) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 3342703) (lf 909831588668850202) (lf 1269899)) (node (lf 59926403964965) (lf 1035913683047727132) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972615) (lf 9150548936441364922432) (lf 14966972615) (lf 14966972615)) (node (lf 1126029114627145898) (lf 738665111048454152) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 5570256915) (lf 105562444922920) (lf 8560081973902582349860) (lf 5570256915)) (node (lf 30239992635415) (lf 128649974431784) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 137997836255240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 1071931485487497224) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537319477269) (lf 136348502523958) (lf 1044936280029069354) (lf 33537319477269)) (node (lf 1613893) (lf 7379562415175108132908) (lf 1613893) (lf 1613893)) (node (lf 778327) (lf 1130512368859136032) (lf 778327) (lf 778327)) (node (lf 3326223) (lf 891789697402585100) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3342667) (lf 7453250300183650320406) (lf 1204363)) (node (lf 30239724216359) (lf 1026940568519524363) (lf 999917877283504216) (lf 30239724216359)) (node (lf 128107668906181) (lf 1026926274868150330) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407143297191) (lf 101164196724744) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11611119757) (lf 3219847) (lf 6493992592248802672672) (lf 11611119757)) (node (lf 96768634421388) (lf 8412580074508629049372) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916739) (lf 9150539933640156676168) (lf 14295916739) (lf 14295916739)) (node (lf 16040943791) (lf 7453250292487068925960) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256632915856606773254) (lf 128649974317067) (lf 8560199067492894195748) (lf 10256632915856606773254)) (node (lf 4362575931) (lf 1053947873035026472) (lf 4362575931) (lf 4362575931)) (node (lf 12691900403601495457864) (lf 1130494775330652172) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056411) (lf 891789696731086860) (lf 2056411) (lf 2056411))) (node (node (lf 6375596059) (lf 125353654517818) (lf 909831590145245232) (lf 6375596059)) (node (lf 15369576645) (lf 8043735273822407524396) (lf 15369576645) (lf 15369576645)) (node (lf 6376104025) (lf 1130512369261789222) (lf 6376104025) (lf 6376104025)) (node (lf 3375389) (lf 104463939616788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 8560181045397803286550) (lf 4630683653)) (node (lf 57727112241189) (lf 1117019160754192486) (lf 972888576092667978) (lf 57727112241189)) (node (lf 14698537163) (lf 1117009263874179130) (lf 14698537163) (lf 14698537163)) (node (lf 66527500738601) (lf 7305586267904576503816) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433739) (lf 105562176487435) (lf 909828290536620064) (lf 1433739)) (node (lf 16040452263) (lf 8412679153700431380508) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 8486466160781729382484) (lf 121510599237829) (lf 121510599237829)) (node (lf 974947) (lf 101164197216264) (lf 974947) (lf 974947))) (node (node (lf 14564139145) (lf 954857688331354156) (lf 999900283486847014) (lf 14564139145)) (node (lf 1441187618913386528) (lf 1026938369496236072) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765570287955625000986) (lf 138003608223764) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105537) (lf 7969687071156861091852) (lf 2105537) (lf 2105537))) (node (node (lf 4362346527) (lf 1026926274868150283) (lf 972874282441506864) (lf 4362346527)) (node (lf 56630687899719) (lf 9150620983040286703660) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913024035) (lf 1130512369932877872) (lf 6913024035) (lf 6913024035)) (node (lf 3457321) (lf 891803990382395412) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3359079) (lf 7305658335394219212826) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 7084324429206577840156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120959836651660) (lf 7896107289032050409536) (lf 120959836651660) (lf 120959836651660)) (node (lf 1925227) (lf 8559982879317617229832) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 981870490002604060) (lf 7969903254934091546656) (lf 5435957257)) (node (lf 106114751766673) (lf 900814488306286632) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 8486529212276024311894) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 8191237149027105013768) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 105562444922934) (lf 7969903258232626429990) (lf 85232590957989897477251082)) (node (lf 1153027619828400288) (lf 954857684640120876) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6241869909) (lf 1130500273828397082) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 7453277316283856453644) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 1026930675263766600) (lf 999907981276201030) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 1053947873035026486) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 138002266832970) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326257) (lf 12751339540) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548883) (lf 3227973) (lf 7305631311597431685142) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1117009265149542484) (lf 108864402489414) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 1035947767908483126) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 5682227753418909384712) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 15944059559941) (lf 3424627) (lf 882790194729222170) (lf 15944059559941)) (node (lf 90671650296583557193433100) (lf 900805692213379100) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416017) (lf 9150566950839874437184) (lf 5436416017) (lf 5436416017)) (node (lf 7315693613) (lf 828753600028393480) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 116553870016523) (lf 101166076264484) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 116553870164008) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 1130496974085505032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164312) (lf 8560289124092278980616) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506840682651) (lf 105562444922938) (lf 1044939578563952682) (lf 121506840682651)) (node (lf 46734143692805) (lf 8412580083304722071596) (lf 46734143692805) (lf 46734143692805)) (node (lf 52232909938767) (lf 1130534359092019232) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277077) (lf 7969903243938975268876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3342673) (lf 891813891356016662) (lf 1597587)) (node (lf 56628540137507) (lf 1117012562409111563) (lf 7969885260326791331908) (lf 56628540137507)) (node (lf 1044953874296258756) (lf 954873077803057210) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8781695141208057757862) (lf 909801896485748744) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385041) (lf 3441021) (lf 6494001599448057430048) (lf 385041)) (node (lf 7449485359) (lf 7822320292945868685340) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 8634040106774604464200) (lf 14430134419) (lf 14430134419)) (node (lf 1076488969238724782) (lf 855780695350837256) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429642899) (lf 136347495235595) (lf 855777398829170726) (lf 14429642899)) (node (lf 4362575901) (lf 981894675969933352) (lf 4362575901) (lf 4362575901)) (node (lf 136903762043081) (lf 138001461116940) (lf 136903762043081) (lf 136903762043081)) (node (lf 761917) (lf 999876089398591500) (lf 761917) (lf 761917))) (node (node (lf 12819112095) (lf 128652189450298) (lf 7305793455477668479024) (lf 12819112095)) (node (lf 125907571875973) (lf 9150539918246993887276) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376005665) (lf 1130525563401519142) (lf 6376005665) (lf 6376005665)) (node (lf 3211553) (lf 747685501624123412) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 999881586957221910) (lf 11074117765)) (node (lf 26940786647049) (lf 85765799608348) (lf 8191327257303536304202) (lf 26940786647049)) (node (lf 15772377291) (lf 1117010363385823290) (lf 15772377291) (lf 15772377291)) (node (lf 13282196222757367775272) (lf 8191029983444245594120) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1695879) (lf 774704907143184412) (lf 104464342712352) (lf 1695879)) (node (lf 26941189365801) (lf 8412697168098940895260) (lf 26941189365801) (lf 26941189365801)) (node (lf 120960574963908) (lf 8486484175180238897236) (lf 120960574963908) (lf 120960574963908)) (node (lf 811059) (lf 1071957875511640072) (lf 811059) (lf 811059))) (node (node (lf 118759605059720) (lf 1035922481355735084) (lf 909831589474156582) (lf 118759605059720)) (node (lf 106115691389089) (lf 1026940568519524392) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610379350171) (lf 138001461198870) (lf 122610379350171) (lf 122610379350171)) (node (lf 3219847) (lf 720652911562194956) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 1035933476740448320) (lf 111063426596938) (lf 4362346513)) (node (lf 56630687948871) (lf 116553870164022) (lf 56630687948871) (lf 56630687948871)) (node (lf 15369789603) (lf 1130531061630828592) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 891806189405683732) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 7453250302382673575962) (lf 79791760605864921497911300)) (node (lf 129204227498147) (lf 8043555121041219354652) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 8633977051981774651456) (lf 5436465223) (lf 5436465223)) (node (lf 59930564976683) (lf 6493974564656153624584) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 9731940489) (lf 1053928084040663068) (lf 6494001601647080685604) (lf 9731940489)) (node (lf 864788446912544912) (lf 1026915279751708712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804653084887) (lf 9150639020528540401750) (lf 135804653084887) (lf 135804653084887)) (node (lf 958549) (lf 891787498379329544) (lf 958549) (lf 958549))) (node (node (lf 120407060603027) (lf 116557561364534) (lf 972868784883367974) (lf 120407060603027)) (node (lf 6644342851) (lf 1035922479140749356) (lf 6644342851) (lf 6644342851)) (node (lf 6241820701) (lf 1130512368456482842) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 909828289194442764) (lf 3326217) (lf 3326217))) (node (node (lf 87650737709102135901454371) (lf 1035937874786959432) (lf 972888582535184458) (lf 87650737709102135901454371)) (node (lf 8486466157489704943750) (lf 981894675969933366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304034852) (lf 138004280098920) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522871) (lf 107757508788244) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 7453223278585886048278) (lf 1138821)) (node (lf 15369281699) (lf 1026938371845161046) (lf 111063425744970) (lf 15369281699)) (node (lf 57729796874249) (lf 1053967664244621366) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777063) (lf 7231754255613330292744) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887652997286160605194) (lf 3375481) (lf 8191246166121964421146) (lf 9887652997286160605194)) (node (lf 97318390292645) (lf 1026906483658801180) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 8634112159970596012096) (lf 6107603027) (lf 6107603027)) (node (lf 61030076833871) (lf 7453232278088559411208) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46731190509573) (lf 119856096297000) (lf 7305793448880598712356) (lf 46731190509573)) (node (lf 2039993) (lf 128649974464552) (lf 2039993) (lf 2039993)) (node (lf 66526426882133) (lf 1130514566271811592) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 720652908340871180) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 990879889489084556) (lf 116553870163979) (lf 8191264189316566958122) (lf 990879889489084556)) (node (lf 11953940565910847266820) (lf 7822320301741961707564) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 122610245099727) (lf 138001461313572) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227927) (lf 999876089399083020) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3490133) (lf 891817189890899990) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1035953267949748324) (lf 1044942872669454404) (lf 88859811120685952352403462)) (node (lf 1044953874296258696) (lf 1035937872303685690) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1908841) (lf 1044909887320129544) (lf 1908841) (lf 1908841))) (node (node (lf 647215) (lf 3359103) (lf 747685504442744864) (lf 647215)) (node (lf 11879702699) (lf 8486403079600620503068) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 9150566955237920948296) (lf 1744981) (lf 1744981)) (node (lf 17248886961) (lf 792708306576998408) (lf 17248886961) (lf 17248886961))) (node (node (lf 12416458903) (lf 94567328563244) (lf 792724799251415078) (lf 12416458903)) (node (lf 12886466718) (lf 1117002666804314152) (lf 12886466718) (lf 12886466718)) (node (lf 16711885013) (lf 1130522263121756172) (lf 16711885013) (lf 16711885013)) (node (lf 2105565) (lf 855766401967898636) (lf 2105565) (lf 2105565))) (node (node (lf 14966579355) (lf 900825483422728199) (lf 891809488611885104) (lf 14966579355)) (node (lf 125908377182341) (lf 9150548925446248644652) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585318752055656480) (lf 1130511270018580522) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3195173) (lf 87966299193364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73735) (lf 3490145) (lf 7305631313796454940698) (lf 73735)) (node (lf 10920940892388331929636) (lf 963856087935942684) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14832722117) (lf 1117012562409111610) (lf 14832722117) (lf 14832722117)) (node (lf 16712016103) (lf 6125012661583527231496) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581133446) (lf 85765799510027) (lf 7305793446681575456800) (lf 7600842271574581133446)) (node (lf 26941055115281) (lf 8486529180390187106332) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232775720983) (lf 8634103163766457532500) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023651) (lf 972881982244192264) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 1053936877918584843) (lf 7305793449980110340134) (lf 32437673631771)) (node (lf 106115288670369) (lf 1053967664244621352) (lf 106115288670369) (lf 106115288670369)) (node (lf 120410684874907) (lf 1130525562327777302) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 738667310071709708) (lf 3285391) (lf 3285391))) (node (node (lf 12953329823) (lf 1116998268757737479) (lf 127556101013608) (lf 12953329823)) (node (lf 98531217821735768159698950) (lf 128649974464566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442819) (lf 111063023394890) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 12752191508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490069641) (lf 3441003) (lf 7453277323980437848090) (lf 13490069641)) (node (lf 1053936882281627786) (lf 9150359765465805717532) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989323) (lf 8412670166292385923136) (lf 6375989323) (lf 6375989323)) (node (lf 13355929156955920744490) (lf 720650712538939400) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 11879456905) (lf 94567060045864) (lf 8560036937906308562980) (lf 11879456905)) (node (lf 3959840787) (lf 3892756520) (lf 3959840787) (lf 3959840787)) (node (lf 122609976631495) (lf 8634112174264247173210) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 909801896888844296) (lf 8121147479) (lf 8121147479))) (node (node (lf 981870491076804746) (lf 119856096297014) (lf 855780697632538666) (lf 981870491076804746)) (node (lf 14161584323) (lf 900814488306401324) (lf 14161584323) (lf 14161584323)) (node (lf 1810645) (lf 1130525562596212762) (lf 1810645) (lf 1810645)) (node (lf 3260685) (lf 891817189219811340) (lf 3260685) (lf 3260685))) (node (node (lf 15235063971) (lf 963886877550231636) (lf 118759604551760) (lf 15235063971)) (node (lf 57729259987013) (lf 1117002666804314166) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474179749) (lf 138001997496390) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 1044943972181000212) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 118753162035220) (lf 286725)) (node (lf 15235113123) (lf 1026937272601968724) (lf 1044957171689521246) (lf 15235113123)) (node (lf 57730333745223) (lf 1117009263874179126) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1130534361910591562) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3211631) (lf 101165405175834) (lf 352267)) (node (lf 26941055131661) (lf 963856087936057372) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 8412679173491640680512) (lf 13893198023) (lf 13893198023)) (node (lf 1126030764498763978) (lf 6493992579054663139336) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1812111379) (lf 3892641803) (lf 7305703376888051138596) (lf 1812111379)) (node (lf 1507506) (lf 119852807667752) (lf 1507506) (lf 1507506)) (node (lf 135804653068439) (lf 9150639029324633423974) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 972852292208951304) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521691) (lf 126453166161974) (lf 101166478917674) (lf 51129505521691)) (node (lf 14161633475) (lf 1035922479140782124) (lf 14161633475) (lf 14161633475)) (node (lf 6376087631) (lf 1130500274231050272) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 7453367388276404027404) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3162443) (lf 7453232285785140805654) (lf 1204359)) (node (lf 1026915284114751620) (lf 1053959969877868630) (lf 118760007204944) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 954868679756480570) (lf 128107668906183) (lf 128107668906183)) (node (lf 127008828350631) (lf 8559919828922833928200) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 3506553) (lf 8560199061995336056858) (lf 95118293049477)) (node (lf 96768634470564) (lf 7822284264148849655836) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107586627) (lf 8412670170690432434248) (lf 6107586627) (lf 6107586627)) (node (lf 13503516619794991923246) (lf 8781397851398063046664) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 126450682626059) (lf 8191246171619522560036) (lf 1237015)) (node (lf 1414163272302936090) (lf 981890277923356712) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 8120901717) (lf 1130488178260787212) (lf 8120901717) (lf 8120901717)) (node (lf 1121531562716496056) (lf 101164465160204) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214846487) (lf 119856096297018) (lf 101166881570864) (lf 2214846487)) (node (lf 15369543875) (lf 8633977040986658373676) (lf 15369543875) (lf 15369543875)) (node (lf 122610177917086) (lf 1130496976098770982) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195163) (lf 972859988789870612) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 891795194960723990) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1053968765970890854) (lf 8191327255104513048646) (lf 1035923583015338118)) (node (lf 12175328519692063694858) (lf 1026937269984591930) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 66527500754985) (lf 828744803935240200) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433745) (lf 3506559) (lf 792721500716531744) (lf 1433745)) (node (lf 12819226795) (lf 8412670146501176623132) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632852) (lf 9150620998433449492552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17181769904) (lf 882806691161735176) (lf 17181769904) (lf 17181769904))) (node (node (lf 12416458889) (lf 864785695783780396) (lf 909828290939273254) (lf 12416458889)) (node (lf 35738221944865) (lf 1053958868151468072) (lf 35738221944865) (lf 35738221944865)) (node (lf 52232909905947) (lf 16845881364) (lf 52232909905947) (lf 52232909905947)) (node (lf 25636487262) (lf 855768600991186956) (lf 25636487262) (lf 25636487262))) (node (node (lf 1318945) (lf 981890277923356679) (lf 8191264192615101841456) (lf 1318945)) (node (lf 56629748359235) (lf 8486529189186280128556) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181475939) (lf 1130531061228175402) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 90165322481684) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3457381) (lf 7969732114849716273178) (lf 1237127)) (node (lf 58827831877675) (lf 1116978477548240924) (lf 58827831877675) (lf 58827831877675)) (node (lf 120959836651660) (lf 1117019159478976570) (lf 120959836651660) (lf 120959836651660)) (node (lf 136904835899593) (lf 7453178234893030866952) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957261) (lf 954848892238331932) (lf 8191246169420499304480) (lf 5435957261)) (node (lf 11215908654132681310224) (lf 94561624227880) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 65427317907479) (lf 8486484176279750525014) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056371) (lf 7453367386077380771848) (lf 2056371) (lf 2056371))) (node (node (lf 50031738707987) (lf 3892756491) (lf 8191246172719034187814) (lf 50031738707987)) (node (lf 1153027620231119024) (lf 94561892745260) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9224371956382669815962) (lf 1130494776270176282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 855777397084340236) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745649808) (lf 963880280480464968) (lf 909835988728627270) (lf 864779649745649808)) (node (lf 127008023060679) (lf 981890277923356726) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930162520133) (lf 138001864179780) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244337) (lf 122058139484180) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 7305604289999667413014) (lf 286731)) (node (lf 55528357437477) (lf 1053958870366240852) (lf 972885284402954308) (lf 55528357437477)) (node (lf 57729796874309) (lf 1053959967663112246) (lf 57729796874309) (lf 57729796874309)) (node (lf 65428391780423) (lf 1130531064717836382) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1400971) (lf 3482023) (lf 972881983452151834) (lf 1400971)) (node (lf 33538124898317) (lf 1053928081825644572) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714439) (lf 8412697187890150195264) (lf 16040714439) (lf 16040714439)) (node (lf 9224444022773874507946) (lf 8191093033839028895752) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10403111059) (lf 109960223064104) (lf 104465954013220) (lf 10403111059)) (node (lf 1396146124410372118) (lf 136347495350312) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9076798002144061571222) (lf 1130485978969063432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 8191327221019652587528) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 136347495350283) (lf 909831589742592042) (lf 85837127663781805736280084)) (node (lf 46734143692867) (lf 7822284272944942678060) (lf 46734143692867) (lf 46734143692867)) (node (lf 6376054815) (lf 1130514567882424352) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 7969885229540465754124) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3178833) (lf 7453277321781414592534) (lf 1335435)) (node (lf 56628003282983) (lf 1026940571136852058) (lf 1044953873557291096) (lf 56628003282983)) (node (lf 119310502109321) (lf 1035933474257109050) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805189808295) (lf 104462731608072) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 3375485) (lf 7305649331493499338784) (lf 6346382602072256233604)) (node (lf 1433647) (lf 8486367050803601473564) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8043744296414825070664) (lf 14295916691) (lf 14295916691)) (node (lf 16040911055) (lf 765686708812726280) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777031044682629126) (lf 128652189450280) (lf 8781559996377811468324) (lf 10256777031044682629126)) (node (lf 4094124077) (lf 1116998268757737512) (lf 4094124077) (lf 4094124077)) (node (lf 119311441764553) (lf 1130496974353940492) (lf 119311441764553) (lf 119311441764553)) (node (lf 958573) (lf 909804095509004300) (lf 958573) (lf 958573))) (node (node (lf 6375596055) (lf 126452897726522) (lf 972881984928546864) (lf 6375596055)) (node (lf 13490495621) (lf 8412670155297269645356) (lf 13490495621) (lf 13490495621)) (node (lf 6376103969) (lf 909818392046288934) (lf 6376103969) (lf 6376103969)) (node (lf 3391773) (lf 909811792090447892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 909809593470238742) (lf 9463472261)) (node (lf 26940786663433) (lf 1117021359777448042) (lf 999910174259544138) (lf 26940786663433)) (node (lf 15772278987) (lf 1026938369496236090) (lf 15772278987) (lf 15772278987)) (node (lf 57731139051561) (lf 7453160220494521352200) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695883) (lf 109960223064075) (lf 101165807829024) (lf 1695883)) (node (lf 16040583343) (lf 8486466129995403804700) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573217476) (lf 8634040113371674230868) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 974931) (lf 972878683709308936) (lf 974931) (lf 974931))) (node (node (lf 101165808402568) (lf 963864887317676076) (lf 1044936279760633894) (lf 101165808402568)) (node (lf 175926222913568) (lf 1035945568885194792) (lf 175926222913568) (lf 175926222913568)) (node (lf 12765570287955624935450) (lf 1130491477466808342) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162371) (lf 855771899526119436) (lf 3162371) (lf 3162371))) (node (node (lf 35736342732817) (lf 1026926277485690944) (lf 1044931877553176624) (lf 35736342732817)) (node (lf 47834057990211) (lf 9150638997438796218412) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504023779) (lf 1130514568956166192) (lf 15504023779) (lf 15504023779)) (node (lf 3522857) (lf 909818389160312852) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134925950981) (lf 3408231) (lf 7453232287984164061210) (lf 40134925950981)) (node (lf 90068884478223274941366282) (lf 7379472334386467536924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14765555852) (lf 8043681241621995257920) (lf 14765555852) (lf 14765555852)) (node (lf 61030211084331) (lf 8781343808202534502408) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 3288604689) (lf 1026906486276390940) (lf 8191264183819008819232) (lf 3288604689)) (node (lf 12953460909) (lf 954857684640038952) (lf 12953460909) (lf 12953460909)) (node (lf 122610110882003) (lf 9150611998930776129622) (lf 122610110882003) (lf 122610110882003)) (node (lf 1126035161941164210) (lf 8560172030501967134728) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 85232590957989897410068490) (lf 109960223064118) (lf 8191264187117543702566) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 963864884029079596) (lf 1597507) (lf 1597507)) (node (lf 6241869853) (lf 138001058578458) (lf 6241869853) (lf 6241869853)) (node (lf 3227913) (lf 792710505600253964) (lf 3227913) (lf 3227913))) (node (node (lf 2886000675) (lf 1026930675532202056) (lf 1044943977549987910) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 1116998268757737526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 16845881424) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 118760007204884) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548899) (lf 3260741) (lf 7453205264187376533526) (lf 548899)) (node (lf 10773348921001831055364) (lf 981902375571374166) (lf 972886383914582086) (lf 10773348921001831055364)) (node (lf 57729259970569) (lf 1053962166686400566) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608643271) (lf 5903588682303826657288) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 7453376403172240179226) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651620) (lf 954848888547131420) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1513254010252492816) (lf 8486529200181396406336) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1639370194860933164) (lf 855775197792616456) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161240211) (lf 117656804573224) (lf 891817190830424100) (lf 14161240211)) (node (lf 1396180759362191382) (lf 119852807700520) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1777753) (lf 138001058430984) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583272) (lf 8781650052977196253192) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 121506840682637) (lf 109960223064122) (lf 7453376411968333201450) (lf 121506840682637)) (node (lf 55531042021381) (lf 8486367059599694495788) (lf 55531042021381) (lf 55531042021381)) (node (lf 6376087639) (lf 1130496975964553252) (lf 6376087639) (lf 6376087639)) (node (lf 3326229) (lf 8191264172823892541452) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3375445) (lf 909828289865531414) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 1117012563684425818) (lf 8191246189211708604484) (lf 88858040197222780681601030)) (node (lf 972888033719779464) (lf 963880277192015930) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076843046387410583718) (lf 74772159561736) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 647185) (lf 3473789) (lf 828753601639006240) (lf 647185)) (node (lf 3154468903) (lf 7896107269240841109532) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 9150548940839411433544) (lf 14698569923) (lf 14698569923)) (node (lf 17248936169) (lf 7231916385199915925512) (lf 17248936169) (lf 17248936169))) (node (node (lf 14429708439) (lf 136348770959400) (lf 7453250308979743342630) (lf 14429708439)) (node (lf 4094009373) (lf 1026930672914726952) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 1130512367516958732) (lf 14564384969) (lf 14564384969)) (node (lf 1711431637323710524) (lf 1044912086343385100) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14966595743) (lf 136348502523962) (lf 7453367408067613327408) (lf 14966595743)) (node (lf 15369674949) (lf 8043744281021662281772) (lf 15369674949) (lf 15369674949)) (node (lf 6241853473) (lf 1130500274902138922) (lf 6241853473) (lf 6241853473)) (node (lf 3244321) (lf 104464342319124) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 1044917583902015510) (lf 13221601413)) (node (lf 57727649128485) (lf 864776894657396764) (lf 8781623067663315697738) (lf 57727649128485)) (node (lf 129207314800843) (lf 1026940568519524410) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257893) (lf 8559964864919107715080) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433759) (lf 85765531074571) (lf 972881983854805024) (lf 1433759)) (node (lf 35737416622125) (lf 8486484144393913319452) (lf 35737416622125) (lf 35737416622125)) (node (lf 120960776315076) (lf 8634058127770183745620) (lf 120960776315076) (lf 120960776315076)) (node (lf 679987) (lf 891817188951375880) (lf 679987) (lf 679987))) (node (node (lf 972878685320429704) (lf 1035922479140667403) (lf 972881984257458214) (lf 972878685320429704)) (node (lf 106115691323553) (lf 1053962166686400552) (lf 106115691323553) (lf 106115691323553)) (node (lf 121510733373595) (lf 1130512368188047382) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 7969714092754625363980) (lf 3227907) (lf 3227907))) (node (node (lf 10625612834976808796176) (lf 1053947874981527616) (lf 12752191568) (lf 10625612834976808796176)) (node (lf 98530627489893313900199942) (lf 119852807700534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772475619) (lf 1130534360165761072) (lf 15772475619) (lf 15772475619)) (node (lf 3260715) (lf 909820588183601172) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 7969759136447480545306) (lf 9740205152082650513412)) (node (lf 783720904639398026) (lf 8412490002516081475612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 9150485886046581620800) (lf 6376005711) (lf 6376005711)) (node (lf 61030076604459) (lf 7231844327605877866504) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 1116978478555529244) (lf 828753601907441700) (lf 10805715085)) (node (lf 1466419) (lf 1035922479140667432) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 8486529214475047567450) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 7969885227341442498568) (lf 2023543) (lf 2023543))) (node (node (lf 711654513434574986) (lf 117656804573238) (lf 999890383050244134) (lf 711654513434574986)) (node (lf 5033746499) (lf 1053936877918666796) (lf 5033746499) (lf 5033746499)) (node (lf 14832853205) (lf 1130514567479771162) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 101164465651724) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 1053952273028038728) (lf 999910180299456586) (lf 11208532131)) (node (lf 1646665) (lf 1026930672914726966) (lf 1646665) (lf 1646665)) (node (lf 128108474425541) (lf 138004682752110) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 108857020432404) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 738672807629848598) (lf 1204357)) (node (lf 11611185285) (lf 1026938372113596502) (lf 972888582937837642) (lf 11611185285)) (node (lf 57730333745161) (lf 1117018059967332406) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805324288199) (lf 7305541231908302716936) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887652997285959254020) (lf 3408249) (lf 8560181047596826542106) (lf 9887652997285959254020)) (node (lf 97318390292621) (lf 1035913683047759900) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 9150620994035402981440) (lf 5704933443) (lf 5704933443)) (node (lf 7449960527) (lf 747672310303211528) (lf 7449960527) (lf 7449960527))) (node (node (lf 1243008891726479364) (lf 125353386082344) (lf 7453367401470543560740) (lf 1243008891726479364)) (node (lf 16711688377) (lf 136347495383080) (lf 16711688377) (lf 16711688377)) (node (lf 5973401673) (lf 137997836746760) (lf 5973401673) (lf 5973401673)) (node (lf 136904835801273) (lf 738667307118788620) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120956816408716) (lf 116557561364538) (lf 8781559999676346351658) (lf 120956816408716)) (node (lf 13490495683) (lf 7896107278036934131756) (lf 13490495683) (lf 13490495683)) (node (lf 122610245099679) (lf 1130514568150859812) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277079) (lf 1044912086343876620) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 909831588400414742) (lf 1409359877)) (node (lf 95668720124038) (lf 1053967666459263076) (lf 8560262135479863541828) (lf 95668720124038)) (node (lf 1044953874296242312) (lf 1053952271081603130) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66527500755045) (lf 5903633718300100444168) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590002182) (lf 3383707) (lf 8560036935707285307424) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8633977032190565351452) (lf 11879702695) (lf 11879702695)) (node (lf 51132995625029) (lf 8486529204579442917448) (lf 51132995625029) (lf 51132995625029)) (node (lf 17181819112) (lf 8191147077034557440008) (lf 17181819112) (lf 17181819112))) (node (node (lf 14563942551) (lf 94561892663303) (lf 8560081975002093977638) (lf 14563942551)) (node (lf 105565935485086) (lf 963886874261880872) (lf 105565935485086) (lf 105565935485086)) (node (lf 16711885001) (lf 137998775795732) (lf 16711885001) (lf 16711885001)) (node (lf 17181917404) (lf 7453160222693544607756) (lf 17181917404) (lf 17181917404))) (node (node (lf 12819095703) (lf 900825487650652224) (lf 7969885249331675054128) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 8412697176895033917484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585318751787155488) (lf 1130512369530224682) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3227941) (lf 972865486348091412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3514795) (lf 7453205266386399789082) (lf 188423)) (node (lf 10920940888539839889416) (lf 981870486713860124) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13624713357) (lf 1035953265466703930) (lf 13624713357) (lf 13624713357)) (node (lf 15638257865) (lf 828747002958528520) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 85771235573788) (lf 7453367399271520305184) (lf 1187857)) (node (lf 35737416605713) (lf 8634103132980131954716) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 9150611997831264501844) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 999903580008464392) (lf 2023635) (lf 2023635))) (node (node (lf 32437539397651) (lf 1053936880133685292) (lf 7453367402570055188518) (lf 32437539397651)) (node (lf 141300197695665) (lf 1117018059967332392) (lf 141300197695665) (lf 141300197695665)) (node (lf 9224371956933029675210) (lf 1130531059885998102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 828753600296828940) (lf 3318163) (lf 3318163))) (node (node (lf 10805813393) (lf 1116998269764829248) (lf 130854635896942) (lf 10805813393)) (node (lf 118210990497987) (lf 136347495383094) (lf 118210990497987) (lf 118210990497987)) (node (lf 15772442787) (lf 138002266783818) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 108863999754260) (lf 3457325) (lf 3457325)))) (node (node (node (lf 900799099506311300) (lf 3457387) (lf 7969786158045244817434) (lf 900799099506311300)) (node (lf 1053937981793255562) (lf 85765799723036) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 8486457142587358347328) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164155175485482) (lf 8191075019440519381000) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 11879587985) (lf 94567328481320) (lf 855777398694952996) (lf 11879587985)) (node (lf 1466531) (lf 105557411676200) (lf 1466531) (lf 1466531)) (node (lf 122609976631447) (lf 9150621008329054142554) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 7969903241739952013320) (lf 8121147447) (lf 8121147447))) (node (node (lf 981871590588432522) (lf 125351036895239) (lf 7453277332776530870314) (lf 981871590588432522)) (node (lf 15235326147) (lf 954857684640153644) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 1130531060154433562) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 909831587729326092) (lf 3293453) (lf 3293453))) (node (node (lf 11476983971) (lf 963886877818667092) (lf 122058139484240) (lf 11476983971)) (node (lf 40136939708425) (lf 981901273039798326) (lf 40136939708425) (lf 40136939708425)) (node (lf 127558718603460) (lf 1130525565549002822) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506491) (lf 111056043720724) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p39499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11fc3a286cf0aa524ae15a872b125a24ac9dd53f384fe36ea963c7d1258e0b8a9f8c34926174c2c3fb53ef8e0616343a253ed9bda11fc6fb53e9811a1cac9f453eb83760d0a9f4c27d04f600cc06b931ea7cf18fc945533583724cd29f2c03f1a8d4f8e17c8324a7c31e44456876ca7bf35ac33b8d76a72f4e5c1699384a72f0b3c1a1934b05a606d49cb53dd8922169a6a1c0f52749349e6a193dd1a4a060c69353dd831606146a04d439a86358c0c48d28a7b7068c6c281a5034e35ac99a8d50a7b301843c487c7017e1a8c11e53d784de02fc9ad87d2a7ab22ac3e84dbf8e5a1cac6e092cd1b7d1d4603082b5017e1e0c3a887e327aa0cea9b4c08f058e1cac13d828126d14f561a282e6a7a7226c3e253d18f6e4f3e44d876ea79b060c0eb53c180c2093c9e053cb8302075a099c05f017e4e0409953c9917e1fda9e3c37b08dd4f1606c8342a7871cb439592cd1bf91f963e987e505c94f0601f8070a77f06d41a14dfb9b6218446fd53bd915a1de29ddd33105c94ee6396872b1ace35dc30892cd1ae94a4636c8737252222429dbc7830fa202fc0b28270a76b4ec43a253b38de24c549d8c737252222f23b4c769117a1d129d7c055015d1f0e043806103de4e6413787c3275b22b43e953ab80c24e629d4c1a5030a02fc04c93a78f0622ac3bb53a58116013c057537f88fe120c6fd4761904a02fc3b0878c8ebf1f043e487510ebe1dac411937ea7471e1c05f4759817e1e0c3c387510eb21dac40f937fa6fe01d29d0c89b103d4e7e3e09398a73b1f2442a88229b5b01840318daca73707a413f539983de08e29cbc73906da0cea9cac37709ca0f729c9c03304fd4e46163827ea71f4d8c6c3538d8e5a1cac23f84831b9e4b346e6538b8cee0ddc2a48448a66b023499a400b810e0a1c072800aa7134b346ff538780e2001409653858e721b123f2c8ad0fc91d763ae80bea707226c3ce53818f3a226c3c3475d8eba1e223f5c75f0fd54dfe00483d880170ad4396872b05c64ccc3f1800b00be018c3a88d511aae1f44966826f26fb19dc6ac537b810a021c6b5537991561e623aac05f0ea94dde02f804101d24dd60389373817e4cbe997876aa6e30b2c9b7c069047d1eae44487aaa6db181c1ee536b86a60cea3aec75d0f3e04b29b4c2b300c24ccc9b3c34506754d960d5812ca6c7064c9aa536191561f029afc8ad0f4d4d760fc827e903722ac40d535b915a1e129acc1b505820d5c19f5357868a11c40eb80bf265e1eca9aac72d26a702340bd5351818a0bd23aac109017e1e143c387550eb21e9c3ce816b0b0a04ba9a7c79f11121f1a9a6c12d00e21e64455876aa6970c6419d534983ae047c3da9347915a1e426f2c33b0632379299ec72b011e4cf2957c091255d4d163af87c8a68723049a0c8b310f54cfe3e480bf0ebe1e2a99ac72d26694cf6163827aa6771dec3ac8793023d4ce60469334a66f07bc11b5335821e05fa999c2e3266302fc3f1932f91561e0a996c72d0e56120423e932b9c024b34703532981a2034c1a15327818a031c1a1532580d20b2c991c1f7047d4c8637c874324fa497298fc72d250302340bf433d8df24a0219dc33d01ae0cea3fac3ab0afa133a3b3c7670fe94c762988724a637080410186ee8ecb1d944535319900a0d2a98bc6fb0c8a497298ac6f90e894c4e0ef81a0a5cf4b9c3fb476391421d8c4048348a603070c980833ea62321743b2930f90160d2a972c74925c94c360fe8038a6171da440253098b7a1bd424d885b1076131a983c7050e894c161a58313260720143f7c8bf0fdd4c0606d85a8a5ff0c7418352fd8cd21afa97dc4a90a664be62bf84d0a5ef12c4299857709a14bd618c8306a5e71bc438c52f18af21cfa977c70d0a724bb63a5831b0e49225644a86d89077228c41d52eb90a2217c3ff4849917e2122974c84925cf22fc44e52e58cba1c82971c0ff05e94b863348720a5bf1d8c3f98312908322fc42052dd85e60bac06e52db8dc64a5296cc2c704ed4b5e1628278a5ab15e422a8464a5a72284451885aa5a31c1418852cf8dea146c24d84c4a59b0244243838108b53c1e9668f0708063bda966d2c31e16101c77a52cb85ca4b263e092c791561f8a962c5050b454b0e20c84011df54b0603583ef0e1e0fb2000c009000a000423a840109be0f5c09792bf90424af6444879ea5770fbc95cc6170c3e1bba95bc1b70b4d4ad606780d500714ace39b8865114622d20fec1fb03fa1bba286c70f0a1a01ac24383eea56301ac24383eca55f122422d52ad8e1a1682955c49101b94aa636e86e90a1d4a9e0db85a2a54b1d2c39452a38e161c9a950c0c301a2079a94fc0d703cd4a7603280fd00fd1696032843100fd144e28986df0a1916862d280d90b414a6e39b8349116222cc4035299844a087401c52978dca4a562c0873ea527152c39b8849252322fc457528f859209ea946c1ff04ed4a2e37887170bde4a2644f88639166218a943c7370fbe223c45b52858ad61532941c11703354a0638b927f8e8649f644e927b917e22f293cc6e90dbe18dc3189277859a08fa93ac6f10ca214ac38d52738de21bfc38c5271895a12bc01c526f85f249b61968322a4d748c490c861122b149a60ff82c5048d499e2b5858524cb128c2a552638a4214ac63652618a4214ac5f9525f8462097292ec6f10e29) (ReplayFast.packedGroup 6 0x7142c180e900ba01cc03c8041049e36846e54d978e5a1ea46bfc89b0f3a359609787a189b2168211ec345067636aa11dc0e92896068c06c80cb0e761cb43958d970d3a08f46b6813304763594a138d6b056e4d341298d7f0d7236049e393de847703a4a2581a301b2035c02e872b049607ac9a687a1057621546c087c9047508f60d1869d1b2e03a402e808528421e643cf88ab11121dac3c487c7047a34c49c6803d049601c234ec0e9049e0acc9a6423d80ba068ca10879f11121f1c3cc88ab0ed61ddc6cb80e901b2035c395869d047a4d3403882bb000e01046d2823b8476368e30386b4847b03a406280d700ba092c12982f50502372411e82bb1b4a1ae46e394271b45372604280d701961cac0f4800704fe34bc0c28096847b02140d187c701b2035c395823d0c0e1ad49ec8da59b92509c6d2469d80ba068ca10879f11121f5c3e38789010a03a406c80c501ae1cac0f782b7017e08f430382f50d6a0a04137943d0d3a070c6fb4d9781d2068c06280d700ba502404294210f321e7c45588890ed61e243e387d728aa093c1258253271a0a7c17a94070502365c6d181ef056e1ae413780bf047a1a746d2538d8346036406b872b1b3207bc15b80bf047a4e3430386b51bad368606b94071b42070c6ce545581d2068c06c80d700ba1cac9a6807105660adc15d80070082366411d829f0c0e1ad46e4540981d2512c0d180d728124d3415982b71ada0a7c6b55409a896035c127824b281235b2a29c2b11b95384606c80d70e5611ec23f8dff1c224db631686b4848f036406b80d101961cb43958ded259a116c6f4803706de13949b68246a8a319dc6dd544f8c0e09029cdc0d901ae1cac30e86b4a70f4e6c6c2534d80ba1e8442a87c9046e004c003934c8f4301743b987a1270d4cb6242932ca89b363c9668d8ca89706c40de81bb2893362c6f994478b6a37baa22d4271b76036406b80cb0e761cb439594070d7237dc33b8ded278f4f1c22d5443868a510614082f4a87f11f423b8481278637b2a1ec2b703de021c39587890f8e02fc11e86070d3a1ad49968e10a8770b049f55439a7061ea2a1bc37108ea4d6e00c80bf26b61d4a9aec8550fb136663958d991b6e023c9ae543585861ad2a13c1f9284d50ce22d8dce902b226c40a48259006209214fc08b0e560a7c13d53a7a74e02faa18c785017d50be16186bea85b00fc02e80e9030601cca15d3e1023d4ff604793fca85350041a854278e56023c14e827ca7a34f440eb542580ba038404b807328474f3c3bd5421821204b2a0fc56b094616142a642fd80d20bf2a0ec1bb28370b0419f426d810e09b212ed3f904ba1f3445253f98de24fe2a0cc33305b60d42a0bc2bf05e950561968348a7fb1cac9fe54138a2e0542a08c8c10ff322cc3fc540f80ba03a40d381d7025a4e0c3db540d906a200c3c0540b8fb221543bf54099aca501e07c82a305e9501604580f905464ebaa01d3591ad950069fa8808a7ff082418453fd83fe0b1413f423f857e08fa9fbc717265f1cdc44f88b311611f3644787cca6471b6c3728d098a2a04fc2854765817e4cbc03944e78eca20f217ec2bf264505ee96985bc8267139c39582fd17ba26d4099872d0dce34249b58d711a8e0c2418c831d18d24fdc550817b01ae03140d882f51b160a8c0c58d34a7ef1cac4da873b0e5a1b8c36d93f702fe00cc00f93fd034203e415182f5044e0afc1618dab0462319432b8632a7fb1cec39586e5029637c4268852718954fde39d80d7018a06c49fb82f49a131cb439582fd18b604cc3738309269634246e58319063a30c463482db17120884630864d27f2262644e88bf117a162498a42fd8e560bf44c4871917d94fe637c871693130bf44c4871906763764684870502661cac18e8ca127f2160c98a88bd118222fc459889d0ff21c5c9f1864d065e32641108b98a7f31cb43958c930b1237ca9fbc2a3034126263738308909723043fbc8b310951c6618c84e685fb04cc1a2832d067634246ec82fd05f20c943fb87fb100222fc451880f100a22743f988c90e320c74983872b0e5a22862c48d008e331bfc38b831104a20d2217ec72b0e5a305c4c48133068a0cec49581271a120cb436d86e527ee308c37c93f9064a0c9c0f882fd27fa202440688a3101e22844648719262a145c2c185970a1e303a9fec05f06920d2c16d82d9034e09bc09693fba7061f529fcc6f9068a0cec68487390fee200445f880f100a227446483490e2e1d0c169863d0d321b029fbc34506760c746ec41338e562c7409981c727ee2cb41968b0d26334f8c3fb88bf26314fde09993f71ae20d546b753f782661cb4395892f036207840bd53f591462282496c78b017d24ae6b893351aa920e6422885f118d16664598838826704cc9a584e78dce0c1a099c72b0e7204cc16984e7165a0c641b444e78e562c7419684e70e562c7419693f08267362c6b893351aaa069c395872d16ae24b439c836b1b962cb4077834712560b5c6a381050b32200440788c902661a649c2492b9b960d1c0778d71266a35540d3872d0e562d5c49693f51b760ac46a381050b322004495880f119204ca2ccc72b163a139e9f18b0c82671d0c3a3870509ce166409953f58e562c7413183271002203c464892b0e861c14586492b9002203c46488530e5a1cac5ab892b090a)) (q (ReplayFast.packedGroup 6 0x33a433b8246a78f4ebc0e18d5f275e37940df83c100164ff439686db0e561b9428a93bf0d430ae46a88dc509ca1a8467453bfa75e06fc6bf800b26d6382ca2593fd26f6068c02e80bf0f0e226c3ce8d53271a13946f153af9b16060c6a3539b9c16357c005944b01b2035c06880cb0e5a1cac9c4845b1c1e0dec6b9538d80ba04ba9c4c00b27fa512c99fc13327be360299ec6770891383e3c3889b103e0dbc01b805d07fe513c1ec4e0b9abe120c6b2cde51bed357e6af848108ea38240e18dee9abf35fca258d5f1ae24dac6b74d5f81b21cac06b86b50c0e002c9cd81a31aca37d470581bf038610146af933f1c1d359606c872b01ae1ad430381a300ba102c6b2937f2712362c0d98d5502124cf29c4cd7f26d606d46c4537f9afa37cc0da8d929acb102c06c872b01ae1ad430381a300ba1cb49bf8583038608f4084938907b22084444879f1ac94e2600493c6a6ff35fc9bf8df3270f4dac6f1537f8816036439580d70d6a181c0d19447037e4dfc99fc109267d4dfe0e38d7f289607149b6d36b1aa54d369e78832a67f017499ec4e5025e4afc1ed52c98e564db23acc05d0eb108ee23f872d0e5608ec24292c8a6670e9c30152c9890606dc6994e05a59a3812123c1a3287e02fc3c3889b103e091a6bfc7391afe1b126ead37f1c0211ec703423d847a37ca6e9c00b1b9b4ff46dd4d7f80161ce46bf4d858f0602fa6bfd39b0d8d35769bd8d6b03de1e2a6a7cdd50c36373234ec6b91be9002e00581b3037e1a74a244d419bee0aec6d54d33a71238123f4c28105c91f2633b84468f8b03a46c5400b80161a746ae80d71aaa4efc6a785b51ab51e2e99f82388d3b002c0e1823d8382355211dc72d0e5611fc241944c801708f411d944b01ae35f434e87c51b1635c4042800b049e092c1298dd91b960d746a0400ba8961f146b8823b1b1608f49a6812701ae35f434e87e900ba3764005878b1bee1f246e580eb1afd1f2606c872b01ae1ad439686e30db61ae46e986368f17512c6b88085269a068c06b805d0e5a1cac15d84851b0a372c96482390f9221543c58823017e34cc0708ded1a6a152414f945119254b26396872b0c2237a46e9d2cd1bda15245934d858576017407580bf0f0622ac3f182e68017512c6b88085269a068c06280d70196017439581db06ba372c07582b31afe37dc2429333050209ec6dd800b050634d49d78d9c9aff0acc06c80d70e561ad4303823925920b9a3e2c0d7047635f434e87e9047a4efc6bf833b0f8a0acc15b8d871b0a3666177933c8f8b512c6b180850346036406b80cb00ba1cac6c483531b0e03ac6cc8d950d6a181c17387e711361f1411c9399270d36666c384850ea135fe1278d8926d6361a3f4c23b2896035c6be87e91ae24efc6b14d7d836e070c6c547e9810a0d1411e823b01ae1a743f4824f0496094c19d8d418346031406b805d269a372c6ce8df505ea509ca0386b9288a0a046dd8d351bee0adc070848527ad1fa606b823b0d3a0d1411e80d901961cec396872b06761fa49a680850346036406b80d100ba1cb43958def01da11dc05f87830f0a1e1c45588ad11361dac41487c50472181c35a8df70c2237a49668ded0a92110c1b7800907de0fdc03a4d3381b2032c396872b259a116c6f4836f09ca12041ee48939166224c36c47e985660adc6e58dbb04fe0a7c01b845b08d51a766f993bf1b2508f611d80d71b064efc6d5423b9afe070c11e823b1b6a16d46d9423b838603a4a2581a301b2032c02e872d0e5608ec34e938d1a661edc3dc889b11121d5c3b7879d0f8a1e243f48d4100e2093c116822b1ada374c0428109017e006423e836f2865350607481a300ba000c002812f1a82093c1168dd3017e139423b847d2786373a6a0c4d901d2036406b80d100ba01e41fb8d411b32374c15b939909ca181c1f98dcc9a8303a49f94d338d3a070c0748d330f3222ac3f18d7d1a824fce15982e69afb070c1278d419ba616d46e84d33834603a40eb81c3289601746998d7d0b1a04bc0828d40a71b1a74074944b0346035c065805d0e56092c6cd876b0ede22ac44d87990f6e1f9c0eb8d331ada0acc1718281050609ec6b54d338386068c0848183025e16346a6469d83864dac6f185b51bc108eea2581a30d3a34cc6b68d6f06a608ea699c1a30d3a03a402e808502125084a0787990f3e06040c288ab111208ec3b587890f8e366c9c683531a65366e02e824b008201c2699cd33280a366a6bfc23d1afe36aa6d0d3cf0fcd365e08480851b2e05a26bfc1c7024e512c0e280e9034601743968d71021236840c081d71afe1eda6d0d44b1ae2021407481a3018a032c02e8dc91bde4f1c01d803d0082010c69a8d9d1bce02bca02828108be372c6f6824f056611cc999423d81d2512c0d1805d068a0cec11e8d71010a36846e48def278e00f402080431a6a36746f3940508be372c6f6824f056611cc9ecd37300f14f1ea258d710212071c09381c501d2068c02e872d00e61dac45587991ac94d3606b80cb0e5607a40f793f29b93071c093944b038a37bc202841b1b9237a42798df09b930fdc06c80d1080a10446f48de71b8f0de41f64da1838e512c19d8d710212049c0e281a300ba1cb42d084d9025e1e64455876b1b4236946f884f31bd210146f74da58b7237ba6d0c73b038e512c0ce833b024e) (q (ReplayFast.packedGroup 6 0x34ae3c188ab0eee02146a88d3682c3021402e80bf0f0a22b43a9878311561ddc69580411b1e36c4696837702c1363e02e861104961e2a695c785115a1d4c3c188ab0eee021402e8d9f1a560ddc01e816182c2025a6c6c6111a96370a6c3c7390e560b2435a861b0d8d0a7e15e829e8f3f1e7c2c48df3270e4e126bfc2c7068535f6138801302d105860b080189ac34dac6f04d5f81d203ac0768def1ba24d646c84d599bd20cfc1a98dda9aaf002c6a9cdab067e0d4c6d44d51807a026a3a8c24f0ea11f169e787d48f3f16243e2879e9a9711cc02e83771a95353602e8d4b880a0f623cfc5890f3d34fe05f8d3f0f0534c607580e11a6108f611e80be9a7f22ac41784968f8b0b3c6f9479f80160d0c6f946a1859e0d0a123c08f0e560b2413f80370e5a122c22d423d8f0e4f3c03a4167a59237f2005c167036a002c11dc0ed1bdd059e00580eb01d2361c0b3936b1b11059e3e2800b8016512c06c80d70e5a1cac12381671aea4b34964938882cf091ca25800b27fa4dec0d180d901ae01740b3823d036a06dc11d8dbf017e1e1445688291bd24b243cf423d847a34fc0e182470e5a1cac3508d4b259a4fb26a5ce011baa11e49e146a18d4208f406b80d90016091c69f81c3047607040b3944b27fa4dec0d1805d0e5a1cac05f87830f0a22ac456876b105237dc6f492cd1aaa362c6f68dc9267a002403946a18d4234fa11ec0d701b2002c69f92c9047934fe00593fd1a7e357c06b80d9048e08ec6f282b91afe35269b58db89a7f357c0058d7f048e36fc0b3944b27fa4dec0d1805d017e34fc9b581bf1bca512c00593fd26f6068c02e80bf0f0a22b441481670e5a1cac6a48d4b259a353400a8109267a35626a6cd4b1a921cac39692cd2896002c9fe937b0346017405f878711361e743c288ad10521e0c455876b02ce354c9c684d91a9a4cf46ef4d4d81b2034402e836f00120fb41fb80729a97091c6ed4d4980164ff46dc4d3f8f0a22b4414937b0f3f1cb4395878d9b7637dc6f492cd0f9237b20e2c78d017d059e1238167036a06dc3cf4167848e002c06c80d70e5a1cac0e281c30476059c11e92cd25924fb211ec1c3048e37a211dcdcd057237a49648df682cf08ec0e281c10386091ca25800b27fa4dec0d180d901ae0174396872b017e1e1445687a70fa637a496692c90d42059c0b48013021209c49be8d6082cf07143c3889b0f3a070c2c181a30e5a059c11e46a18386374a11dc6a11a7e352411d8d949a93091c0c18d4908f211fc9e18d4a9a93365c2398e0c9a7f091c00580d901ae4b246a446a1838a070c00593fd0d4236f40e281c30d42091ca25800b27fa4dec0d1805d0e5a1cac05f87830f0a22ac456876b0fa6374c6a492cd1afa058c0e081c3030634fc6fb8d512896002c9fe937b00ba09c40038dc900e535266c681831a911a86123800b01b2035c9648de8838b091ca25800b27fa4dec0d1805d0d4236fc6e281c51bce379415c80bf0f0622ac3d98d4d1aae4e2c6c94d579a9a002c9fe82470d42512c6e281c51bce379415c8dbf26f6068c396872b0a92355c96687551ab1355e123944b00164ff49bd81a30eaa355a6a6cd4d2896002c9fe937b048e36fc0d1805d0d4237140e28de71bca0ae405f878711361e74396872b0a9237fc9668d8f0306352a6ffc1610346355c2cb938c9bcf35fc005944b038a4dac12380d901ae4b246ed4dc5848e06fc3cf4dbf81b2035c396872b1b7e4cb46ff8e111c0936fe9648dff08ee37f26a6cd93030635326cbc72d0e564caa6afc2470016036406b92c91bfe36342da8dfc8f3f1cb43958de91be64b342a48dec8d4336fc2a48dc4848f512c00593fd26f6068c02e8d5f1c16091c6c08d6b27360ae405f42479abe002c9fe872d0e564dfc123879f18b61a840e18dbb1bee379c6a8c6771bd91a86396937f048e1cac3cf8c5b1c1e382c6af83c12896002c9fe937b0346017437186db038a1a846f280bf0d364db462c93c70c62197c0848c39080a356a3cfd37f048e383c0d1805d275e1e7c0e18d971aa91e7e9bf8e0f1c16357ca25800b27fa4dec0d1805d038a37949df80bf05721e7c0848d50a77f4ebc9bf93dea75f4dfc7078e0b1abe05849d781c30f3e4efa9bfce0f1abe0f0400593fd0e5a1b6c39586e5038e06d40db937f1b7637dc6f38d550a2a13946f686770a9233a2123c2471c1e382c6af944b00164ff49bd81a300ba4fcc9b680bf28121a861e0872d0db61cac3728515038a1a846f2536d9c1e35fca25800b27fa4dec0d18785115a1e9c0b5810926da35529f9c2471c1e382c6af944b00164ff49bd81a300ba059c9f980bf0f3e50260e18dbd9b760ae46fb479f80164ff4a2581a301b2032c02e872d0e5607146f282b91aa237142728549271a37043cf845b11120dbc1bd882107ae0ffc6de53f383461cb43c3889b0f3a4f7c2c181c3047b08f43d0938ca7bf1e0c45587b31c1e35fca2581a3038a4dac6c4938ba6ce075a707ce0b1abe512c00593fd26f6068c02e8127037e08f46dd8df7057202fc3c288ad1052379c9c58dec9bcf512c00593fd26f6382c0d1805d1abe37dc6dd82b9017e036406b80d101961cb4395845b1c1e0dec6f342479abe0f04a25800b27fa4dec02e872d0db61cac372816302be4f1c0e381b3036a06dc9bf8d550a2a36ec6fb84e50572) (ReplayFast.packedGroup 6 0x1d9219ec167057a36ea14fc161267d08ee0b0800b0e761cb41618d5f1ae237bc046935502fe009c14f816112564f9402e8471091612442478ded1be637a41bb823a853f037407c80ff034108ee20284e500e60f5c0b6c81b0ed5059e0b0800b0e5a1cac6b88dbb011a4e4c0bf416182c203ac0768dd102ce05840748d8282cf08ec0b0c167270a22f46f7872d0e56058423a847908e6365c45e816d259a37b20b6c4751bd105860b387390d8a002c350829f02ce058419e876082c30a7c005872d067a05840d58d9f1bd24b146aa4161853e1e3419e816702c2021402e872d0e5637a46d592cd1b0e093c1598ded1b7602fc0f787851a9e22b435a87a71052033406393bb05020a1c1418d351b3a01540578181088e099c0b6433d891e37a214fc1670e721b1414f840502ce058439687390e561a6469482cf0d6a1b1c32f86570cba18f465c8cbd0de60cf2694c167053e1d84005872d1a52169c6cf4d29880a059c042805d1a52514c05f878311561dac3c68dab049e01e2694c78d1a520acc6d54d29853e021402e872b017e36ec12382c91b46363a3c6c1671b950a7e0b387390d8a036c00584911a52036c0058343080a059c042805d053e37340b387390d8a036c00584910f1a34a61a18d9e8f1b036c005834301b6033c2028167010a0174395878d1b7609fc0fc8dab1b963674159824f008208f23c6c40502ce021402e829fa8a634fa0b3c00b053e0afc3c684711a52364c0b3932d1ac1364e69484710902358639685a71c111e363c68d610f1a37ba696c0bf1a5a1e123c6c29f057e002c1a1878d00161cb46c985a71be5364e3c6829f057e01a4005873b0b6a362c07f80dd19d3022c048846a8f1b0a7c15f800b06861e3240fc4e5025d1e3640f878d1b3e12346f4478d903e0a7c9fe8d931b7a0584042805d0e5a1cac05f8785115a20a43c6481f853e0584042800b00ba101467481ab1b3e35542448ded06ee110c415889b103e36d2674c29f27fa364c6de8161010a017405f8ce90f0a22b44148df3091237b41bb844299d310146c9829f02c20214005805d017e1e1c44d881f1aca36d42c183c10e5a1b6c39586e50a2a35542728ce90d360f6a6dac2bf00d208fc12280330c0e04e426c83da9b3f06b46f94d93853e0afc03486af0489363e3c3889b103e352c6f6429f80160a7c699c2c1068534a623884751a5234ca6c6c6771b713626378833c9b07002c160833f06a64d646c44d499b0616d46da47a1856e4cda14fcdef053e3524238847508f211cc3d08d969a9336ac14f800b0e5a169c0b08085091a12442448de91aca37b430883771a92352a6abc81d1aa722b4414469d811e0af406e429f82c2021402e872d0e561a7414f8d331be636ac6f481ad00d64b346f68d531a8202fc3c187850f0e22ac456889b0ed61e9c414879d08860dbc00a8d5707ee106c1f68df109b213ec0978d549aa7002c16186b91aa637d46dd841d056e3632699c72d0e5611dc2398d329b1b017469f4d5980ba02fc3c188ab0ed601d4003878a9aa71cac047827b0f930bc406e429f8d3a0584042805d0e5a1cac06780db08e237cc6f481ad259a123c6f68d411aca02fc3c18785115622b43bb88290886002414f87c91b750a7e395829f04f6354c69a4d578e561cb49668161010a017439d8009002a01d40b5824b03023674a02846a9aa70a0404d469d810a01741e08475080a1a746958d411be606b405f87871136207c2c683c107ae0f6c1b783770e2a37ec703469d880a11d4042805d1be636ac0d6869d1aca350430880bf0f0e226c40f858d07b51a7623a8161010a122c6f683771a92352c306869c9a932074696c8ad1052110a3cfc05d0f3d05866af81609a531cb42d34c65817e4e0409748bd80161a823d0c00b1b1e34aa3cfc07300120f5a3b0c7390e56364a38ac72d0e56183e048845a82c30584396879f0016169a0b0c79f0e721244362800b01b61e7c2468d590f3e124439c86c50016036c0b08def067e0d4c6f041618f3e124439c86c50f3e12240b08ded26d6377a0b0c7611a521e7c2488d6502c20ae4202848d08e2036c06a8583010a017439c872b06ee19dc61f87a118ca182430786bf0cca19a4630824118d21bcc0f4931504e222f43ea88bf1136227440f87150a420f5a3d0c72b080a30fc37186db0cbe18c23b0c79f0912036c005876108e202143cf84911aca058415c805d02ca02fc3c3889b103e101439683770f4134a63cf81610912036c0058d291a5a37b419f83531bbd34b63cf84910db61234371863b1aca036c005872b0cee31943088d529a531e7c2488d6502c20ae4244847101b60214005805d02ca02fc3c3889b103e355c3088d4b0ec30d0c6f641618f3e124439c86c502c24ff46a48dba82c31e7c2488d65091211c406d80cf010a002c02e8d2d1b3e058414f8dbb1b4e4d6415d8d8d27b61d820b0cd3502c24d640d28d289b3f1cec697c09308d534b63958dc11bda09ec177833e82c31e7c2488d65091211c46978d2d057605826cac069057e0372695c6e30db61cac6954d93859a364a6a7c05d0c0e1e2c12782531a9d364e35a861d0d8d21ee43d88b31b2323043a04d2b85861ad435c86368f431e841eb4161811e021402e80bf0f3e002c39582bd284e0a7c13d827f050207a40b08d2b1b1f1cb469bc48d0b4d)))) (q (q (ReplayFast.packedGroup 6 0xfbe03583ee8273019c09c40af811602ba345c72b0d151a3e395868e8d0f1cac343407f80ca01fa0bcc08d02f105de046817682fb02340be45678e5a159a1f8c06b07e10fce03583f287db01ac1f64133888204ca691c70b25c934861c092b09a3f014494e4d1d80d249a268dc00b1a4534560058d209a27002c68f4d1180163472687c00b1a3534360058d149a17002c68947d18016343a3e0c00b1a191e960058d0a8f23002c68840bf817e45548d68d5b21a642348c78deb1aba3b641a38fea894f4b1c1374347849e03bc0d281ef010a0acc03081070306351c01f93c1068e1dac3b688ab115a1d3c3d287c10fa21e4400c816902d64e6499b826f0242172c25383210e0e0a242b892909abb05048ea4d5b827a47526aad3d100e134c6075803f020e34c23b7c7d511361dbc6954d4f9c6a06247104169810a041c0c181689a93177401c4d4781d6060c9e893c09a8b00fc69ac0eb1a6350ac9e047df911e1f7a3c2c1830f0a075a695c0eb278134a629a87d98e1a1c823dac7b5030a060c79747b59ea606247dd47a7828242123cec5b522dd1e1604387b90f6a222445687d70f4e35f205fc0bf22aa46b4846918f207e0acc04281ef1256434c07787851efe0a1c0c2826f0fb221543bf8097008a3faa3c2d1d5009e03d4846892b21a607bc08481ab010a0acc03080651a4e09bc3ea889b0f3a1e14128807f24460534215812f243e137c909478581de1e12693c0f505024e9468cc58103351e160f782b30f0924ae0a391d4905b051c8c24799828e421205fc82d22aa46b4846918f1db240fc05f8feb021206ac07581ef010a093c1598061007e4f043b588ab0e9e1e643e093b7003204bc11c847106de0f4426c921300d60fd205fc0eb049e0acc49590d3017e060c7f547858fca09ba1fac0610f0a0fd43b5860711564e7a3c2c07100f2010c1fb8dc7241502fe08481ab010a01840b587a90f4e226c456876f0f0a01e405f8493243924ae08481ab01d607bc04282b3125609bc3ea889b0ede4f047f5492b81ee03ac042808b05020a0c88c8feb00aa4f04057876b030222ac3d2816a8fa71f543e9889b115a1e743c2892b025d345e0c18fce99fb060408f4c17a3762ede03583f49257165405f482da2aa46b4846918f1db23dfc159808503de03ac01e828704de1f6442a877f01351e1e2d385a90962159239dc73d06cd05868d2824f1d9504ce3b0943b0ec20cec6cc892b02c204cc3b0936b05820d0c396872b182e1e3402781c326524c9c9ac807f16ae1e1c39d8cfd046235246d9473b8dc61b6c319829f0c7504ce495882d0265058649581330ec20b049b593590e761cb4395819d02c2349c56c41618ec20d0c0e1816092571d849b5878d1256013c994932700fe2edc3c3c76105820d0c06c873b0f0e34aa5dbcd8d1bc924ae3b0936b1ade1cec3b09359033a20b49b5833b0e5a36e41778d271536099c53a48bd8b1a2eda416c76105820d0c0e1936b02c120a6401882c8f2b22ac3d247619bb2002c3b08794903f04140964795801634640a68df11b4a362a3c6c00b1a2d1e260fb82268f0f10942324783826e14423bcc3e70a211d96047928e8ec3051c68c46a180ca014403f445b8cbe01fa223c789017d0cf607193a8853f10ac03f417fa74e026a0b3c00b1a3105862a48de28017002c0b3844702ce002c396872b053e02440b0817f006a116c11dc0db068505860b38161001608ec6bf8d6a847708ec0b08d6d1ace093c395872d053e4b346ba8441067a02ec05980b902ce01743508de527724e643af84051af10a7e0b3800b0e5a1cac14f808d02fe00cc9c8823b02ce058409986a1272e1d823a8c11f0d3f22243ca429f82ce002c6bf816700160a7a19ec1671abe1a7c19e809100161cb4395875102fe00d422d80db0ef11d4619e823b0e561cb4966816702c2017437186db1ace35d46b6824f05661d946f2863b090618446ae892726d10cf60b3833d0d3f002c223c2cb06850cf60b3833d0d3e50ec223469f81d603a40b381612806358a19ec16700160cf41578342867b0cf40b3816102661a8434f8de48d43002c3508166867b059c3bc82c7067a021c0448dc0867b0584099823b02ce1de416382cf0ec2379402e80bf0f0622ac3b5833d0cee1d446d8477980160d0c0b3429f8d420a7a11dc167001634ca0b3c16100160174396872b047635c4495808d266a05fc2238033006a040c3bc8ded259a116c6f480db08e2122c244816704fe36f46f98087035e1e1c05f477982c235c4396808d001605fc013803302661de46d593fd1b7619dc93b8d648ef302240b0892b1ae2002c6a39355030208ec22393e51b964f043b688ad0ef21e340d38d8b26c6026469a478d8476372c0b0892b1ae21cb4046800b02fe351c22393c10ed622ac3cc878305660224081805d017e04bc238847d09b216ac6f9478780ba1e0c3c388ab113620bc3ce878d1ab6207c704478d880a125a3b2c72b0e5a4b340b0800b00ba122c1238715006a0dec98f8d731ada35d46b3937b00860ffc075824f00ea1dac4558783017e11d46bc47619b9e36dc33b8dd6888f002c07480eb271e34c219ecdb71a8a4f046d3423b82c204cc005805d0e5a1cac11d8d7112563594046817f27ca00d419e8087057219dc6f692cd08b637a423884891abe37bc6f98405035e) (q (ReplayFast.packedGroup 6 0x36ce3b7819702d236cc07581ef00c20ac4043813d0296362c1438f2f1e7e3e54083803f1a5606ac3b5885f26f24d843a78471025e4eac1b784d909be181c5db8f8a9b1707bc158826f0faa4f3c6c54db383de0ac47ba8fe1050e34ac3e2826e8edf1dbc0cb892b216201540b481ef056202fc7dd81071a5600fc3b5876d27aa4d1c1378281023e060499380ae8edf065c0b4876f017d36be9e780749b57123c6d3c37907dd1dbe6d3876f00aa03dc0f782b11fc2041c695803f0ed61db49ea934704de0a0467e80ae9b4f1dbc02a8355027a052c07b81b501d607bc03082b1010e362c3b5876d27aa4d1c1378281015e0ce40c082cf1b4e041c01f811e9b4f3e8c80281ab10be11e47ff4d8b81d634ac03c900108363ffa3b7c92b222624ac07b80eb03de01841588087027a34c43b78fc5203a060414081071a5600fc0d580af0ed61d3c42f802300ae4de49b08471223e04bc9d5837109b2181c5db91209a631dbc1418d311f891dbe07581ef0562362c137876f1f8935fe928860d0c1649046bf92529b470dc41ec4197832e03cc87580f31dfa03cc0a391f2832f05a40f781971b46367c7a944a79ea61ed42538fba9b4707bc1588da31c420a1c137935d0efe353e7108d4f094e38d26d2c80d0e6d368e0a381ef1eea367e14382649b2701140c480969aff0b3c24780dc894f011404b419782d207bc0cb8e7b1a4e0992109c1ef05620a0c109826e871f021c1a28d27094d065e0b480bf071e065c7654d7186f2108c1df41979c6a041c07b81b500c20ac4043837f05020a0c7458055015e065c09e814b1c9e3bfc0d58efd1a221efc23884770f0e3c023dfc85f088e20bc95e84970a3e04ba109c1ef0faa1efc109438f817e0e3c0a38d709afb4acc2f94d718502350c0f0828301ee065c0da91131ae247e42d284649ae318f46a686c28fcb0eb496d85fe8f0b0b3c06e438f82d20dfe0f7826585621f9413742138096084a0b4cd71217635fc6c98d7d1d3a096c8b8825521f203bc158805502d20b6c7e7805d034a021c0c18107007e1e140eb82650f6e1ecc3a793cf0f260dbc039812107ee0e3c25e915f03e717f41df41699f9e345c8a3805d034a36bc043810706fe45b40a290271146367c9bc879527aa217c6b2889502d205ac137870907921654251832103e613a442288809b3f00fc0838d9d8f1e047a1bfc37f1145366604b800704dd1df60d2877d0f72075c6cbc3450671364e0778f63050e06147e78107008a361e99d80969aff35c485d80bf1afe361c74e4d8fa79e01e26c6c1a5030600fc6aa4d879b0e3f3a6c5c1ed008209bc3e280709b0f06940c1803f26ce35526bfcd711afd361602381ed1b07025ca05826e9aff42ec6bed147029a45b42dc916a9af3048428d812e9ae71cdc406834a86ff106c8b5437d86fe0df43774d71817e451c6b7c3550675354623c84969a9b0b3c1a0492b8562010414181ed04de1f543df8212917f051c8a348bb88561a8245cd3731a5522dea158070916b24ac76c48b3a73a0f623c2c1a50f091f4e0d787d28eab06b43aa44a78562129a0bfc08302fd1e2e030878a916301ac95d475f80c61d7a456c1a726ed1436286850e915711f49ca48a3820e50b244dc0832849226631e8f06903f069c40f445b80ca116a14fc06b053d22560d3938c911f11d46a6488d810635423e1c2b70f85222e20d92c280eb017403a407180ba01c203bc05d00ed01ce02e807280f3017403c45f18de617c22f9c6f30be508de03082368137020c04d409f8106027a137c08704dd05ae042816a82df02140b743d980c60f6204bc083012d1116044844487af018c1eb43dd80c60f721edc06307b508e60308238825f017c097413180be04c2096c05f0259110e04484428133020c04c409d81060272264c6f50991131e37a84c684e3021c13844498112112238bc6f10e2d1c6e378871a898b1bd426245f58de617d22f6c6f30bd917be37985ee910b228c44a4871914621c2421c8a310851fce45187f290cb228c432487f916622620fac8b303e91f7645987dc8f5f22cc3d7475791361d5a43ac89b10e91efe44d87be8f27226c3c9485f915636123a7c8ab0e9d209e4558884901f22ac413480d901e2032400c80f10011f8640787e08f9f203c3e7485d90be2172428c85f10a1211642f8844907b217c41e47b190be1ec243cc88f10fd21ce447887290cf223c43347bb917e1eea436c8bf10f1200e45f886c8d2f200c34b48899006223241ac80310692066401881890ab2154445487790aa21da423c889108d1ee644487b88eb722b43ad4753915a1d4a409c8ad10251ef645687bc8e6f22ec39b48af91721cda44cc8b10e6d225e4578736912322dc39b4883916a1cda36cc8990db1220644b86d88f77224436c469791061a5a3adc8810d2d07d63dd81f480331d6c00c47578eae00623a9c75300311d3e3a780189aab03a402e8d549adb01740d280eb049e00fc0c18d548f4301843d04d658212017c9b24169834a05a211fc069047d358e386931c9ac3023c96b4d5f811e4b626aec74925c1169602c85a48d131cac344424380d2090a120c06904810916034824484ff023c13f4277811e09da13cc08f04f109ee047827a9a8f023c946427d811e09f22b0c72d0ac11a36395868c8ac71cb42b145658e5a15922afc72d0abd) (ReplayFast.packedGroup 6 0x3aec7ec82b703de06142538281007a038c6c19109034a02140308dcf020e08dc12991c91b3a4de43a7885f06de11c46c2902f028a47146cf807307ee0f0c20a91bb236e0fb428480590bfa14041424d9f81c634e26c2c47106de225426c83cf23760fb41fb8dc5238516567b6907d218a06140718fd9008a44ec15b81a5020e02140308d9d26f21e5442f816b0b2a04bc0a0902e8b2b150c23884d90b2a471c0e185aa9b070a2c6c24c17a0fa3db40a38ebb1fb20624083803d01c204f40a5902f238a06ac60b877b013135e60968d6d9b92047a60bd3cf0f264e0c6bc8072894f00f40708d82846f0624083803d01c222da000c197017e05a411b8001056641d47a581ef1f5e03bc0c58045094d00060008c171ed200f40c2824f01de01c469cc76d1a4f4ef404c4c17856607bc60b803d1ad9305e69c83471e5d00060008ead233205346e0400183de03bc1598d27182e00046e98d9f050e06146ddc26f26ba1dfc04e4001856607bc1248251182e03bc6e88dbb1f323d6c7c9803b034a3cbc0268f870b4a10c42fe80c9029a3e5400085b31f163e5c1bc83ed1ae213f46eac57d09a1305e6b68c171c41374e71080451c69367e0a08f3e9a4f07bc1598d271b3e37460778e211b770a1c0c28dbd04dd367e0f78d9f008a305a6cfc0ef1b3e3cba693c1ef056635b46938e209adb03bc0c284a69a4f07bc07781c705661ed42538c179f2605342dc8f94894f0a1c6c1423782d20acc0cb823720ea3d2c82f81ef050e039413787d5279e051c733824f007a01c211bc169032e05847b490c1028e3ab412780e5046e04f48164237807a01c43b6934702123f5c0c4811e82d341bc0b49136832f02fc6938d11032e44ec83e917f1d76129c86291c301d206940458c17205e06fc7ec82370496094c88491c900aa36ec4514237807e06940428d8d068a08dc0638338982f021415b81ef00c2042460b824b04a644248e480551b7635b46e24dc788460fb26e2c0730ed64de442f874f025e11c423a847906de13648dd91cb0c362eda6ddc3f70822101420d91b7237647142fe871f0cd635c430b861f0996362e18186ee982f04240428c171adb00fc7ec4c17856e07bc03080710ed64de49b0885f0e9e04bc9d5847108ea0dbc26c8c16894f41f4042917f027a40bc7ec81ab007e129a698c12f257a006260bc607182d129e07b82b700c2022c8e180ed094e01cc3b5885f1b8a11d403591ba894f470c20d814b238908de07682b700c201c43b5833910be034c6e241979a4e02fc0cb91371d5a3f5c8cc80eb20ea021415980610116129c86081a51ada34ac1a2876b10be08dc67ec0c71173031419f44a781d641d404282b300c2022c07b8237027a40b40d588b8846f36ec23a806b232d084e9e48896832f02fc9938dc703de018415880871a4e022c05f8197049e399c77e8161034a03cc3c2885f125a1ecc9ae826f1c6a0b6c9e641979b8e349c0cb8e67046e3eba0cbc1971b8e084c25380551a6124ae20d8078894f03bc0e381ef094e09920cbcdc71a4e065c733905f125604f40a590651f5e40446c58055007e34ac08282810eda02bc9a38cfc850b07f4113423783de0ac401f8d2b12561dac3b6906526c24f549a38055046e4eac13782710e0e0a0414282f9015e0c940c087fb023e1fcc08283129a6324ac69881831f893736159860b259608e26e5c12f1b934de43c74dc782d241ba693cd272386051c0a690c50b7247126e2c4771b8a070c8e34dc588e211e406e82cf2395349e6938dc3a332051c0a690c11b8316e48cd4dbb88ee36ec0e1919c9b7711c423c80dd059e467a693c04f01ea021c1588dbb20de428403081ef01e601fc0a3814120be40440d38d2704de370c9d682511b81370e07982649b8350c485384750856425a6ddc2b1010e013c07a8065011602fc0b4816100c207bc0e380ef029a05046dd8db7834a36da1c7c16101de071c0b481ef017e0e3c19d4db989860482109c0bf02d2084c0b0478588e211dc23a84791e023bcc78281c300d61e126bfcd7f0386493a109d32701de071c0f782b11b7238d40c182131d1601546de8dba9b7f04bca1c816a9b7b06943eb87b9271536e604581c703de0ac40278141029a36e46ddc26f094f0a042534db980ca03bc0d280610562021c6dbc7d50fae4eb49c187ab286236ce0d28db30306041c0b585430b0e36dc0e1924f0b7249526dbc47101ba0b3c6db84790b72495a6dbd04f249e04bc26c85a29b6711c47ff847708f2400c80281c30f091dbe34f8018894f3464057416182d207bc15880bf032e05843b78f53050e0394137935d0efe129a3b7c24f03de1dba6a7c379176d1dbe158876f1eea3f8414380e5031201146c1476f85621dbc137935d0efe36cc0a38d4e8edf0a1c0a38e2082c30944127824903de0184158808702c239ec85890cd21e203d4027807f028216942158fbb202e43ac86f90e3020e06ac6db41618ede03dc128824903de0184158808702c2444c8fc804f027601fc2d28fe1206e10ac8f991e3020e06ac8f38db781e60134a1b476f849e1dbc6d9c0f3028e3bf23b7c24f028e04f40a58e351c9e3bfc0838efd0356093c3b78f05059e0d543dfc1b506711dbe03082b1010e11e43df419782d207bc158819701d61dbc6d98f53050e09bc9ae877f111936d6038803d1ee9))) (q (ReplayFast.packedGroup 6 0x11d41b78d9f244a484c039861b07ee0fba0aec15d071e356c3be415d8f0a02fc0ae825304960adc0f7806100020f4491191d51efe1b648698feb030a00f408385cb068a4d2236cc35d1fd6172e01e8087020e0624253828105ea1ae406d9225243a11e449693a310aa4f3c3ab86a700e60dbc1e3860707ee0fbc90943d1801644649119405079f1604190c6bd0e7d05763c280bf00020f3c09383d11bd60adc0f7808700c23fac083803f00e21dac3b6936127aa1d3c9a387a1275609c42e5870706420574090849f0db21d9c18943d18f0a0f447bf803d00e21db49de87a71fd5360e0c28098916f0adc04380610faa4eb49e793d3286201c403c93ab08e2010c01e83f70796181c7c38da71f150f4600080bf0f0a0f441e746bb8d761cfa1e8c3d121a60fd47f547aba6060d221fac107007e060c45b43d18116019c15b81ef010e01840d98feb020e00fc038876b26c2217c3a793ab08e20dbc1e880dd24260b0c1fa92250a0a121491047a7831202621e7d03f056e1df408483cf22321e9c04380610f563dfc11bc2371fd51eaea0382c3244a3fac01f80710ed61e5490e43cf856e07bc04380610082366c3b5937926c2217c3a7812f275611c41b784d9079e181c5db92128f4f0d148ea835d21a636347f54785817e00046eb87851cce1e9c6c180fd05820adc0f7808700c21eac17a828104de4eb4a18879d9b261e748524d9388ee42826c1c1a70f32417a3d5c35321091e163c280c501fa0b0419f83531d951e163d587851c9e36dc76547d3a75a11e4a1847859d960b0415b81ef06a61e1471093591cf606146de87d28f0b0d4c0d582c1056e07bc04380610f0a3774a1847d39bb60bd23c2c08b0f0a3bf23d5c2c10f56024c3e98d93037e05046d981991b0606948664d83856e360c03281ef010e01848898051219a36ec3d981d7068a0bd41408dcf04de23d49d680dd08e250c26ddc08727aa217c13784710502037401788f5032e089a6d9c1411b75364e3e982b703de364c6dd8d831b66070c81b91131a3e43346ef91f50b6647da6efc2b7010e10a48fb91e709021d526d9c0930fa607bc15b8d931b7601946d981991bc536ce6ef82c11b65378e6e788f49bb317442ff4dbb830a43326c9c09305820d4c17a87b5050236ea3e9c14706ae0b0415b81ef05ea0a04137935d0efe364c7f047aba6b21eac3e98f751b6f06fc68bc2c10faf0d4c19c47d3837e019416082b703de021c030808b0282037423890cd034a3764496844703024d743dc81d7288609ba3d5c2b703de01846ef87ab1e7e3dd4160808706a60bd4140826f0f6a1f4c3ce8f968f57377c3d587d7206e022c03282c11a2d36ce15b808700c236cc86647d78f561f5a68bc2b7010e01848668db3038647dc68b87549b6703749ab83388faf43340c18fe08f57013c0458ddf00ca0b0415b81ef010e01841a982f500fe0534140826f0faa1f5c9d68db727061eaca18818108e203740e18db30fa6405c2d990508fa71f5c3d581090fa605aa6d9c08b00ca36ca6efc1a50356405a6d9cdb321dd36de3ed883507ee022c03280871b6e405c87581ab092e376423b81c321dd377617a93ad1bb70a041374dd980ca021c0458d4301ba0a0423893d69a4f349c3cd47a78f4e40426ebc8b51db24754869814d243e16e490e4d1788ee47ca3bec1ab207d0e3e0d290d2817f00048379137017e3a741c78f631a2e1df415c917301c200f469c8dd88efb00048aa8ddb058222e43be4dd19a7201ca3bec00120de02fc74e838f1ec6455468b80e11ba242ec6ed82c1007a375c6ed81a51a2e0b04070803d00ba02146ec917305ea0a0404b877710be12143be4ddb86a6451a6ecc0730d7245c420e916a9baf1db49de9441012d36c615c93a29a2f06247e7438f817e3a7483780851b6244dc00080f9071e374485d81a501d245541608d171b8a43e268bc2c100ba07b412c914722e20d4c17a82810d7245cc8b582b908f24f5a1c7c00101f2022c05f8e9d20de44dc6e890bb1a2e4554160838f007e3f3a3cac47910bd0e3e07481a500ba02146aa8071068a1dac9e793790f2a0e3c8138109112a05ac2c2916f0f3b070c19c438f80ce06fc06e847127460ae48b9838f0f3a45aa6e9c57d0e7d3746000935922a922fe0da941a817f41bc00080bf117e42ec8a38f6301c6061407e915506a60b0417a8281029a3f3c8b680450b66025c3bed16f03861df205fc00120de44dc45f90bb228e02fc8aa4dcf8d1a1bac1834dc985823716a02940706b24a526e0c1c3071d36162eb868c982f14bc2d2c4a90fe916561b883d688631aac06e40bf86a603f416082f50502022ca03814d028243e40f680bf01e245aa05fd02700be45b407e8065010a16cc8b781c3071e45cc15c8db704dd000600091a5000202fc8c2438f859e4aaa0cbc5d10d1905a63c9877a82c34d1c09040bf800242140b481ef056602fc143826f26ba1dfc0728161030a027205fc001210a00047ba816102d2000405f81971d950d1e24683ec832f37741a38fe0817f065c02780f502d200041c780bf04a2013403f91f90862478a1e1d1fb08f247ca0cbc04f01ea05840d280ef02d207bc04382b300c200041c780bf04920944083807f222647e42d2842b23e6478ca1b91e6817f3f84000c0bf032e000489d907d22fe3db460b90c50b2a) (q (ReplayFast.packedGroup 6 0x2140438de91c1e1cd42b88a0b0aa613541c683ab136227cc194864b0daa17b2707cde90e561bc443f873f0e9a38364e9832d136137a63fb8085011215a42bc8de89c13166443185ed0da613122a9c0850112126425584a91462288c2cb85529c031a643a14df7864e26c26f3c221061136d633285fe92af38041c680891b6a227c3fb80851bce282c6a48a310af237dc70489571c1623cc19889b09c1702b42374e09865e26c26fbce01071a02246da889f0fee02146f38a0b1a9228c42b886f110fe38244ab86931bed38260448db5113e1fdc0428de71416352451885790ae216643fc87af010e382447980ad1b7a26c436b83289c13364c4e98e078442381618c830a9c0302246da889f0fee02146f38a0b1a9228c42b88527113a49ec9a085990ff2021c26284990da61b5c6fe8a450cfa1ccc19489b09bfb15e437c85d108aa157c6fe86869bcf02140448e011bce153c51885771bfd38062b4856b146212ac6ffc3b709a936d66da89f30df214ac9794db58df236d437c92f30a4e14845058a23076212a42694dfd8d32160c3a04dfb895213426fbd2d51489249e32689269beb0edc3014df38b0615826f8c8c10e8937be2e886869bdb15e422a855e9bd7175401c4de99462153e2c4854e9bcf02140448499095615445184de5907a229c9794de38a4e377e37c92f31bbb1be43b4c7691139376e37c92f29baf0b1c19f4dcf8e9a1cfa6e2c5d50ba600e26c9c5731b25370e43688969b7b149c262838d08dd1f2617487c89a9315b46a44dbba8020d2a6dbd3f524e536d628b92f29b670c641b64da78ad21cfa6cfd32f24b9366604480871ac9364e04280831b1b0cd40c8c1d30321360e4268d7fa7ea4bca6b2c5c70cf9356e17c832a9a9312742a848b9858e4faa45bd3a3001e08e245ac5790ac9226e1bc842107d920b61ec87d382da01d23e2d3790eed1efe0c580968f6b010c075825b082e01d23d3c5d70d0d1e7602183ff07b21e660b680728f2b3e6c3088f8a8eff1674258855e894f06e4087817687eb182435343d1822a05da1c7d2a503cd0e1611382ff060d0d1e1bc8505068d0e0e0bb9353022e157a1b1d3bd275a36621acc051086601fa132c28303da099219ec1c30b5105762ef8d48817f022c0cf40b18afe1cfa04fc38507061bba000c15d0002027c75680ed2331027e000815d013e43040789198813f20b4000c15d013e000405880ed01d24d6487540b182ba02c404f40b586c61cfa058c0ed2439027e0ae809f1cce1e6482f80f12141027e0ae80bf00020cf4058809f1c42038c9ac8e7a813f027c9ac8f7501c6433204fc2c103de02d406f8353028e0bd43da838f050209bc9ae809f01c603c47c9409f8efe3d4c022809e816302c49b58eca81634d6405890cd01e247ca058c04f01160b040f780b1016e02cc05a80df06a60504a03807f05ea0534140826f0faa1f6c9c1888907ea0d640788065209e49341e88109025e1374353924f1b82494a1acc06121620d64126865f21e10fd60f780b50582037c17a828104de1f549c180b1016601843e1860706b203c41e8c065209e4934084812f09ba137c6bf829f24810d669c18fbb202e041c09784d91f7642c4876804b09ba137c3ab90ef21c60dbc1ac43c386ae079a1afc35f0e7d0cf60ae88b506790e3e7dd80e31e5d0cf686980f12439057605f800102ba0f0c19e91851fae0e3c6db902c871f129c125910306a60b04a038f69233241d40c4810707a2021403081ab1aca08b41fa8281071d129e2538fd68f0b06fc1a044a7807e01c43b6934720ea041c08f83530582060c3df90c087eb00f444d809709264e9a1e8c03d1ad90f0e0ae8ead1b86461219ec15d231d08de3a6836882bb02fc0308001010e07bc15b878502ba0b0419e83c31e9600f41e8824b04a64194853908506a60fd482f90a1046e01cc3b58db70d72404485481a70f290fd67a5803d01fe0bd4140823704de1f1403943d1807a01c43b5908503de0adc9ea83d087870cf484282c106a6501c83283c303460ce21e1c2c1056e021c0308d9b0ed61e7442f433d867a068c6994359891a2eda19ec2b703de021c030835907ea092c12987a71eea444c8fc803d0786032407f90cd23e606142e584a723c60a0402c85fd044e00dc19e847908ea47ec8f3861b0f73108c1f743c38582021c1e1892d088e4d743dc826f05020bd41a28357219a06140eb43c38d720f0a3d3c7a7018a345a3d3c3530582021c17a828104de4eb49ae94310efe22347cc86b91f2611e47cd43f586b24d641fa8db50eda4ef47ba90cd007a360a3bec3570f7d0fd60f782b7116e0f46137828105820d4c1c7c8b905e90d66160935906b21dc43dc83d104960e3c1a28353222643349e5940487a30f4486683f51fc11b6603381bf01b90f461ac876b056e07bc9ea826f050203e4160835305e90d66160800b1b360f441c7835906a6444c94a940487a3366c160800b00e200fc1e88dc522250f461608353280e3f121c7c0f9056e07bc043806104a6501c17a912d05021ae4137912b0fa644ba0aec15d211908de85083f70836101420890a3212e424c1bc80590bfa0efc266846a82bb1e1405f800102ba032407c80ff071e3dfc869921d03de0adc030823704a6488c1e88fea8b9700f42088dd087a3061401e8087020e367442f874f08f2) (ReplayFast.packedGroup 6 0x23bc34c869521634ec43a150a78116023c17782a8a0b70cbc8495059819603341a190589467058c51950599f5a04f47ee48e39f02428c7f280cd01960ce447188d912da0cc42b486f120b221fc403834b038e3eb282cc08b011e438c49e82a905560b4c1a4880927ea08844c189030c9a1c6c2be90c491c73e042b486f121463f94093808b011e0be437f905911c60cb418987f10fe61fe443f880924de0d2416982890552235282cc0cb019a0ce485180c103ce3eb6045808d1e9f3d3c7d64fef811a23644b6816303a6416a7c0cf81028a145c851812721623fbc7db88d89fdf3f947c081451fde04fc82c4fef805a032c7c081390a2e43c47f28127225e25f27c0c0cb005a04e487890a3019a444c47683431f013ede37f912a9f03032c016813921e237ec045913721be3fbc0c48f809e9f429c7db81891e9d44de04690df211d446696f88c29f5b3eb482d5113819600b409c8dfb21463f94093808b011a444c09e9137223243147bc513791b2239c293912f8dfe0be48955113819600b409c8dfb21463f9488c88d9218a058c8895119819600b409c8dfb024e4462896c3771f15444e045808d22263eca82cc1631f57022c04690591e8a062c7d5511985f2446437f88e70a4e44ae18992f322431d9c454511f9a3e0db288cc6ff05f20cc40b1832525be1fea889d06103163d32884c1ef0e9d438e048808f0d261a54871898aa207160c9d950f98b121532878c091011a43be2588564a1db07840cc50e3832e260a86fc5271401434e2938a0ea19b07841b450c1865a4302862c52712e9430637f82f926093f967f288df2147022c0468581033d422638687249fcb25a401680cb0272049c8448fe5215226ec37f90a30a2e4bcc44e87ef21770c4c858c2f7060d221644288c29c6b38d42624d9f8de2367a851c0cb005a04e48448fe5215226ec045808d21463de2854c70d0a721d2c3925089819604f4066808b011a0c6419c9089214e3eb67d6818b1e8d429e0c181851e514226045808d21113d5e0c48f56a14714ac29389990b4a267a844cf4f20b606247db4fe58196033419c8fdd811602348408f7103123f727bccfe5211206247bc50a18d261a6c43f88c1205d424e3498267112e4f24191508d840a081c3775085a4ce14842c287f710b216f283ec1f7048141d603081eb0e9d1ee61bc87b8a0df11fc1bb861107b9419630883daa0bf042463250518af223ca81fc08908fa217a81bc1bb02ed40be3808742a05b03fc813c1b501b9407607f9017836e0372808c48f07e5401615e829d03f209da801c70f0bb218ca800d2890e2d3fae199834a9f8b019c7e24fe18b8e17ca7ecc6f124e60ccc9974fd78f320f5a7e7c84b0a993f1603585128fa703dc798431788ea10143e983da861f0c3c368831684cb19dc1324fbb807a02627d7c54908853ea631682409f4f01cc7d1d34d092d3e8642e88ae9f37060404c4f9981da11cc6324db9809a36e27cbc08f058e03727cac415098601cc9f081209f2704549404f8b8ea61db2632c05f18c93e1e02c80389eeb120c30483d89edb06e408781389c23121c7084f5b9f4e3ea42798fa09ea706ec6eb4f3f8ae216ec42c885b0b324fd426484c707fa1b3c92e47698ed249ca783c581015a0682710c2312281383654b8335184d37e62e285ee9a7b126c28c84c69a532184525d27b27dd291640188609417126c5054a318b7a288e42e88c6941714649f784c713e720ec46149d3863a0da2493c7490e4523ce25885608e430bbc1b6455391e6154c390885d108a20f44938a4b0a2e14f429f853913e6282a2a9c7b10aa523ce4638927149628c469e88f30e9234f44938a4b1a52288a479c9270cd2292a2a9c55311e6249c52589d314771b8497f4a31924e292c29c8a23a7de288a4f9c9f31446163424d92cf1e7e16ea390c5530ae623ca2a9cf071c4228c44938a4b010a02242b5854f109a20ec2a98a0b093a291451d87490e4136661d685fe8e43249c5258d3d0cce34a43908a230dba14642ff838d098929162c08927149629143488df8948b154c50586f5011202147108a310ad6153c42788791092249c52588971b322914395873f0e9638322a9cf070afe154a79fc517124e292c38184e907f214fc4f94f079c4228c428b892714960214044856b0b12153c42687f71076210c42c85bb0a7a14fc29c8a0b13e6288c24e92cf0e060fe42744ebb89561fd2267c4ab099d38862bd872d1c413ab619683269c43249c7458a4a93a7249c5258d9325da274a708c38107dd380e331872090fb219443e4df9948a1d246f44d3d93e6384450585251c42249c5258e0314760e4c69e8df91d15380e4f98e11141638847018ead1a7a17fa756c9270cc6292a701c92714961b8c7454d3d93e6384450585251c42249c52580831c06117c69e8e8a9c07249c52580891c063a2e3a4873e9ccf1bac3014e35907a22ba710c085011238846a48e349c43388471ac57914613886426883b0a4a15a439e892714961274262838d072628ec33185ff0dba1c82708c57d0aa7255c51884d10952154c51188510e06165c46387449c1f16244d8c56b0b79255e2bb84ab09a1249e4d8889f27f2255c4938a3a9363255c51d9341136229146fbc6911b3126c64d887330ff202140438df69bd31cac39f49b18fee1fe443189571476))))) (q (q (q (ReplayFast.packedGroup 6 0x453a2d2c70b051f1d2c391428ba14e02d618c80b50b4a26ec37889690e9a250c8b888e3051624248b9894d113e21fc19b88df051e194432689990fca26b2147c08b011e46341478f7a929b15c42b5899f1ad2269a49ec6f10a5615cc8af428b863202d44a18969019a0074017936f12120a2c11889b30cae26b4113820f019a032c1a1910e8517250c048808b003a023c01791331ebe0a2c87b82270bfa11a22d2c0b5128625a418c801d005e1d2c49e85a50e4619744d98663135a089c484820f046243da2d2c0cf019a1c3438587f508ce4ab44d189b30b1a26d435a869b2411119e048808f0dba1a3205ad12f016a15f46e742918cb617fa05ac0b508ce28542b889650b4a0334065809101160074047802f011a11ac2bc8581146e23ec0b18291149e065c5208227068624dc107906321fd23b62b886f5120523a630086eb0609119e4be8a0711da0c643a584671ad2358c4a688e888cf23b418c8467215223a2233ca0711da0c6423390a9129b033c065808d1436168c4a6446786321d2c9778466940f02440468583140e15e42b14a0791da0c642c490a91435280637a90a093170244046857b0ac525f618c874b019a032c1a190cc91db136418c80cf019a032c47685a312f30d0c4bac58d23b525c61bb935a929b058c845493d819a23d6017936e91db13643a583191ad2119e3fa87230e4a15e4048808b11da10b423348ed8122022c018801d0cc60efc23647f5819e032c048808d0dbe16a42b345a5816a0c64048808d132224f42d2897d1ad225d497789790fea160c2b388818dda0c1a3fad0e3065e15c437a88af107a022c0468519093619c40e384c7033223640c18faa8ce33e842de45a58b4a428c46c45a582c642a42b58543127a438c19780cf019602342d18979283e16144288d7b115d0a4617c832f0d2644ea109c881107a131205ac6710116023405a8291042615fc7ee42138ce202d418c82130522007401785a5044e0c2a2d2cd6911da15ac37882f90122023c0cb905b11e90a4614885a48d1f160423545a58426239c2b8852705f20cbc3788091011e416c47a819711de1a546db42918116023487642138116023487688d8816b19c419786f1063244bc47185730522084c8718975112e35a4424897d02c6507c4bc84a90b4a12a4045808f011a14cc7a69077050e0a2c83f90670afa1fd405a8d1f02ad169628b852b0fea25c2109c2910ae619c419786f10632169434a873710fe200444f821324e614844ff868f21be058c9f1468f8122023425891030acd084e47183190ce20a4410986f10ae60cbc2d28695112e49ec39b880105f21bfc19281631ad21a3c9f78a1a8d1f35a406780cb0122023c29985a725521d0c34c868e84271bc42b9832f0b4a1a5439b880105f21bfc0c082131ad2240c519832492070be482d4213865e1a5444b8091011a283c13385c704261eec0b18499116a28022d2c6ff0ae60cbc3788091011e240c43f889f25e6145c2958521131625340cb8a0713de169450f498b85f215cc82d494d8a2e434c51385a513f1240e048808b011e1a4c4818197141e15f41db846c9207033c065808d140e35a451785a702c6162484542918ae619c419786f1063244bc048808f0a4e0a4448186ff25e6227c44e887f24f61a4c34a8a3f1c021a2a481c5270ae61bc4045808d21c6260c43f889f25e61c6c7bc86fd0c9625e429b89708523024404781970a4e15cc0c0832f0de2022c0468903129a262c939889f10fe1a4c3a6873f22da41c41488f449317024404781971316099c8c686510c8e25c44c385cf1b31253619786f10c7a2534871895190fe227c38d494d819a00bc9b78091011e065c19786f1011a49cc44f887f0d261d3432b873f148e45b41189068920715cc293832f0de2253443f889f24e6240a4a6c091011e065c349892e8ce30c6449e91970ce1235629b850e8ce3253485188d50aea0cc417c86ff0de20244047852725e6227c43f89511126170c346895f0ce219cc8c249518122023424c849d116a25428cbc319011602346b489510afa465c06680cb011a058c1a19080a32f067c46a50598116023c82c517f811602342bf819ea2e71bfc93992750e2e145c29085271332191c4d1899f136612a43878778a2e3024404786930d2a26d40cb89ac90ab2154496516fa2de248c31f8928a2df191c3268a3ca0c73d1c1459062a2db15e4519515f9afe220a7b5c28b05063daa882c0cf0196024404690f10b52158a7accf59050e441289dc267042544de2e385eea25f03340658fef86861d82519ca3311e936de6db88829fcb12742634d69812202342bb8d689fbb07840ce4d6989561592471cfe5019a032c85188e3068600b406581391ad242a47ee88fa9ad30c7c6b488fa9fcb238c8518fe5005a032c09c80cd06723fbc8978d69063a23ea897d12b11f60cc417c8091011a44bc400832502c628dc25888b4a25f0234464912f146e058c840512f8122023425885670b064c1a895c5390e9242227f7c02d019604e406088d9132214e46b490890e7a43c40f38fef12f935a609e8fac8427023c04683291ad2084a862c8790ff9416611082aa9f03172434982671b87370c33d48e39f02428c7f288e320b2236437f82f90de24312889c31322421c5a862c5690122023c85388d5065e416c47a81970d16) (q (ReplayFast.packedGroup 6 0x17de20284030926035406880650bee471476991e309b2169c201840500ca10047888e3d1c8a471442a814b144121560d38543020a36140978e6d0f36156c6a991fb1e0517de20280d501a238943a685f70b5234b22fbc495092610042028e250e9a1adc35e83f707f21cf442a8e291aae100c2fb8e409aaf150c034806700ca016c7508e951d46390c7538e930ab60ad474e808906ee110c41481c5034e052c73945f789b2150c03380651a5a156c72a85f71cb2355c7274e559e26355c77f4d2d81a603441a091968bef150c11a802b003614cc1df846b0bee195c3438e55034e34b430889d11cd6074c05688f09a5b019402d8ec31e0a0acc04483771a5939560328e550c223b540a58e829cab292450491f90e35355e1bb906f1aae110a720c3f9080a1004249823500ca3bac7638e5d1dd938a61fb84950926100420283f91c4a1cf43a686b70d7a215420191e1046a035406880651caa16a43c38e411c523b1c72ec5331cc5390606880d300ca0d0476e4e2989b214cc034806700ca00ac00d83bf08be115432b85fd055a39ac7148e431cba3a9c749808503560ad482f4e2980ca39043088ec31c5239bc15980831d1d39ae5218a09149227444aa86f50ae21c6c1998693265d39567878eed0ac223cc265854090ab035406980d100d2019c032805b005600a42d38f0f1da23a8c7768e551e2e3afc15d8611240e39ac04281ab038a2224353866d0c1e3c0442a827f1d61481e032806901aa03442d38ea31e2e184415d80671caa016c01381790296068473f845f034e3c0442a8eb11172465a712c3f9080a124c11a80d501a201947128ec71dda398c77385a6a40b15fc26a4ee7895615dc26a4e6380ca0fe403384051c96100477583f70a82052c26c8e771c62069c082812f0f36354c8cd85431b0a398c2ad8ee723f70ddc221519b81aa03442d34e25880a12541fb919b1c4a4812747c1ab20bd38ee0688027252a05e2712c2350a821364015801b077e17f48f0806700ca47ec7688e8f1caa052c73f8e3b034e012c082812f0f364ef439f80d100ca009c2c0857908c605e47128e15013147ee8f080d501a247ea902c40123c2035406891bb23f74bc42d351f9914e217472b519b880247848cd91bb23c2035406885a723eb15dc39f51e181aa0344032872d0b4e346a70ace151c2e062472d4e158316060c70a4169813205a409051c780ca020c0448e1908be3b2a8d2c2bb05663b5435c8eb2a337133439f516da3923b2281dc06b00ca3b242018ed29caf15c42de482d802e001c4164e4580d6019c0328e5708063932510c06b00ca3a042018e78846b08d48d280d501a6034418e83410a7216a48ed48cf838e053a11ac31b234a14f43a591a5144208d4391870b1c8a4714467916d00d2471c8a648cf8a7e27c21e9c04300e60e6c409876c846b469429f8235144200ac00d83d31c62198c1df43d3846a469428b806700ca279429c814f0ae2279c0e39308846b19748d2919b007e478403385390a7e2884076806b00b6478c8f6903b080a0414467807313ce27c43b583d30e9e08d44b751e381aa03442d451e1a34a14e406a80d100d216a48a6519ba34a035406880650a72466a718c06b1c6210142088ff29c6301ac0328e3307f238c28eac56b2769472e1cb8752a393101420891e0a38f183490351c580d6019478a924b083a3be278ac40508063c528ddc06b00ca3c3c2029246a36f126c26251ad86361d2c39286e125e946960338065063a05523cec3710f39467e035806900ca100420d8e9aa1f701a40328e9f21f6095489e519d9b420b928b9c0d501a201ac03385a9233a169a722c0d501a21c342d44e4180d6019c0328e4d1c823964722861104922492510c31d22e601948cf8ed122e6467c033806b0a2601a490291ed2076453420484df13ce35743858a2112ee08c448b519f81aa034403580670b52169c386919d896214428cdc5a91da1466639692f0a32f019476f51738a7245cc06880d50b521c7c8ff5173863a034406a85390b52034c8b9834123b545ce51d828ea2db01ac8f6513ba60e44be1a4910f901a2322760c2491d81440e73982511ce943b6129825b21690a7614e82f4a1c701a403290e321da43ec1298e8ca1db01a4032824d04b23a7a871c06900ca3c2c8bc824b2261399e7338304a1bf01ac03490d38b9e18da864c06b00ca3b2412791a2a17f1dc441084050f3d42a634186850c611d7e3af8238a11706ac982507f8af6068283bc37107f60f5a833c2bb047136be6d78832902b11cc2218399102a20aa831d2b507dd3f7624783ee9f57432412790be9f43032406386b4878703fc1e145598ab24a027bdd31b26dd3de607b8193015d3d161c486ee8a03044c28081389b6f15e4226877e9b0b06ac08481831b7d35ee07a807e90ab022433b81ef10aa08e46bd87ca90ab21543edc26f0fb635ee44486a690ab0b7442a86a69ad336ec38d4d63912221e433c4a3382b60c92513c069048200bc06e4a1f8726286e2e385ec941f06d47cb487b90f619e2505c3931c11281e2b88a0a936b115423642918b9e0a424d3c73d089e11aa4d1c3010611267e2b585890a95266605682a8876b0e8c1da803892fb1a54199820f05b60a6a4b4c091011e36124a6ce9522860ffc8a249438d36184a46fd133228e19dc8a847e58462) (ReplayFast.packedGroup 6 0x18da718c06700ca392c1fc8e509c57100c72a4d5580ca38c471b47c1a52e48121e1c7c108220f0c6aa4a438526026a3e0c3c3042a01ac7f943cb8b9e17fa1e1c21507fe10147fa42159c56290c1e18067042a13947d242159c5601943e083c31486120477f8e3300d2019c782840b20123e947e881af042a3cc4231845f1ffe0c847ed808900b638e210ac0650f8200f407083cb1fb608541af80691fa2034c061805b05ea1ae4140900b057605fa10ac0691fa2019c7d280d100b6009c2c08579029605e47de82151f610f2e070803d00d23f4402d801b0052093c15983cb02fe3f1c14085fd044d3c160328e369e07052c0d04e2b9c663bfc5218065080a0f0c2da814b1c55290e77f8e33078601ac7fb85b502963ee24e8c95513a226bc52189851e03099c937421581d2085277fcfe31dfe01942028e2c9dff01ac7ef4eed8dda3bae37085149dab1bf497944e789ce131210ac109042938e6075824f0566217c632876b000a01c2719c06b1c6638e47fc841b1fed38e62048405200d38ce03580651c7238ca753c06b1d4e3b54204840523f93b568f5841b23d13b4603580651d86226476884011e153b0e2048ec29da301ac03288991e213b0e202840b24b13b060f7878a9d7f0adc9d54eb984c649ba758cddd27f13a9e03580651d923b3c2008ecc87970acc0f5829302fe026c1e5877b1d474f4c11c4ea181aa01a4032802b0e2a34460998d109d3b15b47f24e83a1ba10148704e6fa46a10449214e6d80d601a48b2919f22c539ae892841b2245398e731841b083a4922731d243083e491210ac185042938e671c84011c6d3976273925c8787019400983c31c6d396641093a1257a4e8c006812e9cab0ff47744e4f8b8e1a442f74e438b9e18026c5c6e90dba144231ccec11d4917b62e285ec8787004c1e186390816402231cc0131aa918d631c86dd0c690f0e00983c31aab01ac7fb43c39b16004c8f0806900ce016c00d802907fe10247d28fd11fea401c1e184cd076e35547e3822705021cfc35e86b702963f6c8058fbd01d6093c15982e50906069c46593309aab01a47e880671f4a18f411a824b1aaa3f6c46589330e361ae4453900b10ba120c15d88ad0b7d35560348fd1049601040338fa5046a390c1a289330e36229c42e85bf0b76069c2b98d549c8701a47e882b301d607ac12580d11b361dac7f693611a9a08e4308900a878710241fb83ff1fea01a47e8823503e63f1c12583c29b17004c7f144f5a3d2124e1ff91e483e700ac00d81f2878724cc79f8912802701ac2fb80131fbe004c03585f700ca3b2420d91eb239210740339035092612541fb91e1046a034401f810509ea1dac3b6877326f24ef49a387eb23a6362c7b98e43029e0f0c0c98181210604840d584bd025e391626c85409c87019c035903500ca01a48a280c300b6006c8d190c905660b9414080af08be479c044885f0356053c0c990829b1701940358ec9007e03440148099111a06040c582812196357c1e19183050e468a27ac06500d63b248f791eb00d24514015801b1b3634ac88891a30bfa0efc0b4c4cd0641004e2fb806b00ce004c27a904a8027004c2fb80d501a201ac0b485a91ff534b62fe82a3044d0856041803d01321dec3bb93cf2706217c038822d025905a600983f7046a12542fb8d2d042a150425e814b082203440358027007e041427a90e7246e069c26584cd02d23e446c581810306427422f855f02f1362e034806b22ce00fc06981210f261a7c3db877103ae366c6958345224e501c8e04169831605a227ac01323c513be277905d03123d42277c18b03063d2210ac41b01aa03442d491ba802713646968411083617dc249849507ee01ac03480670056006c01484ef00260efc91a8e31208645740a5810521ba22543cd92bd277a1dc46cd8d2b223a46d410a822689df035403380650a6646ec0a88957256d004e8f0801309b2104420e841b00d601a40339235246e38c4821923922ba052c27a84ef020a437444a92bd0ee2366c88e85f91b15085614082a3111a3e12009c4d9083a106c8f0806b00d2019c00991c522d241349248ffd09ea13bc0a5810521d2225495e87711b3644a42fd8d8a8027178426c806b00d2019c2fe8e430296004c81290b91f9a00fc08288950f364d1c033806b00d2409408280d1004e047c0c0818302ee41b2009c5fd0bc201ac03380131eb6406c01f81eb0496366c3b687bd042d04c6465885e8027178426c806b1c8a393c14080131b363f0c6959107222e034c06887d6802701ac02d876b0eda4de43de812f026200340028013020a217c7e1822d0429393e06980c300d6393c3b58d9b1f8634ac88382f506a6445a727c06b00b600a49bc812f001a041442f8fe9056e357c7ea4e45829601ac0d3934b21a1390e035806900ce019400d904922ca3fe40a89125007e04140f5824b1b361dac3b69379277a1ef409782150356485c140909b06aa3de49508f9b1f1d37fe254857d1bfd390632b870f21bd38f637c87409c5311543434d2d846a34b428b852b0a4a147c5148a111aaf15f46fd4d2d8bee01940358ef91a5a124c24a80d501a23bdc0a58e331cf2355c712c4d90b51355e032806b00ce39340d3810500d23a6c06980d118ca0acc76b87d71d7134b6032806b01aa034404480851de6399442ac55b0b4d))) (q (ReplayFast.packedGroup 6 0x8ce04d81610466102410a8405007e002c082804b01a2030c034806700ca08d40a88ed122ea0d740f38d4503020c8469a91cc86bb01a48ba835d239a093c49945bf842e3ac2277c06700d6144c06a80d11cdd058610a82330136102c202803f0812041403380650e36054445381c710ba16fc2e082170ae215cc0b0879a8467026c11984df09de14ac7364e6f92ae169a736c4f5009539ae2c18eb09a5b0d2c3dec8090bef4fd49fc44f5863a28a2277c06b00ce144c6ab8583046a1494787423380ce01940a880d100ca012c76e823301a60d02119c06506aa3b720b4c3510b8204c642e880a8097026c10a806700ca006c01481311c8e041476683f908ea40ec7638233035e13942778eb302d201140258e191a5a3a220b4c4f500ca04c41fb821500ce391c0828ecd013611d41fc8ec7046606bc27284ef1d6605a43cd93471e9240ec0348e9500b617dc0f98e8903d61d4c1bb8ecb08be386407391a518c917de03280671c8e041406880c3097a04840c081e706ae3b1227ac13100ca026c76683f9238e3b1a277c06500ce391c0348e95056603cc8e38c64846704c4032809b0bee3b320b4c13100ca026c766821500ce391c08282170bed04b60228083020a069c6e580e30ef61ddc9c1875710be08cc0964131813610142059201026203ac04d8405234e04c4070809b080a01943c6806b09ea3ddc23183208263026c2058405042a01943c683f700d601a40988ea709ea45249008d9b1a5644548d3816903e504c604d840b080a48043b6813109de085404d8405277a00fc068802708be3ddc04c8181031205dc84344ef842a026c20280672072041403491490eda4d1c3b5803f07ee47cc044837720ea3e1488a43bfa41247dc33b918a86c3019c0aa4217835e1394097413181360ffc20291e4813701ac1b0809b026247248f4413186c201ac04d813123de10748f4413186c2026c035821500ce40d48f480ed00d2451402d87bd23da06bc23b821723463e441598d2b02621daa10bc09b042a019c0359035020a0fdc27782170f7a47b40d78a4300ca343c06880c306ae079c0c08e6b025e13640b4802b00360efc33185409cd70d8404d806b07ee085401f8067206a47a4076810500d245143cd92bd268e1dc40908d9b097a07cc8884a4380d6474a3dec09b00d647a42c18012842f019c04d806502a9026e277836100d63cfc7ad809b237e106c8de409b9eb60fdc737821506c200fc035802b003603ac7bc81050136290c736824f056634ac3b68773268e1ef43f58f851cd607ac7a883bf0bc2085a7a8c0c3003612f409081811ee5290e0358e62813701ac7318f79020a03ac01f83f700d639b4695876d277a4d1c7c2809b1f1a106c7c7409b80d600a404d8a4305020a1c7a88d5f22013e160f984bd02453de603580672092106c8234f5b829613ba7a8c06b222d39be277836100d6052c73744179ea2104420b92449ea348cc20e92389cdf39bc20d841524653cfe1ae806b00ca343c6a2832100d6052c7314d4581a2030c2c081e689df0d8410a806b1e7e432c6a290c309de01ac0328d0f1eb643a419084631f0913be035803f1ea203842778f9b0ef6025c14080d301863de27cdc4ef00d63d440708067202a041403490b9007e0fdc9e7879300e2366c0908253215e12f487481f31f0b437420890e489df01ac0c08f8509dd351610a806b1e7e0d8406880271a8a06047cd817709dd3e6e10a83611e7e01ac6a2818100d242e469587730fd60acc12780eb0186006c7b9c7e9015d3d6e20e90e49a8b01ac0339015020a01a46a290b89e7f3d6c79f8361042a0fdc035806900ce3c4c8b19047237a0414695824f05661dac9bc88950a3e490c4658f729f2301ac03490c922893cfe035806700ca053c7898f3f06a6485279fc06b01a6034479f4f85804e03440bb4f7986320bd27b9c1a7020a03a401f805b0ed61db49bc885f268e225409084d9097a162c11a85409eb70854068806b004e06040c18f5b02ee42627adc0270302034410a8361082210740bb818301d201ac0328d0f00d2019c02d84ef20da403c848909f034e118c22f909706420224239907b1a560acc9b94f4980ce01940a74f3f8672485278bd383020a207c11587569cf3508c69543c383164cec6e5435f81a6030c1af82f486c3019403582151d920f0c1b08e791dea3c4e2da80129b97062c6e54f058186006c15080ae9def021c0f787529c3f01146e5c0e301310d86035806506c2052c77b43618a4a019403580670a2e03440138f131b96387c1b08e6502f239360c9815086c301940358f131b96387c6878e4d1e0a3c5c39f836125413c5e035806508c63bd42068ee49e0b019403394129c9b019403580671c9a04140d5812f0f364d1c9af8dcb1c3e0604090816b009a3b9422f8ef30a92466c77c4dcb80ca01ac0338e4d020a3c5c73281ab1b963c1278bc0d1004e4a02789c51700d6019c4ab89fd0a26160c11a8f0f8a562842782c0450312048277fc5ff1aab1ba426a43cb876e0f2a1e1c06500d63b2428f8ef7029639e477a85b500d6019426c80d501a216a477c4215842a0f0c6aa4eb78d6e1cfa73bc06b00ca39dc73e83f91cf1395603580651caa3b9477a840f1df539567158eef07f23c2a725c3f91d3d387671183f91c3938de75b83f91d7938ce03580690e1e) (q (ReplayFast.packedGroup 6 0x203c42f84430352150c2d3905487bb16040d043c780ca002c0338f131ca10d7e0338e3107fe101482241d18afa13520b0c19302f104b6097879b268e048a05ec56d093a1312009c74124fa4bca005c161042a0414025809b07ee01a4032814b0016074409681d706be004c0418093008a039c05e83c70e7a13342bc81f31c76385478980991ce639ec73883c98eee0ddc83a43c7825a34bc00940bd880601a4032805b144202f4752401381360854025816100160744096835f029601a403280131e2639ca1e2cf0712c1004e04d82150096058400581d1025a0d7c23a81d70296041403283c51cf6385c510808908c6004c24a81af09ca319415983211ce90f1610a809b0096058400581d1025a3c4c1afc14b00d2019402d835f1d3e39f405ec045010604140d380e3017a372a1afc1d70296041403480651dfa3a7c73e8e2308f60ddc0d38463078a3af41af812f0f4620941ee860d06423c2a1afc06506bd0f160328efd08f602240348e9f020a0acc1ae835f89b213948f18f0884c31aa431a412d82c2074401580d50e2a002c025814b042a041404d806900ca016c22e845f06be0f241e384e71d3e39f40d3818b01c6387c05ec77b277a4e0c130812f017a0f1409644e780160584025814b06423c4c51043c780160584025814b00ca0f1a1e4c0650106388c20183211c4d0d7e0e8845f02c2002c025814b00ca0d7c04183c79c463c4c70b435f83a2117c22e81610016012c0a5809b042a0344032802706be39f473a8e1708ea288407983c7035e06ac73f8e5b0ab606840bc43c7808a01940348e73056604141fb805b04c205fc9a382931f0a39c21afc1d108be002c032835f1e26388a1afc1a700160854082809b00d2019402d818b01c6387c9de8f1304c23a7c1598ebc86bb069c0778c6483af034c0688fee83a3026c005835d00ca074471b82b302c2012c0a58e7701de069c10a810500b60f1c7748371009a0f24273835f04c2075c77b87530302062c75781eb1c3a3c1474644e780ca021c04288cd1d5e39a43a688b906d50f2606980d100ca0d1419f8eda84c31e6c1309430878f002c0b0804b02963c4c73b435f8f6e1ecc9c1885f04c30f2409741d180ca002c0258161029639dc1af809b00ca002c02581611caa1ae4273835d0e3e38ac0a58e771d420b4c1fc8321078e195c13081d1123e0e4c2be891284c3019404180891c46118477e41d1842a013404d837109060aec0d3800b00b6098478b93a303a2160447b44e79e1a0fe477843c78136002c10a804b02c20d7472a871f029639dc0328e2b05a6016c30888d1124a2924130835f9e263ba2130c10506e201349fc88a50f9a09840f58019257a16fa1aec06900ca392c74c400b8136102c20283ff042a00fc00581610096052c08283f701aa034403484e709ea03a41e3835f22f2458440f8071064244f487d835d1f0a14cc3c79379042e16a48bb481f880a0ffc0349161020a0354068876b26f2203c10b889522ee13641e283c908be168c8b5854308850d7e07483ff080a002c02d888d06be207c69a88b7064246e269ac00b1b36351245bc81f00b62234202803f001604143b59379112a0f1422f83212386442c0449074903f03a4205840507fe00fc082805b247a438c898807103d61dac3b6937908be225492883c501121d4a1afc05b111a1014205800b103e473c151835e911b069c07481051a56093c159876b279e4de49b08895079a0f2445b481f834e03a41ff84050016041402d881f064246e4695824f05661dac9e788cb27464de41e48894903f03a41fb8405007e002c082805b1f0a1e3c34f832126f21dc422f80711a56470c044881e878f0fdc1ff8405081600fc005810500d20f1c4468f891eca3e7c7c2869f0ee20c846958f6e911b102c20283ff020a0fdc0348d3522f222348b04d358316020c074803f020a016c69a80711ada207e0d380e9007e041440f8895045a08ac1e283c926b50f1e074840b080a00fc082806900b638947229179078e44c2712c0e9080a035406880691eca3d746cd876b26f2085c44a8e251f39391638f80e907ee101401f800b020a062c7228e6d00e21dac3b69379268e225409084d9097a1502736c32121f539160748405007e002c082805b078e34d46958d458642442a69ac18b007e0414a1543c781060f1a27ac3f707fe1014205803f020a01ac034805b1d0642f487984f51eaa020c070888d21660f1e0f583c71b360f147c5488d81c200fc00d80290bfa3e14113879305021dec44644f580d242f401f800b09ea42cc7c2869f06421dc469590c689eb01a485e803f0016016c0f5845f064243ac863808906ee3e2c69543c783d6092c04180e11b361dac9bc936120ea04bc1e380b90471139e10a809b00960584205840507fe00fc0a5810507ee01ac034805b09ce3a0c85e90f3099a118c0f98f552166117404180e11b3607ac89690ea89cf026c205840502c2085408283f709ce133423184f5042e225411a8e4489eb03a401f80690f364af49de87711b9601c47b28f9f049607cc7ae44e78ad2026c205840507fe058428b804b042a0fdc0688027247a1c7c2c085790afa05e42a0909509b236140c188f711ca1c6c24e84e686bb0b4c034824f22f243ec0f991608467062c0c18f4c82c3026c02581610466160c2728fc509e9) (ReplayFast.packedGroup 6 0x489c2da922c817f023405f4f9981123e62863c6ff0dfa2f92861c31f0e5142fe34d902ea16715fc29d84d6a15f1634642509fa25e1d0a84ec6370c66426e24783eca133071c0cd50978a7e4a8a66bc5710ad6335a56cc5730ad62b620c7c573031d4256290852b1969424656f869514f53d662c48f58a1071624983507b8ad615cc56d50758afa02a41dc846ea0df192c590506d8ad6297a833d2fb196141962b58aaa882710642098407246541860bd92f2a0bf0e34800505da512497282bc573156541562e786570bfd414e38786eea09f1a443498a76a0131a44804504d8f624c3a825c53b09a1412624586c28b6f3a342d6c5b70b5a411e1a5910f260d3a369398e53113a16bc74650458aee12ac821c05909a940ee2c488c3262940d616d929aa0631a6c7de9343205d40b62b58bfe975b15ac5d64ac58ad615cc56250298ec61c5a812c69320493c5e78b850aa0031a448008a1aa04b3ef49a18740a03f1a5443f501b893633aa80cc3331ca517962f29290a02b14941c984c4a027219440447418d361c043a0500f893a38d2805c20f251540263498b949ef33fbc7bc500789161afa7ffc6691ffb14fc3944f9f9f3e21a211fc6c30c6a176c11f4ffb8b1a1d027fcc2f50d853fde401889c9feb171437d93e69fe71a4c49e4deb8c0a18041dd8dea9fdf50bc3634feda25e3c32422d4350d8d13a642e8845107a1c0c2744fe98b1a4ed2274c49b0b1a13a23ecc5390fb1380e38687491c0539e62c68e789c6b1bd471a4fe58cbe1b1a7f0c64b143d3f7e32f86be9f1b1bec7c64fdb8d321b127eac2d30d853f4634c8f0c9e8b0e1c7a24fcd9f7a2f327e3c6571f2218d417e86c29f8708247c84fbd8b921a6c33c4fb9a50e0a627d8c00b12dd3eae0e98d729f530b4c1534fa5a5121c6a7cfc83d09913e7632f86349f37056c4794f918b9e195c3004f8f83a63c4a7c6c63f0e2d3e2e28c8cee9f131c3c31846718b1a19c27c2c43500a610f27bcc48b0d693dce2e386911edf4acc2f74d638b8e1a446b14f6b8e1618ea5adc6510c8a2d6a7b2c16315753d76381859727693d6e2de92d324b93d662c68ce49eaf15f41dc84d49aff1be46bf4f55801627ea4dfc00b137d3d4600589f69e9b00cc01a827f01b6183a778c0d701b23bc27a0c5271b7a1c6a79fc3ad1ad93bf60158efc9e2f1ba43184f13a8524bca788c1c7033935963488d649e1f0e346b64f0d8e0a1d0a784c6ff0e2d3c160ec80dc9dfb035430743898712183a6dec581113e16646de4ecb8b921bec4498eca9def081c0fc86009de309fc01b860e9b071be42938d831d5d17de2fb88c29dd30eb41484ed18c7a1c6a765c89f0e2d3b0e32c85cf0e1618c20bfc0e702fd3af6290852b19453abe24e899e9cff12744cf86f91cfd13a626284e907f216ea3d9c4b50ddd1e8e3d187b29d4f2ab43268a569d4320341a44e9f8b123ac274cc8c7260d3a3693d93069d13165c8ed4e8381e634fa73fd2e90e2d39f6245855c9cf700a4069827e9b4b36941a6467f8b921a6c33f4e79a7de288c72b4e7787264b3a737c6690d8d39b602c846e9cd3149428c8cb49cc70ebc2374e5b8b8e224a72ac1d31ca736ec9394e518776088c3014e4b8cca0eb421c4e458362037271fc2ef0ab938ee1dd846e9c6f21fc718c89f27f138ae29285271985389e16486c293cb002c4f2418f83a6063a712c51f199d388e29285270a3232da70fc6f922bd1da63828768911b01344464e1d81da42fa40ac3731029385e8768faa9c2b3dac7ac47e58c8e1f92706c0f305cd0c5e076831687eb120c1fa4dcd84a23732276c6fd09d9382e0308ef69b97102c7154a1f8d22287a4dac5791369366e24190649b03039c04c4d7b858240b26bbc1b70b511efe02287be8a9f15ac2a745cb81ce172a455c063115513d623984f4879306f41e44d75808a372a6b6c5811c151c863a687208feb1c343fa4d6b8d223f826b3c2cd1f5135360e18d4c9a7b15c469e4d2f81fa0a7a123c0850e561cb40448d77259a35d40438d6b27fa359c1238d810dc61b6c6974d618e5a512c9a94559837a15626a3c04f1af535161628d469a6b18443af4d2f8c2218ec2a94a21891a13cc44d48d183ee4dba466c5370a2522de321820f0d2a37e244cc2bf048922362618122911707dc121482d8dd618da3afc82d0ebd215624881c30b4d207e706832d06622a9a3e8c32d06622aa2276c51d093613b2119c2331eae41823dbc405082d1e8e3d188988f671e8c785888b1e211e8e7618e628ab3045c2ac475383f2089a38fc4ab0ac116fe2ed80388abb1d3436244f586e6110a273c61b1fb913360ff8d6088bb045c2ae92808793122442a43c78e920c74391435f8bba114c343421580ae02ba0f9c085021206ac9ad409b8a4e14844fe404b8c22419a005c0670136002c02581f30812101482941f380ce019472984011ca1012e03380650016012c04d81f3042a052c71f4215880a019c0a5901883e7019c032800b0fa2026c10a8069078e00fc202840b099a07cc81490571e820c846e58e79206107ce03380650fa21cf42bc8e3b0afa0fdc034806706be40a482b8f41202611740f980831b96041c82783c9203d1336266846306bd1336074840b080a019c03287d101aa0344034805b06be40a482b845f0642413c818808908f60ddc1598d2b0ed6)))) (q (q (ReplayFast.packedGroup 6 0xcec3b08d1105a603e417a80d30b020e9c9698039060e12d488386ef02b605d437b924f24b64bcc951889f0b32465493b90e2a32b3ac42c49223232a19dc649524f86664a5c1a48807100a1f743fc927b0536493c349926927c6308a94bc3330ec64bca688cba105020814972845f0bf6087492581970d861b1c39e83a70d32117c19d876100ae0e340458d112546496e92d8c82a4ef02f46378651164d344634c833325463d5492780391182232494b8599101a4aec86a8d109f03163462a4f15a5460f3e6648cad198e15c4500420597420a046a383cf076e2e8422f8205032e3c5493b8c831866327c65086f50ae20cbc34d8f80a4ef117c0cb85fd0c7a0c2475886ed0b0648946c492770b1231ec61588ed19253c565d082051e2a3d542fe805701164b5a78ac5fd0c7a015c78a85171c460c2475886ed0dc20bfc18085830a160de48314f158c7a17f402b808b27f222a4406833306160c2419d8eb10dda1b842c18f1521aa15040a292ab0a2a4b661bc92d2840b117c10252a5a1aa4c2c193525b97de30cc4768ca0a49709f48c8d2e91bdd446e16d8294a22f14ac61a4f15a35e446c14191909d43044c3774d1196b202f45a44ba180ae351c04580ad222e0b4c07c82f50b02117c1db83a701a6035c06d82bd07de065c68892d325ca082494c830717421e8c5b58ba515da2ea4118864704b92e86883815b02ea169c7508f1516d62e748cd8ba09e2b4bc432892a49d433a845d492b11e293a866c4915d1d42362419692c49e2b492c78a925a9a23351c0569117079f03e422f82f5057e34441e74ea1a7f236244548ea122b9445e22f9116a54b191457b5117a5b202b4363873d0e721b0c34c80571a8e022c4a492e5043a17ec95292e9076e0e9c94c8fdd25a64a5c88b8e230e22150437787a309722dac5d488bd0ed1445e25a81350dde144c37b851725da445c5d492f1979a192457d52ed867636248d98afaa5d31a343568276a5cb1804970c6eb06114b7e2938b9ca52f4a5c24881bd02ea169a96cc5fd015a015c045894925af0e9c93f52d385fe0c0401c52cb8de2387a964cba90a4a2ed2963c1c102ad4ace959814f026e4a02962cb870d362e22775c135096a3bac08c515da2ba2e62959c135029d081695980ad04fa0814961c5fd06113b2e3788ecaa57712c491252b38e5637bc35b9294a56316245e251b3a3663b84127915aa557002c48752a5859a0902951c6f9222d4a762c48cbca52f12443c380d70d69004e37c80129c73018471c432186421802948c58d19d54a3e01c80dd03b205c40cd528d8ec24d64a0e819aa5130cb43a29411064d4a1e1d4927f93460c2417f8038a4ef2fb434d8beaa4d331a434d8c66a3570cb47294ed39da646ac127914ea4cf162458352578afe49c426852558342067c0ec9280a4a7160c2fb5251815a1a3a870d0e1180d3af675e8c770a4a320a75ec5271d79493e7868743249b1c0461052478e221bba920c589192948de3f988c2a3cf1be48f352338afe3c0c2684f0583be3c12903d2072272094c75952278b0211b2912c57b0abd487e17c921d84624b42909c23122b5482e6158e7f184d482625c8560a40f094412d8e94999f088430145f78bee38f2260c6f90de640042608e368a47148c294851d1969148e6558523199d47ee1c9912e909b12742b6884ca3f31c3c31951f7833601fc7b681509293002c4a4467d84c6110433e51ef86f20fc233cc5c70cf147b631e863f0c96193484e8b38a3d7127424d8c84909b213444b51e78e061c1460851e3a21e1d0a8f0c49d0946334281ac333206937762c68ddca39f149c8e6c5211995471e38786ef0b7f17642df51c5875611928e1c6ff201547061d284d4907320e427551bf8dae1532805c5c70d22402a7d2cfa50bdd46f62b88b409aff4fbc6bf88c2a37714842938baaa2030ccc880516b8d2245aa297c52f1bf5402e326900a9b3b1d3c6ce51b999f616249838c1ea36b0f9c21a51a58fba201a8cfc6950d222f3a8cdc5710b1243944259306a32f4a6c16d8b64a30719345815137841e44dc38d517790320e628bac6950d222eca8b5d25d226f4a2489b516790c64ffc89b4fcf8e06128c2cb8fcf0e890f7605483dca2cb19a418f516382b6066a518ca310e8935762c08e8a8a6b1c3429a8d5ca2c314d4393515f871a17ca816c57120592eb62b88bac917b162445e50af8b1242ba8aec69b172d44f62e3867aa2631c0c7f4512fa566286a896c5710ad6334a894c5710ad63292309c2310c25449e09e819aa1670eac85945a38912168a892cc8f06662efa7a2c48b1e8a183a04fc09f176d3dce3798f729a6f143c69b8510a2470b347bd511d819216a288bd27f25e5445624885a2a22312cc1ef838aa21749ec7004de38b12378a426c8490a9920ee426883b01790c7e29f831f2549441e0a5819aa2030b6c89d50fb83ee18da6c8c87f1b21397637e8e5d259d43e62e790e8a133056c84c50f3859a4dba876c3e7087943ae0f687570faa09b21cdc74f10220e6a874c3e71f11439e2c188cca1cb127487c50e3a1c619143238b30a1c732a43288b449c7716040548e3aa1c314945fe50d585b60d2275ec52b18d5388e7118ebd21a943762b58cd8a1af0fb431a50d599a2147c65650d18de2457a865d0cb245216e486c50cb8b6616c486a50c9a1ae) (q (ReplayFast.packedGroup 6 0xc64180819906d234560dd928097430dec01c484f8a4e445a39cc10f1a6d1c66082812e805700ac02bc74d0b021c6439f402b8116015c015857f09aa135c37484a9095a12bc28b86030bfe4a6431e800b1eaa1c6c6ee89e68def14ac07c46bb8666446a2fcc949255626fc2a3c33321a9142e3a2930724990ca676791a9049e452a16bc11f268e20c214dc7f91126151c192429997861a6c5e0402b80562e8402b829905ae0a6c28b8e231cfe12c402b90550116087413e8db707de0ca42ff86dd1b16142c8b9813525310ca62bd872d0e7e015c82a86b70d7a0cec44582d10c7a022c05183291b6e38442fc85830b3e3ac47aa80dc8bf312c42bd850b1f8a1aea14dc2d7053200ac5d0805720aa39fc2bd808b0126082402a829b25324b4c0ba84b91e8a0c1a14dc29b137d0e2616786b4870f1a4c7de43298af6119216fc48d07dd0b5e14c8ba100ae174430184551a210a665d080570652160405182990bfe1bac1c4429b9292002c95582db05350a665d083291dba0874015805720aa17e431e80a30b020154104808b012611942208e110c1e3bf495780db09164ad496982f50d8a1ce416b8f15053234549fc920b113e099c3fb8c931d5e320216bc2df01b6036419f82f504120b5c42742df9c4604d47e342d7810e0c1c06d80d9067e11c431e83870326052c09e8eeb235e485c820908f245a22f416f82d71f990e1e1048d470126066c941815b0dde1bdc70f8ff9249e0b6c1448b1f070e2c3a7fccbb516f2466c5e24e1f8126387a7a2d12702310e2636e86e308ca0e247a280db1ff13f362728e8e9f8f145c2898e229dbb015c73fd2e10c0525463788950865300ac5d0805720aa022c049872b0ba2180c2ff820900aa18f468884411c221604227821d252a1adc34482631a3a09dc6af80d301ae4b4c94c85a7109e0a64920926b193d0a6618393f92416227c44e87dd0ff21fdc93d8d15065e0a64398832902b6449c77581190932267c2a8cbe7215e4c1a194c32f0db60ca436b855117cd34565c78e7f1725213e183863d1a8e213c0e381930296449c2898e231a2a48b490b920f1dba0ffc94e4d15a7f222a44068e4d1a2a4064a0c8afc9c9b0cb41a5484f81264a0c0cd86ef02b61bdc7268fc718ba2e2c6268b1f0666352416d884f0fbe0a527e3c32d25123ab495887ff254a21445a48eaf16b139369fc889f0ff23ab468a833327f222a440690d515fa2c5c8cd8b149a2b2e0c73f8b7e9a2317446f7868d03f24ba2015c057005615ec22547fd865a4f8a36dc32f27c5112e2288464870f1c1419693e30ffa20043fc87df10f2232440387450696112c1c38fcc88973444664438784ce0a62015c0371742015c2e986030bfe00ac82a83870a2e388c259858101460f4c13e84651c22112c80d850b0a261b6c44592950d6e1af419d8e2301160b4409b80dc87a7174c01b845323210e1e6a38ba1006a015c2e985ff006e180c82a8fc70b02028c8ca827d0c7a0dbc015808b0bc211942208e1108960e1c19d83d3203634547268f15973649046509025193d393690593f9113e1fe4758819b1c9a056c6c493e3065e45721e9c58108ca3844051863d1a8e022c80d83d31a2b44a42a08d15252a1adc0ec80dd11160b421e9c2091a8e066c0ad928103723c546a380930a2a1bdc70f83d32562493c16d8b4916b2466c93343d3a1b248448d892291dbe03bc20883d29c3f4fe47588d89113e22a43fc880d1c3e1cd42d7834a9c3f1bc48f08333249e387c86a869305120c9c58e51e18de24b1419693e3064e387c3378b76a32b1af417a873f01ae1e3468a9281220d44a60ec80dd2646222c94a86b705a1406e2d383c9036e066a7e3c0570b02114c2324f158a820542726c58917cd34462da920d1db60ffc90a4ba1974231d63758de69743015c667479da3c2406c66c46bb8676222c38882d101ba167c151c1730ac10816308879c81f32fc42938bfc80af0edc22f82a3050208142e786571f22015c1c6808b074e160410e924b032e1aec71180f901a2035486f89e51ea2002c4f385a90dbe1a4c8ca849b244a44a471a40f981f2022c02b820505460a041d385810d76173c7c8821d0146195c94c92d317421b7c84e8c75282e1b0a63ac5810d621abc9474ba1860e47dc0c9813d02311aee2e786571f2238cc387929925a612d43778739251a1b1a2fdd2d3060d0a8e10285cf1f22195c1d382a30b024a34a0386bb01b60afc2fd42a3854625241028f910116195c10e83a700ae028c36186c70d621abc39e928e8bf73f1c8fc83ec81f30edc07c42a3840a08847c840f9840a173c32b8f910a821c3c2fd82a301f20bd435882bf0c6517ee10285410e1e173c32b8e331f22015c045821d06761b0c3b086b126de18dc1bc84f1079f4b4c377420597420a040458057040a4b942fd821d076e117c92581971a2208246a380931e2a0b4c07c82f501a6036c1d392d300720fbc3d1829b1c4612d409a8e4d02310a6e8ca829b1bb60f3a14dd195113e22a43ee880d05361a4c1a48c749e2b2e84140820525ca17ec10e83b708be492c0cb8d111a8e1b0c34c83a71fba1e8c78a922317fa32b466488ed1881488e37c874311864fd49fc90e38a4e438a78acf15232b0cbc1998c249a23145c045805717420a0410292e5043a17ec104838d0126117c2a0924b032e) (ReplayFast.packedGroup 6 0xf40394177837a05da7a1c087010a3d0a706c2b5266238320f5c1eb04711e0640c8780a197162455c50c9a196432293bc1ff058a4dba935ccdb0a4e340a92dc48707022eda2ddc48508f216ea18ac05f00c20c52927c63f0c29493622a88b493630b3412245858b0a26c2913c473092d458638691609aff14846bf5225a21e3c327fec31d0e923ff22ecc5d907d218da911c53b09a522164428744a4231cb42bd8e8aa41f0cd41a5520d88b2157a905c33110fd42162e3886710f242142f7436b85de1d341b5419185f215cc19881910f5a4f24192511980b227a280fd2eb0a9920a628e901f1bb509b63829119260d06c60d88176813b0ddc23d8063011206ac0e2943110524eb49de844304da058c04e423d81e6125a0b8c05d047903a601f8107030603a40b5817100e548260d784dd0e3141de23a84df20ed47de23d837707ad081e13d8277040e1a1a7cac03f1f290d6e1ad873ea3c30dc41fd84c3073147162e886888e3f15dc38f51b18ee201ca8d7c70322324fba8d4c821257a04ba8cad10f1c9946462c689c4a24f15c489391b6a2e701ac0338977119a25ba519c2f91465129608284a509d545762208686a27b002c4f351298afe412a085c10b020a131a893c38d086d446e1ff923c942f16342c48a16a1ff16344f350e1876236d286fc52b02f64c5a830c5710a4e418285dc2f70f75422e17c83109bf31a4443193411bf2421673d820904c60a9a820c06b00ca392a80fc89f203716648db500f8d323622148c3b105213f5e26c809b0a3228427e6c1c30685063e19a818e9f8f15ac8424e0d856a38327a8c57b20353a3e05692268cf31a4433c4e7b8d2244f2737c57d23892b162b88ac49cb31d247374a1b8d22286a3dfc0e30f7d38762bd8fcc899f15dc267475d80be1d726ddc1a521151d5604287549b5b017c72c48b38c2222cc0254d41834e1c6269bc411008601ca3e3c7c70ee201c40038238912b387420292bd112a00540028fd69a3702147474d1380a24c32685c6f3203d2e862dd8a230e8927461f385370879211609c8301060d1e9610485f48f2336ec38b42c38586407238ac1d30ae616f237bc8450d7d11b6045809108d91a3e04680910ac90c863578f8883bf03140ef8ba082ff15b48074171a6be1db2023c6f721c100ae0158d3702e208847c882ab055a347417889d1077601fc11082ad0b020c8417482ab1f220a0441d8e7b1ea21a3c01987150d7a1ae470880d908e2113424492952502375c68d8d0b1a8236b43d28d130f2206b4023817e9f43375c0da81bb0339086e2ea821b0c013d4677b827e9e8b06c49404f038b124a426f7c1b503310c8639585d10641274615582ad0c060ba42ea85d104fd20ee15582ad05d209fa39cc2250bf5076641d8eae82e316040b8851713a241547c8865700b2076410e84d1017e1b7c86f927083b3274482a8f910b9e195c0b885170b0200ac711870f1c660e9c0d080bf03b2406c94c41d9a4aa07640cf81170e7127460b885170b0237bc6fd89d11eaa002c29089e69bdf05c42c08d37005637bc0b885811a6e00ac75e90e327f222a44068f029bdf3af49648333033e0684870815b038e1c147f58807101220143fc87f324f64f8c2858f0d0b061a647a28fc71c2237bc9344f45824e04f485d4f038342071c726884e9c2b099c14b4d1184c6056c19345f985060d220b8c1711a6e160401581a10bf227462c080bf13a21ecc0158d110341274626a86e913a134461de9287043a17ec0a5925693a31ecc26a8603095e4a623d9c3a9095a13522fcc1c7137e25247aa800b0666394c4b743d38d521a2214cc6d10e890a4e38787b282e31604015846f052605c47aa8d370b0200ac1e9846b0532387c82043d387760e9c2c0802b0bfa11ac048927e852705c47aa858100560f4c149846e87a717447c886570d5234443448d451ff10a4e2c0802b07a611ac1dd872b0ba200ac04892d31e064b0c3009299033e0f2408b810f0a1a491a0b8c02b0b023d140b882931a6e376c454880d0bf20a6423543879f421b0a14cd04920810a4e0158581070e0a4c2fe846c85270e1c32b863d02e23d1469b802b06121bb417f827d06763ac42c19225053238548be8f67052643fa1c3c58100560e1c2fe846e870f110469b863d0e36227c9a087f90cae05c418486eb05fe0c043018e3b13d23d444a4838713a12e86940819c93d302445d041718ba23d142c0802b1bb6227c2cc911b0c02344404889e9089e009c361819f0d5a05c498980dc93d317442ff838d0c0202441bd845513d24a6288dcddb113e16642c0872b0e7e174401586b70d1237bc047846f1c760d7c22a838d0bfa27a493f4f039e060c1a14cc71b113a49ec758858917820a6481751178ae22e3a86cc5710b8127a64f2800b017a27a286bc58311e53d162c08d3700563d1470f90250e2a11aa857c0c1019a0bd238ac71520834104847c5d3074e17fa820c0910c1e406c94c8deaa04b030c06982f4a03705d40cf47158d7a1cfc38a83a708dd3fe631a91f91a413f360ba92089f7b47e486b4e1f81b6387a7a2c5811a6e00ac2e88f1525c6068278ac2bd05861a2277ec72b25293bae15e82769dbb08c46484ecf80b217fa06bc0d726a1387e06482f49b0301246c04d37805634dc0f081a09bbb07e413e4d3783c215ec3a6802b25ea))) (q (ReplayFast.packedGroup 6 0xf4c199892f112e4f2443688ab1211235604786910d2a257c1e989589157024404582671cf649bc34c89871fbe1cf423544678002248c326864b1222119c045808f05520b4c49388ab22fe2352493c92300021934047878707a624bc3488909065a1bc494d49238d6a0004378808b011e023449187870ca20f4c4f78a3f0516273c4c186ff124e15a40cf88d4924f26b417c832d2126254c04e82d325360d2495a913b0ce60a6c40349199dd2252a455c569017e22aa35ac0010d6a246248ec5270a4227fa48cc919145e00744f5865112392466000864d123923ee24d851d098d23d682c88fe91cf49cc973926e88cf00048538466846708cc7d948d5812239bc455c5730ae2239a426c92f2692248a236c57d076e11b2416c08b011e0aaa3fac00113de19344884787a2de0002233c9cf0c9a2432000c467000119d62998d5688cf15f4674401d8122022c1d684688003000406780cb01220234233872b0f0e033c018802d003a00bc33a8ee30dba175c8318bb711c6235233ac091011e1ba4346446788ce19d435ac579220919d652780cf019628dc2d38a150b121bd4048808d214623ec35a89bb02c60cc4852867510991ad647d808f011a41e40b189ba88cf00040678031005a0074017863d08ce418c5db8631863a4582233c001019e00c431e870b0c620fb429c84668c6314fc385863d08cf0c7439344178de6358a135c6e10dd618c204ec08b011e0aa2012c63d0816105a000c001013a0c7401280cb019e030406688f505160244016808d0c7a09a43a487230e1a119c3fa81390b561ad41358253229a40848a39069228a454430488aa84d7032c06785ab019a0d0448e8e89123109a6385892683e7094c12d825921e902764dd8001126e094c04e8a4f105a017406780cd0196009406080910116023c04688f511c60c648a38f5f20d24514899902101c200f423d837704d609a40f9482d926e0274527800104a6017406780cd01960094060809101160204047808d11ea26ec4718339226a41ac7b091552046454c135826901c200f40d5810908f625c21b1c0cd01960cfa18fc5730662074c6d2409d811e4d24520864307a62932000c09d063e4164000431f819a030414582f4813b28ac00093490122022c047808d063e0d8c52788e313763b5c7308eab1c363b6475a8e4904d2099c13580e501390d8e0009349019e033431e83630d6a1d243604363819a173c385863711a2390a18fc31f1376264449b80250196033c06080cd11ea4d24527808f0c7a0d8c5268231226a099c82c896486c7030401280cb019e03341b1400180020c7c5208d0f149a033c06680cb004a030431e836391ea18d434c83628e531b84416436393221c1406680cb011602341a189bb0516278c8f181c703323eb447d431f8182007431e874900fe14fc18e8728830b3c7c2f58f2a800324a418f8e970c1a00040c28a47019a032c1a18e9a830b0244047868a8003261c38280cd005e090403180cf019602440458081011e023434c86b50cda000423d8343051627544d98f0d065a478c70d8e611d5623240c281a501c60adc0f7880d28620d8c86a878a9d2f0334017824101960d0c74b4ee38122023c3464e9b819a033c047866d0d6a3a6c75586771dc53a6e0488ed8925324a4515c0cd01960d0a494c31f11c6181c048808d1db239844948e4911563b7a494c091019e1d84065808d0f0d22ae0d5810909ca46a4455431f863e28ac31e870b078d0c7e31e89291de63a6c3218641019a032c4888ed7063e0d0274dc0cd005e248c1208e9b0462260a779ca411a1f190c49b4a2b9a1e033c0658091011a28ac3c3c7871ccb15e42d34a2b811a39940488ef91de6163451b8a2b0962159a494c0cf019618f45268929063a1c9c38685a9144a163477c4929925228f4327853f13e9457e37083049beb1264369915f240935562be83b71aaa37d254bc5730ae22a5a9aac035096e22d645a81770abd4d462b98aa6a0bb417450d52ed8c964bb29a6c57115954d2e2b98571158d41962b99064a693023c0488196a3c7478c7265343866e15cc43f533f8b0637b299ec105035e04ba99dc55b254d4cde1aa8d4ca66b3684173416d82da47da998c76b00e101de0b68076a65f03b469b512f8d2244ba996c6ff0f21026e04d8a28a65738ac65342c385861afa994c6b10d81478602691e0a6470fac2894e0d81e6383298fc705066242c298ec5d70d11184e3838612a61f26c444c86c09f530cb4937834904c63ea2986c0a105594c2e2798d209c2b0cbc70a53098c764c1698d9370a50f0ccc1a4513f85fe0c12890c2211c850b0e24882c2a21b1bfc87ec64721fa44849fc50fd8462422a748cb97193a099c6174639a1fa18e474850fda1fa093c125910ca1fb43f412a913e85c74a1c12a82e2a3eb1cb48fa52f18b1238f241cc49b0e064fbc2c6851910714bb67f0852920b94bae17c832287a7175c1e952e5801203b403a8775106a11e411e52d78d521e9a962d1d30c1a450269ac4831a694b0e164827ea56b4fc493752b18afa135a952cf0d221e3faa7dfc6f50aea21fa7d9cf331f6606147df48f591ea0372943c041250d4a7612d8078a52f01040395291a6be05aa947c109025d4a3684682769de73be42a48ef2a51342346af42e39b420b8a30cc6190ddd4a1e12a8070a507) (q (ReplayFast.packedGroup 6 0x188c120417188ee05c2280c1b51e510f3e42f800726610c5e035800101ba0b043cf8f2485cb0aec129848d090e3cd47988f2f083a03b42c9878480ef00cc00081bf1a4a0b2c101820103ee1b6478f82a508e2010412c84d900ee3cb4280850880ef1824205807707b50b1678c84e51e6a0b2c7e642bf891e2eda03ac2b91e720ac47928075147d0a960df8138850728bc79441fda4ee3c8a0f6c47306e611120f5c42b1e6d00c616784e7091e00c406e40cd9e3206bc79a81ab1e36181c79482c11e4a0b3c79c870f01b6034c0668d250a220fa40f587cb1e5e19dc3e18f1f03fa00e408a88b10f3e3cda0f5c0d3019a34942eb83ce830b181c79982af00a601647098f1f01da106c94b876b26c2061479182c51e42092c0f541859e3e181c13181ed1e420afc79282a5050609545764075810e18b479680630c3a3cdc06f80c9018a031c06080751c2603ec4fa8f311e3a3c9423a82b10506095c4f993ba80eb18b4796861d1e6e037c020840b04b201d43b58773030a1fac79282b105060b920c2cf31030a11d423c8f2d0c5a3ce20c2c0ff1e3a3cc406f80c9018a010430380871a4a0614796831709b222b415c8f390c4a18ac4f58f1909ca343a4f5c13902223a82456c05d115a217c78c81a513d5061607f8f1d1e62037c064804100ba021c31686231e723cdc15c841d115a217c4ca8f19035228ac30382090ed61dcc9b0887703da3c843118f3704b2107432985b9030a226c79941ed83da0adc1258238947f03f470980ff1e3a3cc40638a3f1e42291c5208240948f03f47098f3101fe3c7451f8f21018e34747968a470481347607f8f1d01fa384c79880df0192031444a84e509b2343e2d48f34948f03f47098f3101fe3c7451f8f210402080c01b80c91a4a2edc27889ee94833494239847508ee3cbc7968f350a06496a51fc087056e092c456847708f23c9c7948f351e7228be1a98d4c85c70ac41418d9705c526b626c84e5135926ce0d781a91e323c7409d89b31c2528ae2828f34942b4c9478f49ff9e4e051c78e814d13f327bc79849f580ca03f406e413d827a3c9a1bec37d1f0d27ce0d38f19028627be2dc8f3290eb100443a49b38b1e018c79280f304aa010403a876b103626cc79082b3104e3ce4248848b1e6a3cbc81f91f7035e06b426c8f1913d73db478d49b38b1e3c940798255008201d43b987eb0ed6206c4d98607139e3ce4248848b1e6a3cbc8fb84e509b63c644eac13f1e65273e792825501e60ad468e82e505063c8a4d9cd4b1e5e122c0d18f38935b04e478c499581da01d22c7c4050802384c0a48f3287eb0b2c79441a3880a120c4478d4b07b60fd4797858f03463cd23edc2b90fb5109621286b49323021c76049879e46260e7a98f1a92e3051c793496d9e62257e4138e131e4e05340a38f33116716e478e48759e6620be0a68f26904f03cc15d824f080a34d23e1c24905061f0a3f6c0f31e611f2e2ad92cc8f1711e4798427b8c16094415981e9010e003c7918dcd04720b1c14087cb04f6222433686a683d30acc030878b277607a40f782811abe3c8a3cfc6990f330b4c31e86c28f0b02242398d58899b3ca46b78f2686b70b3c794433f86b60cfa0d1c489012201a40d183c91e3606940d58f291e3a3c6416580dd03ca1e121fac011056a03cc23a80631a7d005e00b825104ae3c8411ecf1f264a3ca200bc609080611d400b83d9274208f200bc40308ea005c11ec8330479005e1b88f2b002e002415a80f30f320b941408609080611d49e793d310ea01d411c86531c263c842f080530f123c7c1418f23099a19b41fa8827105e08f23ccc40308ea1fb441a823c8a0f05040a28e1308123cca27fc95f034a06a478d8f351e523db40a0814509b214147098f331e5a102427f93a1279e1e7a27fcf6d09fe141c69287e70f324c1479047999eda141445c8f231e5a050470981451e66102426c87991e7235341a283531e4a093c17347999166366c00487989167120c0f788b3049e3c949b58f2892bf04f478e495982823c9a4a9c42309cd028605081a09297149c5b644f99f1a3fdc4a544f189f213c4377450389fa140c98d494b8b8a493a284c5090ddd04de09b8154854715ec151492f8b021192494c0ed1b5e489a493c3711ee90c861f28320924733cc3268b4e9233503424b4169866a15cc0b4490d98ca36b4484c01507ad240e9038ed291ff385c8818e8091eb23d485582531ce123d612c824d1ce523562b8857314b518e62d3910501b907ce31c88f503e6235431c88f503e63a1a47ac63904ae09641268e9291ab094474246c18d5a1b02455c335065a2a52436c333066a29ba426c9f301791fd620283f91ddd1e1e07e86b580a601fa2a2c40f2485119e29c85a0800323541458467132a0ccc00086b50de245c448482db0ad64a6a233c28b11aa000423393490d6a15144ed856b0f0d151614588d50002119c3fa93490d6a1bc42a2865105b615ac436832f0d261cdc3f08e151f8622aa2a2c32f0bc203340658091011e0234426869304ce0cfc8c790730a8a15249d948d588ce23d400086510fea119c4559059123122ae00e89f490db00744fc47f58002191c2338645003a24423c3c9950de2240c4b6446788ce0004491864d05162432233c6b50002248c325856b0c7e119c46a864d0de2023c3c387f511fe) (ReplayFast.packedGroup 6 0x1a40f482d30a0201dc79b800101ba04a408b8f2d002e05c412041299e6e07a416981291e5a18b436141298c0e27fc709841d03d21fb400b8f3909163cbc6a588250eea4a7203bc1e913fe384c03b8f2d03d6181c30e8f39056a068c0948255047904a63f689ff1c2604a401d8009008601044478f2b1e3e208c2fe81f70fd61fa411341a393fe384c3b5881b034507ae03b8f2d03d20b4c4ff8e130a0241f478f804104aa04a43b987eb139e09040b88a2680ef188c03b40b9817206bc78c41e993e63c920d6c2bd053904a62028994816f11d41fc8da280fb3cb479082b300c61894238800f0a02257c79c848b09223cbc79a808906ee080409481a9035e3c7478c8971016e384c03e91f682e30b4c79c848b1e5e124479a820106ee0224031862508e2003c28081f703fe3c7c79182b1136604a69d193a1135a0f5a08bcf250fda123c2438f391e5e09040fb81ff1e3e3c8c12b826480ef01dc2844113849e1fb46c7406d9e56010c20d8517049e01b44948f2f022610fc70841138ee61fac12782b30fda1404243925b0f723cac2d88f350a0a3c6479482e7068a0d04021876b26c21db420d824f05661fb402e82c7059e3c8c79c80870f4211e442f92e50252382a087c5d10c0502ee1bc8952816f136c4ea407d904a1dd403c404b8ab616aa013c4892675003e794800f0a020d0a007c10f01763c840078f2d009622b40078f2d01763c84013804b92da3c92013cf2713d63ca2007c07d1c2606b4303804b1e3205c401a8027005a349405d8f211e523c9c00780b3035e069c0d58f351e3a3c6c2468355022a045c7a98d7b1e463c940f7824f04724d843b5807907ee0fb445884f3083e3cda007c0bb1e423c9c794807d1c2602dc0d6860702e21404089800f0fae3c92007c1710fda02dc0d6860700fa384c12789911e463ca40f4800f010a0d144c1400f8fda07a4173800f1d461f9a089c2c1058e3c9479187ed049e264205dc03307ea4dba03ecf290176012c78c89711e3a069c05b81ad004e00b428083e5085601f47988f3701ba189416782c105963ce4792827b1e4102ee0258035003e1f0c03f80c907da4b0425a882f0a1d02de79480b71c2611c4013802d0a0202ec06e82cf03d502ee03e87c31e6211dc79a40b7816e11c40d6802d0066140408980c701763cdc12d82531e4a36547904113a6de3c841298f370177186c0f540b7822602dc05d8471035a181c0258f1902e2040c01a807907ee0fb426c812f257a1f1c790862d03d71e2c79c411380da11c40d6876b26c23cc423c8477099a3ce479a81130c363c8479b825303d63ca47938a2f020107ae0d68607004e140475f8f291f2e3c8a0d6cf31006a06b41f783f700963c64013802d0c4a080c70981eb0176069c78e8f291af63c9412884231e563e8c69b429f8c4a125a128ce130c4a0fdc79b8fa3253907ae01a81ad176e012c1018e130c4a0fbc1fb84d91e32040c09781eb257a11e43b88f39022634dc03c8f211e56094c4a98f36840700d40d68bb704063cd427988b31e65080e312804b1e3206bc23b8a4703d700d40d683ef07ee2edc26c804b1e3205c4081812f18ca4af400191b0835b012c78c8171020611c424684871e6a3cbc79881af011218946328f310c4a012c78c805f08e2123479a81af02e2121c797808910be1dac01a84d909ba0fc4799842108523cac69b8e12822700cc23c8d671e71012e176804b021f0d6c79c404b85da012c4568f248097044c08880331a4a012c790810f1e5a080c121410f80963c843f689591c26120c0198111022607ac793810f1e3606b404281710066090c30385070eb107ae692825b1e6e090c310861880970bb4063801f0096093c4b682511c263cb414f8f3680971fb40d682ed01b605c401a84f11e6a12140258e1312da3cb41e786070c1607ac1f743cf8fda264479182c71e51012e0d68061021e3c6c0428171125a4d1427f8f2d079e012a27fc1ad00c2043c78d808502e24e8c9e782ed01b613fa20fc41f1e6513fe01a813500f20fdc1f644f18f1601843f681ad05da043c78d8085022604440b88035125a4d1479480db018e0b1c79181ef009613c479641ad85da036c063810f1e36044c0888035004e00b40d681a51e6a3c747948dc112e235ec1658f391c263c9479084f11e5a209c79844f18a02349418b85051e6e4ae45db42ed8a020d0c79442e58a0209441298f2513ea384a15fc60f0af21582101c6270c5e1bba0b8c171055e00cc9b74201880a21d470941719e420acc7928501005a0abc0b88f29004e037415b8f230066357c1768dd682e33c8479882b31e4a3ca415d8f39055e124479a877d147d02e605c84fe80ef01dc69285031e6a080410184f113f101de01b8bb724b60afc1f880c9091a3cbc79c8f3501120b947908a2b03fe3c8c15c81f71e3e3cd43128f371482384c12c804102e206bc78c80771e5129065208f3485cb123479a8a2b1e6e0b94523ce13148325c451fc5b51e390b9630582e49457109c4fcc5b11e6527ce2808f271a2e3ca24f5c5010fad22ce4b888b2915b0b0479447cb9b5a0f5a3e1c7cb07021f0a3e5c48d12e23c741f684f313f1140679885011e3a3ca40e185b51e69189607680f10c491f0e1bc84688b2b0fe42ca479f865a4ad23c2d08d04fd05c620e81708c4b3c744b88e128a13)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf04873442385f2224a20fc4b11bd90fd636a831087e711d424b43ef8a3239e2024c04907321e0404c43cf8b861b347008688877b01d4374924c86b74b2c6ed8ddf115216bc4068e4c86ab14e484443538a423b520e0c1c10b510cfe0ae868c862f1d346f4410f8d2247ea021c5d100ea043c4da81f900aa0a8402142ed8e96274a172c61d13610b8e1d6860485974c5446087f90fee46fc19242c5858a29b41968a6a858b0ccc1978a9285770cdc1988b8a856701ac96c429f88de15e43078468853b1994300412589860492065c47d1f5d030606080cb03cd0a0e33d90c5064509ee6e28cce82e308840b88e7e84e312e425b929884cb14dc3bc4259806e09dc13e82c906bd09562938d9e84a3177c03a424984a2092473a824b2169092612a82491ce509468568e71049e42aa122c033003e089a11ec33121a108e63a682ef0d8d080e356843084031cf423741ff87ce434a0fec335065a2a6a0f5c575157107a60488489202d078e2c68ce6834706f42d1419585de0d9a03ec06900f9061615b899082f314cc6fd417187520ef493f41658602379a09ec3ab256104a634c91c482431e4c090411786261374983411384ce0be4197832282031b6c0ad8df31bbd03fe34c8fd50691033637086df240a0286184838d0f4901e61998d0a80eb1154346406d843e0c22021c0af018e4b5413c40418ae64d3200bc57121b9003e167902680131cf40d04007837637ba002c44f0f4d000e0028f2100da3c640018017000e0bf478f807503f9001e4ff84cd000d001679384cd1e3a000c79482bb1e723cc41598f250b6a28bc79a4003802e000c00287d308ee11e479a8f391e4e4cdc794400593fe0014003c101002d0016001878b1e623ce423b8f3505063c9a001cf2900063c84002806d1e32005c06f80c713fe384c12293251e3e095412c8f251e6e03fc3118f311e3a3cb41628894800b01b478c8009022e005c004806d1e3206ac78d8f2900063c8400380051e4a037c06389ff1c26003c28080411e460b8c50a4041a06e078c7a940099e52000c7908007002e037c4ff8e1300ba4dd4020823c800f005c063800f0a0234940438089010a3c8c7978f1b03fe40dc6af92810aae0cfc05040038012005c06f80431e4a03341a293350012005c06f89ff1c2601c403c8003000d03360218f2500123ca40368f19002e27fc7098113000e06bc0d38f351e3a1f4c03c8775106a033479688271a9a3ce2066c01700da3c640d38f1d0fa60a7c00b806d1e32069c78e87d3035e3cd44ff8e130822106c0668f2a80f3005c0368f19034e3c743e981af1e6a037c4ff8e131a6e01e4795858f08363cb4066ca211e65001e0218f25001201b478c801701be03244ff8e1300ba217c9d193751c721dac9e9800709b201e411c83f7079a181c1f98f2c808700247948f2706a6044c002c06d1e32005c07f8f1d034e3cc406f80c913fe384c02e885f26ea1dac002804300f224ac6328f2b080a3ccc26c889b1e590026794806d1e32005c06f80c9018e03044ff8e1300ba093c172824b1e4a3cdc78f8f2701fe0d4c7988f1d034e044c42f93a30ed64e8469b80cd1e560024002875d18ca08c426c888f1e5a0de46e34113810e02144c340cd802e037c06489ff1c2634dc0398f2b083610142fe80591e663cb46b88533113502e6063936e80fb07dc1be406d802e01b407f8f1d1e623c9c0a289ee80ef14842938c7880db3c944ff801705a604f4080401783d21fb403e8f2d0172044c00b848d00ee3cd200bc07d1e5a27fc70981e9002e3c841278f290a0201ac7cb8f2300da03343b593611d7e181c92d8d4f08d103360368f3100fa3cb44ff8e1303d2005c790824f0fda04a403c8f2b07ee0de41f6406d9e6201f4796806b13fe384c0f480171e42093c3f685011e523e5c791806d0c0e3afc9b0876b019a13ec4958f32819b27fc70981e9002e3c841278f310a0201f4796806b1e523e5c791806d0c0e3afc9b0876b02523cac1f381131e3206ac0d78f1b1e6a023427e84f301ba0614066406d9e52044c798807d1e5a01ac4ff8e1303d2005c790824f0fda14040b28f19035606bc78d8f35011a13cc6e08f331e72106c18b80791e6e1ee403641659e6201f479684fb0a0a3ccc2d88f348227044c791807d1e5a01ac28081651f2e3ca20b2c9ff1c2601740f487ed002e3c84159807d1e5a121c797824f091a3cd481f87e305ce0d1406d850102c9044e79880b900fa3cb40f480171e420acc4ff8e13049e1fb402e8501010e26449d18607279e04a4795837902263f741f78f3901b638341a2816586723ca2089c9ff1c2607a400b8f2107ee044a094c0430822265208bc1a71e3902e679880b91e6a3ca403e8f2d00d611e42398f391e5e02446e040b988ee3cc203ecf31078207a400b8f21056627fc709824f0fda1404413807d080a11d479c875f0c1a3cdc08b8f23011e0b2406e80671e3204a446580b8822f005c79089ff1c2607a412782b308ea1fb4202875f0c1a3cdc30388271e720f0403e81ef1e520b3c08b81291e321b6404680911e363cbc1bb8389022619b43ea882b04e205942244129801e140469281ab035e069c78d8f351e3a1adc39f81950aaa05e208bc0171e42021c23a89ff1c2610140f482b3049e1fb405cc05d27b1005e1fa80171e6101de05c8f26802f) (ReplayFast.packedGroup 6 0xa861588ecc82fb3f8c01f804d1d9a47941ac839f00fd00660308281020e02140928f770542461c0f78e0b00321db434f8d2b023e3b340be82b18276433a092c1070312361a08ac30701ea475c37086ed06163f8c05984a7210e041c6f083c325123ddc8c38045031203941438d8681eb3f8c81c81150896469c18583c305020a8420a918723fa03d476680eb0562475c99291491a56093c8ce411586163f8c7bb8045024a40e408280b3022a0a0418383010362421c0c4844b234e03946c3444b8896049208ac125022a469c225d35923ad045608a81f91abe475a08acf771fc6049405991870896062484381b1022a0c1a225c28701ca3f8c0229039020a361a1e1c0b300aa0d6405741259fc640e4867830b024a3ddc20a91fd01ea053a092c105008a0f0a059d1d701660c1c180830b024a112c19d4125833206842bd8d14816702cc092444b9bc237240f0874d06d90d6606380c50686475a07acd4701ea022c0a490cf02fa0d649008065020a10bc21491e523d2013408f878f10364de43bc8217240647fc6e091d682fb019402a808b0302060c84383070bf6351c0be839f089510560828055011610540328d4707ee17ec1b7839f23ca013444684c322ee1e5a20ac517024e0552059c0fb00ca3f8c0c0830b060e04ec81c8149020a47f420a8f7714460114140811f0f1e1e4c9bc877b2412025c8ff80b301ca1c648d384df23d222ec246920123ae00046bd4415829247f409d9039020a017c07d86a107ee0c040fd805100ca022c0c98039210e0dbc04284150542461c3a791e522320acc8f991e909be47dc95f87808e9f0214026888d0f1e1d3c51581ef229110560328051011600e41b78227076a3ba412c91e50486461c026888d229207bc3b741259d9a22fc7f1803f060e0c0418581fb0302019c4718a151eda064c09f84d91eee47f420a87e30ed61db440d9347024a479488c80590566289c8f948bf9fc63b3401f830b030240e408281e1023e1a7c3b88a2b229234ac8eb88bf234d28ae99291d6942b238c0338fe3210e041c042803f00ba0c1c180830b03f6060408f878f142a03840758f77234e015417e9005007245248c3836f221128567f1803f0302421c083811f0d3e1dc44718307061601cc20a91fd027e346220ac415142a01648f24a27a3ee47a2511c30706020c2c5138a2303f61bac046805100ca089c1da8db49447289c7bb8307061607ec37086ed1fc606640cf813b0e7a40e40288181044e078451191a725c619947f74a279eee0c1c37086ed061606047f18a2b144e066409d903894573ddc7f1818106160c1c37686e1144e40e409d907f0371289e68f91a71447041407280451bc2047c3c9877b012e0a1c8c3928923ad2856204841523d20acc8f24223961e149c581421b8cca088c10d83b489b7136c26e903c8c671b843758632842b11ac10a846493ff467c5e586931a0927e629d813c93e71a6471449ef8e0216243a2444988920d2a4f5c263064d1eae3d5921e93ab1bcc89749d38ff21fdc19286d72509273e0de935293671aa47ef49b18a4e3a724d6c0fb0d4105a607682e102d1265629b815093231bec3238716930f2af43238a58930716246ef42cb8b120b2a2c3c2f924e6394c7db889f115204143fc880d24de4f8c1a48087056236142c3835c92e31fe43f9851b0621214e42988511002231c14c4223844617fa4b6c2730d152566348861892a725644a9495f84c60f4a4acc64d0ca231c24a9d06f1651088e6e282230c09250e2ba8163093a407c9f1492d80d610f44df42cb82c615bc165492b8ae63eaa14cc2990f8513e637d84f8925315cc551492783a6483a459c1d31c991436258850c916315c49a848ad8cde09ba44ac1d323c5168e2d18dda8d9b1b34983450d8a1a157a447c5831f351a1634286ee8a1b12c447984a70a191446370851090eb1b8437386ed0f09146e9f183230f024d3c75f411182220a920bec11502f9033e29d853307da033c376806b1eae4b4a281c7010a0513a628d84e884cb1c3c13240e9834a03a2190c65f064120be2b8901490571c0c7fd47f588061fd2412c45126a9208e3498e148fdb15cc6c647e98e9a47d22cac4750b291f9e2be91c08fc7038494145d98e1e17623ebc0831e8506e60dc933889831a4426047d380ca344a109c6f50425142e98a850a8f8f1cd474647c3865a0c92225c57908951ee62b690e48f4b1d2497e47a18c962d6a3c5c58d195d068e2ad81a28f0306ac947477d8ab64aba3bcc3fd124d1d7e8b691e88ebb0eb423247598a961104497416983a605a23a8c58d17411b6e2c685568db316349f786cd94461c522e6c64f0e120f342e282310c290e6e2e285cd073519ee33286c68cc318fc34a8d9e82f705ec76a462f8e163b0c8698e43059a23422d2c6610b4918b617c91ae8c4f1d442234625895644a2274c57109d1155e0e985568c470bdc44946218e06505488787448c3b1c3c30dc3e71e2d18663788e368c27171430945a3a80239322c7c649046245a22abd307221e483a2aac661212d142639684ab208a0a120cac74d0329141e34886951731140e2e489428547167c15145018de61bd465344ff8bae176c13f44fd8ba200ac278c3ad1b690b0e16186c6899b021c9eb44978b9e414a247c6630c01120e2b48e8a88934c0c1884431824e)) (q (ReplayFast.packedGroup 6 0x4bcc2b88169041201ac03383c91e0e02b40e38dbd050e126c2c188cd143910de29b93ef14390f2609886ff0a4e4bcc44f88630ae201ac0328f07015a052c21b8dbd071a0f1636985f082a302b4156412b82d204ac1a9800d0a6a24cc16d83c482570d4c00681690a6a01ac03381c712660b6c4b0858124a202b40cf83c9119a0fbc514400d86a605a40c081cd0016035406980d100d2019c032805b094a24cc2c584d90e121c1c0a885170ae20d042d493ef10721d442c68a0707de3b7c461812b01e2456401f8843045a0032383c1c707dd162e1a981cd02d2129429a806b00ce28a4466858322760cb44db44a58a6a1bfc25281c70a4e4bcc454880d069d129637f853500ce01940a885170a6e4bcc454880d069214d419987070dfe145c979811f94962272006c0730ed61db49a3811f001a12942c5885e8ec714fc29b8a288e0f3c1c4a744eb8ec649ca0b4c53500d601941a981690e0e292432f843d13a2145c2754707839a05a41ea85350a2e1c1c19a885a8e0f1ecc4784169839a1c1c0b4882707aa216e29a85171ca90f5606880c300ce01940f3815082d31c1c1a981cd00ce0194499823102d24a840a841698262002c29a806b00d2019428b8537029628a40e98fb51ce642e485e811d02d20f547d3470786a623dc0e6870711a643f446d48278a6a0cd419688da8f6701ac034865f0e4718d434c81148db322a440689268b0b1aa47ce44eb91ee1b645144353863a04c20e6c5350f6613642c285170a7e14ec4c6897306a61bf42b8849b0e46227c44e88a70b32210442e91b7009a163448684eb0e2a12940e68d788b0b1614033806502a11c8e3d981310a3234f441e88a71daa1c8a3d9c58500ce01944ca89768b0b04c4005806b00ce071c0a5858512ee45cc6c584ef0b0625cc11a898d20c2149c37d8e57130a216c71993f51da11616098814b038e1614391c31d13191616035806506a6148444f88a70b3221742c2897b12ae449c4b945e58bca38d2098c1310a6a1c8c3d9882700ce01940a789fd06a622a440681c71c9a266a413c92d104d1ece1b088268e4704c4413872314220d8629d8360826314d439187b3104e034c068806b00ce01940a78155038e145c29b89b7067228a4196903323a60d2c2728130919f01ac032843c8f67149c29a8827119e238c49687b325e622a44068e4d134124b629b836091c7071c7a448cf80ce0194467849b0ae2149c76a889f0b32131c8db804d114e217426c80d10186019c032890d0b82238c997876d268e053c0f381810b96047c08281071e76064c806490d8f664182471c06b00ce019472384e51d9122064409204826304c472b48bf8aea20a2413c36100161c8c7aa896f0dfe145c979889d24f6209c29993ef13cd209e7a481c713ca1c8c7aa800b12de1bfc29a851725e622a440688a710ba034c068806900ca0d042b892a30b82290c7629141104e0d3a391c0d301a21c8c45f834111c61974005806913e2388448748e39f6222fe33487238e46019c032853f02a91c8e06980d1068201ac034800b0e924774391870b258a27c243ac69122cd1fd671486e91bd914d64df853513be35fc3fa89c48a6b14d48c882348feb14dc4df853513be1be406a80d100d6019c032892d086e3f146c5863d0cca0e342c185a7139617dc80086991c52275a3d9c6fd0dfe25da3c5c32f066229f23bcc78b05164bd418086ed0ef2381418c857d09aa016401c87b30709190632087f51a06193c66347f58c92190c6614641967a2d7c3208b628f271e4c785911b24891f862c68f5a8f170a2c97a83010dda1de4702821f0f151f2e68f9359029d09ae37586e10dce1bb431b912304d51efe97a86ed1ba90d8603283608f6f01641c247b5865e0cc453742c98d0e1a34164928c858f0b1c43a47938f6e1fd477d478f96ce0cdc53f478b8fce00e23bcc2ff25e91dbe1db857d1dfd1d5e321925e8e9f15fc26b41f78baa07dc300473b811a391234fc7e11045177e2c48cfa856348dc98340b980a207dc15880b88a8b16243c543fd87fa1512253d23f24920fe492c4011921a00443e544a3810602247a5447982c63f3a158c2b11115112e37986f519bd105693884d4856307dc32f82b08787128c63d43718e5a1bbc1b7c4b9096e00e21acc3351ae50ac617e936f059a1b0a137c1ef056e09ba150c5df04ea1a22143d0610d9e3d0212dc6f127ed08de25c811883f74aa48fc41bb83760f420bec0eb04b646743da41258e760db40f2800e822b49cc93e8f0c81eb03d4533863f14c503d6321864d15c50396708868a817302e403f40e38dba1a22059c0510709025e23c8e8280c301140728287024900667f180b301ea129c8438107010a019c185830711c607ec1808019234e501480282fd1eee461c8a48045031207bc030809701c60454766817d06de00e402c91e506e247a40df813909f63e548fe41bf837e06cc11b80d682fb041c0428d9c822b3f8c07a80b3094e421c042810706160c1c4718019234e50147bb818905fa4524802918703de018404b830103f61b8437680671bc2014468f87d302860e141b791fd076a1d3c8f240e381c6045204bc04500ce0a0410f92d306de1d5c3bd80970f7e045607082a080330c1c18580f511c602cc253908700ce3f8c8eb8115043e4c94969914906de05f400c80eb01de) (q (ReplayFast.packedGroup 6 0x4752471d0472632160c46dc15b0e3d216e65e92fb0ad6216a469c589208d233e93b8ff88eaf02b43ab48cb877a32aa0c2c2f90df204549398e53113e2274454876903521fe43f7880d090a4bac188941501de0612455ce53113e22a42428fb70ff220349f192eb06920ae4077875491471a642c187f490db0784783486b8d320352421cf65197104a609488431569217e61a832d18d5216e65e8f5d196d1ca63948ab4908715d42b78ca4907706242e548278c8e32fa3e7c56b17e91f2634a90d08f7f0dd426847b382323d5c01c44d589aa04c425784ad043e086401c42ab91560aac612477986160c1c10f86ed0fce17ea3b1c0c7253d1d5e2bf895709a212bc92a473b98760cb463847399e0e02b40e3819f02b64c62032c065184a0ccc5be430386061eda394cac10a3a2ada20ac20f116e0b6c43587cf0ead002e00584148e47002c39d437180160dc21b7c00b06dd049600581248e0f002c3bc421b8016086a161c00b05850cfe005833e82e3002c0b84271801609c213dc00b04f507a600581e88b7f002c2df469f8016471a101c00b040500c6005803086fb002c1be400f8016003a34ec00b1b8918e600586388bf7002c2fd466180163c122fcc00b13d1179600587388bc7002c92b458b80164b4a2c2c00b24fd14d60058dea876b002c1da45118016283a277c00b0d39136e005901c889b002c3e443c9801637021cdc00b25b90e0e005929881bb002c06e4039801600e21bac00b24e10d860059278867321b4552833717190ca616d882285570cb41988aa4846b082472742138706158a0f5c6fd09360be40f585e50bc617a410941eb8dfa126c6cf925d113e166421185e7236d077e24c855e83af38d436790d0839b342c5be40a38b02028c0ef415d909e31020abc44125ad04ae34a8691174d04a62b681ea81ab098c344406980d2393a068c4230bce02f2035c0ad055501a634f886a80cf193431f8b3880cb0cbc1968b8c80b7002c1b7920d007100a6005815c8037098c094400d801602b40a882e905e21604783819f0e764944227844d107600cc7a2400b801a002c9778235142e15e40eb400b80d24104006800b003600a417782271c09002e032806b00d204ac21e863d01a20fdc005800d00ce073448985270ae20c640ab805b038e23342c180d51eb507363df800c825701a4095842d01a60032095c51701a201a41fb806b00ca10e429d853700b7003418c83390c7a1bc4005805b1196244c48b88d311aa1bf424d925d113e166469e81cd009a046c48089052416108c2f38375073604ac48f40d58dfe2402069c74d0d8d0346005893281371bb42884069a556002e0348f55013601a4006806700ca002c26c854106320552005c069227a026c034800b12de003418c86ff13ca3d240e390610b060f24183409b80d2026c89e853309dd026e26c80690a42002c87f8dde80d301a429b851703ae026c1948dde813701a429b800d06321d8c06a80d301a216a44bc4069801a0c641b08069013601ac03388cd03ae03540688e64865315e450b4069801a0c64032806702ae0034034806506520d5c8ec44a58936108a098c131061110de18486ed24090f5618486ed09a1075e0eb874d0019075e0eb873e81373f5c04d43c980d6019c77643538662250a1a0c2f9045a0c4219cc00d00ce01940f0814e8493126c10941f38c8617b20e6cfd7236d06b60ad87fc82631bb426a412b924a196c48740c3866617e4937400d8262002c00680c3063a27ea061c00b001a25bc29a87130dfe04ac81281cd001a04ac812800b121e25bc37f81f30e2e227c45288630f9a0a1c4f6824905a6002c48780c3041206b492f8e4f13e20f4c4fb4249801600344b786ff0a6a243c095902503e61c5c454880d113e1fe41244287844231d430041f38c9a191c4f6912113e104ae005800d121e25bc29a80d301a201ac034806700ca006c014812b12920ccc16d828703e6089c19c864713e2390431a834113ce1a6495184db22010ce637f90290a690a1e005890f0a6a252416d83330dfe18f4814412b80160034487896f0dfe14d4389812b039b18f438b889f1152218c3fc880d039a09267d48996839b18f40058535041208844f6866b1c9e27dc1e98eb9132d04ae00580d301a201a403281f3044227b4326834123650036820800d02620c7409589f9142104ae0958209001a073437f89f91406244c3268717113e218c7278a0d0492282487e899a849301ac034858482f714840bd41698dfe096a095c535025600340b488e5066a07341a98a110dfe01a403289132542074c12482d306a220249fa88f50e2d05a629d83d5025704ac1a9800d039a01ac0348a110dfe244c184899b21fa282432f8728825714ec97c86ed061100360b481cd02561bfc00682d301a60344293830906720bdc375829d050e197c1e4891f147243f44d443c98dfe14d429392f31152203444e87ef113e1fe42b883c905b648744aa8fa9135d0f2637f853525e622a4406889f0ff22414492832d0cc23ea447e42878dfe14d4979889f0ff2002c035806900ca07cc3948905123e2494196863f27c6394c77088a31fe105a60358065003600a40b48e4b044d05a609581cd0dfe149c979889d24f601ac034822102d218f4143864d0c7e1c8c49242878c7a10dc4674169844204ac0e686ff0a4e) (ReplayFast.packedGroup 6 0x1a5444148cb9196163441348cb8b1a1e8242fc52710be49aa456c63f0c9a149c5a2450d992e191c59442c5858a1434198833716f522ae01b8023044d03d6389863f0c9a03d40e98b2a90bf191c5a14827969a191c67647a18e2618fc49142a389620a8a033c7a100ce1e844138b36840f081c345451b8a362c4a42dc69115f1213e062911c90871aa435f47e9866a2a623ead01b11811f3e29387b50c9a47323dac521167d1d3e03685be8e772c943268c868e7316a40de85648d3f29543268a9c8a37192c58c450d866a0b12270ccfd0ec1133e328864b0a522d0a266c6af07ca18d2259c1c301b911e692d843885970b6ca0a42b78ade11e211ec5750ada2b5211bc175046d08a634c92a283f735fc64340138b1a148400941ef9afe2b320b9c3351f7d057e259869e82bb15c42b98ab481f32af419b8ba481cb0e3410484368163038c5fe8c4101ca02c456080f902ae1fa465e41578662420c2c4816313a6230207cc0e319862ff462080e5195a0be407c8cbd02531d348cc40b181ca038c6618bfd18821d340948cad016247d465e40b1825232b42bf8de91992171c34882f90de61c1484185891182221443180b11bea1b9c9ff412985f203e447b8cbc81f31bcc38290830b12127446088850fee17142e38eaf198e055c66440e581c631045fe8cc318ee039456081d3065a1bcc495855726321a442c6858902b6332465b8cbd09624932072c0e318ee31041968cc30de62ff407c8cad0afe039434a8739175103962bf8c7718820cb45fe80e510b6238c0e385af033623d498340f9865a1bcc2b880e50d221a546648ba90b0202b407c8cbd08aa494207cd19b0b12056c788904681cb0cb438288e51fd2225c9da8cbd196e4f242c1890081c703e4383817300fa038c3a7815d2656388c2b982f90a2e1bfc378852702be329407287f1113e2304189831127f23e349838743024e08a431e81291951057e19882ca8253160c34c92a92646400c7de40e586621fe490593e325d61a440ad82631195038e0b986ff01f201f46ed889f113a1fe493d87ef025207ec17c876906624a8c7db83110b064f8c975812702be038c2b981ef090a06bc37f86f1047a0d6c348826f0fb61f542e293830846138409740e38ff20cc4975826327c61a6465388431f7e4fbc3378cb1198212c41e980e301ca14520fdc07d01f205cc0948ddb114e217444f87f70b321d3461a919918721ee470781831d39073619b8d0a8253376c44f8abb152a4a8c34c8e3f0ff21ed453793e325d6099c685815b04c62afc1de812881a31274068417381f22fdc3838bd30e9a011c8cc81cc81f301f415580f902e6146c26781fb0cea498a0fdc2b703f6074c17c86ff069634b482390c10892201c31f864d09ba13320fdc2f90dfe07ec6bf85b31d621d14136863f0c9a23044b888c2856f2aec0e982b6899f146c28b8c25152a155c6bf85890b0630dc61c85770a1a0e94267451b8556376c6ef873b113e227445487f911b620349f190cb02c622cc63741fb85f2145c37f8d2d208e478c86084490c7a18fc2c18699024e13741148abd03f62ada15bd31911c6210a0b9cbd315062f840b985171aae498207cc07d05560adc07c884f1c463af499584d90a36074c3a7c52715691c869e98ebe8a370be437f834b1a5a430422488070c7e1934266c7f90a3503e607c82b780fa0aac39086ff25e6227c44e88a90ff21fbc40692a30e760be49f192eb1f6e0c5418881ab03de0adc266874f116608d23a7c6ff25e6227c3788aa5116231ac11e8d0b03d622b49fd87808e770aac6128e55152913366ed88a9101a377c9518485113e329c55d8c711f7e394c1a4866f0512073c266472197a62a0c5f0817383a6168a03ec07d0e0e05ca0e6cddb113a49ec44f8bf50f9e4bc41ad86991c7e2daa0b9c07d02e6145c059c1e10632381439080b302b105ce03e81cd02e60be47db81270a67078418c8e050e4202cc0a7417380fa07346ed889d24f61bfc3a68c3b03c214cc6ef8d7f2106160c61b8c390af623cc0b98d331b6514ce3a6836b16fa2c4c8058efd187d0f563489084839b073403e435b865e342a0e6c0f90e9a377c2c488f717e901f61ad81cd0e7614cc03e8d7f25f631b203ec85f1156145c3a792f9095a12bc37686e90dca1b7c97d857f22fe0f5403e91ed1d6216cc69648ab85f215fc93985a3113e071c3fc91630f85217e6bf90668a671cec0e6832d00ca35fc3ab853318d91cee0e68d7f25f630da0e6c35b0dfe06040e6873b10be22ac75e876925e635fc2c18589113e31b463787f9120315ec51988f2915706044558d7f046a328c4808eb10c9a2cc2480c5830b66162498c8ca502b615ec47948ab8302149c11a485f85f21bfc399873510be0cb44e089bd1d7a1da49798fb71afe160c2c48593113e22746368c6f0ff216643f7857b11e6042c188815b065607bc0978b210f361934704839123951cee653873b18e238ac11ac2f924e61da44558114839b0d6c61d8c3502ba49cc6ef85711afe227c2c18589186e218c61c84b1046a01940e64235962619346f6800d046a30fa47ec0ad033123de396929486b72fdc5e9835b1afe4bec5f9435b97c20cb407c8ddf13060d6c6bf858317ea1a445f992bb08aa2fea47ac15b11e323043fc93e291b749ec9e493070b06236c9f148e58b12)))) (q (q (ReplayFast.packedGroup 6 0x8fc7c44533837e0da40e1851481671d3497a81e1063214cc05983690a6e044248fc91f06660cb45b3491f97a20cbc5b448d5a1a2277c283463580ae03e477488d5121e18d4197891e921f0ccc19689b691ab18f402b80f91dd225ec28389770a4e277a0bfc90f130e0cbc0bf405780ae03f23c1c70f07ce1e0a21cc5710ae62a1207ec0fd0ad203e421c88d48b6f1cd42db44398c7a0eac737846f1a8610e477392cc91ab03e477480fd13d2235428b89738e6a18f445884eb13d9235607c88d50c9a25ca4f6c5710e5127a638380fd13cf1d348cc8ac481fb03e477480fc93cb0cd41998d7f14e5277e27589d1259517662ec8b8e89d749cc44e927b09d60b4c7e886c293a327445b9869116ed27463498695183917666138113190103f64d786f101fa275c4df8ea70bb2075c96545d9866624343268a5081fb26bc07e80f913f2176407c863d12f625dc36186990a4e4a8a4bdc63d12f64b2c9d986990a2e1f3c2c1861c8bb30cdc19a85230c9a2e52283c5072012326207ec9af058a03e44fc80d71c3e0b4c07c817f01fa1f3c9658ddb115220341a485070bb125ee37886f92161216e34a885a8c6b2c443268c2c81fb000431e83e713a203f44fa8d950d6218d20bfc17f121e1ca4349897a93af413c84849bf94a6193454549af8e0e26ba4dbcae90c9a2e124d7c3190c7a03e43a68fdf0d5e1b1c1798fef0002037434c830b037e0bf431b92a2935343ec1b046378c7a145c3e7870f07ce362c31b498795fa19345ec497b8a4e4b2a4bcc9790c9a304c71e8eaf0a921ee24bcd2671c7925de8ba8baf0d2633720ffc70f03fd25ce31e87c72695254e2b98a8a91ab18f43e388d490b7216c57a491f972a1934575490f96e6193457347c7875639bc75d89788e53460c600417f983a193458640f982fe1c4c39480f88a371c4c015807c82bb074ca0c40f982fe254c3e3851b121e03e437d864702ba2bb44c3891f21c60cdc4bd40f982ba2fe44bb80f919521bfc29390d08f8f05fc4a987c70e261ca24a9c63d050e019a3e3c6450ca205fc3e38af712670cdc53147c792661bfc0bf87c6928700d42fd49338c8a19440bf8b0a923f05fc59d864719891f1e322865116c22bdc7f98a628e5300ac033451b82fe019a207cc9d0d262e5a1bec21d06e90616257838282ff05fc31e83cb030a038e38980e283af225c93d93070b6635ca095c12b17461a4c660418583ae18f4890837d0c0e192c32889b712a6146c2958184804b00946e58ee5081e3bd20ebc1d702fe18f41e54629972a32640898c2c83af14ac325865103ae26da2eccb951932321c61693ef2822044a2e9ca7715be2ab482787c68a3b0cdc5ca44cf8a5639521bec70702fd075e93992e7137d05fe267863d22421474267871302fe075c711417f899e14740bf87130056075c49986f925e62274454927b101a0df419c86510a450df61be865118d643545ce437da7de2cfa0bfc51d099e1c4c0eb8e23099e14740eb9055071a1c4c015817f0e6a0ce43288523128505fe267851d03ae1be482a838d0e2600ac0bf92f30ca2227c0ae89af0b3246dc5cf86931969075e7c8821d20aa016400085cf0e1e26a419d87610dde12d41be417f899e15c482a838d02fe1be46f281d7236e2bc43498b5082ff133c7c8821d20aa016400085cf0e1e26a40bf837124ce377a291c337066a2baa28ec4cf1f221bc431e874d0ba6148c28e8bf1123e2e746558c351bba18a2291c973099d14762e9874d099e1c4c01586f10c7a1e8c28e85d90e52148c35f8bf3173e30dc2ba86990d264c7a2ecc63d099e3e443a6821d13be415402c80010bb20c642fd47a38c7a1d3411486be8ba7133c31e91210ba619442678f910c7a37743a686f1123e2c0c5a38aef162a18a613382f91a1a369c82d45d38ca214a44eb874d099e3e4482a87130c7a247c10e89df0ba61d342a087a30c521afa4efc2fd26524dba4ebc63d0472133c3a69055071a275c0bfc001099e1c3c7c8905500b20e34389802b0b9e08744d48371158a05fc58e8a6502ae2d5a0bfc6ff02fe277c868869314a2055c57949df86620cbc528417f95d2295458b8693066e05fa4ebcb0d15ce2bf4349832f02fe466458349cb9afe2d324e2c32d06662e124dfcaf516ba044c28d49bd84ce239a11aca9d046a2ab24d7c15d21a1133e4d78607122e133a4dbcb090ca22fda4d7c71301c6194432589af16862d7457a88ed1631133e26789528f8f1f1c7ec44cf8e26038c32884cf0a3626bc0c2c32d030926863a689a106cd26be580864b161126a6000863d04d60fa42c549a186d207741cd499b844218124cbc0a508d5265602a81a0931b19840d045d38b9e434c1bc909c853f13c41d685d3053d26161db85fe813f10e492d809f125e11a406480ae92f71a4c8684979a59a10d23dac5270f6925de6628693174925ce31e912084f309e415e8e2692e32e4c19b8aaa92df000431e83b512c31a742ff44d3876214ec26949558a42310a4a7d2cd09e6387214fc469053e387c8244387815e50141c344d38c7a17fc37484d292931c1c2a0494390522972499cab50ca2296a496cf790d7d249614f900708d1247e68f80d2922f18f411c49138b1a1c52487c63d0edd079e06480d903cd2436199833514ed24165ca832f185924065cb832f185d23d60ad905091e7) (q (ReplayFast.packedGroup 6 0x27e445885350e2e227c2cc85d9086e06342c6817a8bb31bfc38b889f113a1bc446c881e89f308c427c45358e2e227444f86f115522ab446c8aa686432a945548aa709da2aba07ad08f070614d203bc077136e1c4c0154077936e004c37f832100ee497444f87f90de23ba444085d904aa3cfc349840f172203d45bd45d984ca1762440c9b71dd2004c37f832100ee497445288730e663cfc31285031101099682c8264936f004c37f832100ee26dc5068c7d190e095424d900912df02b44b74a0d8026497444f93410d2226fc12a8b8f140622024dbc01300ee497444e889f0de226dc11f890511b230a41978b90936f1ccc92e889f268226dc0568c7d190e126c4b74321864242cc93143218642004c0fd86ff01c90c861db832081cb45ac072900094130edc9584a078cca0b8a30dc70f0cbe186a3dbc54717650ea61d487b694071a4c89b49fd93d2294a4fdcf3f005527de10e830891032c8c5758b11065e09521d4c88122fe0ea449645038462140a4fac5c904620f3430a401d8cca423c00e892c93e3199401545f99ada17e492847b786161edc44049ed8d2224142db84cc93d315cc4a849df925e110433c8d650d363a424e2c7f90bb126fe34889b689db126c37f84ec936f45ac2e3905d135f08241c6867c93473f644a8832d1701261e19a833314e113b62e48ecb079a185418684ec92f70cd41968a7e92f30cd41998a6892e72ee47808c4e904b2e4455486418d264d0a13dc9a304f6180c375806c8bb71bb42ed406780ce190229ad08f0a690c868bf832083ff196c0ff47e78af22092251c0850945112e378844a895b12b43f347598ad61d624b7c5711e81045e3818116928715c46de48838de6220a12ac57104a9025e15a80968c5f19643174917922e4b220b8d05902e109ee82c827a925b1794185467d80d619f474749178a564b7a487c5270a422b0a3f4c7e9066e0cbc55048f5866229a23f4cb89066229ea3e8c7d10fd223d2482c905171e0cbc613490586660cb45bf490195020cdc5b448d98b8e236247dcbd106622a0247ac7d1185123a69f78ad091b3126c85d88749197217c5cc832f1861217e199832d1711209e5c78337154d1f3e3e78b99066e2ac23e7c333066a29ea3e3c7bb18620cc455847bb866a0cb455047a19b3e05a49304799871a286a25fc6f10b8e400425f87ba8f0715cc564474f8dda1f9c2ed473b8ae62ab2394c57118011a7e2b98a688bb73d5c2c5452f8ad631121e1c3c318f113360098168894b15cc46c443d975e0cdc56343b387662a7419a8c2c886f321c47d8c7c87670cb41988aac8743160c47a437d8afe14ba1bac57315390d860ff90f321f103f636e80fc864310dc902822506f90bc634d811483431bc444193f51daa434437f8b0482ff074c1a540f98afe13541d983a102fe1612009c63d01f2004c29d87c682ff08641ba904a80af1bb43708f7b0c65004e07c801300ae35b41d7839f24a218f405685810002162c18482190bf217ec0d08f510296051c966843c81eb1724252401380ae18f400982f10d86029415682a903f24b0a009c05701f203d434f8321052218f411c869f0a1a1be400992f305a622a4406941502fd0c8607c80570c7a03d411c869f01b613349b785db06420d8234fc00104c9004e31e86f925e6227493d889f0fee1b1c361873d0d32122c00981150f321ca43bf897881eb015c07c800104ca03d402b891706c31f3c31e836105a64a8c34c86c286c335fc1b0873b0fa20cd434f43618f9e377c37c92f3115220341a4858d0e7503d602b80f9000203d4132c22102820c2207ac0f900ae245c13282911bb622a4406850d02fe168c459832d01ea08d44df42658a6e000431e83e704d60d843c1826501ba04d4358874f1f110d86135836104320c223ccc7a1104d18964808333065a2e1a0edc36706d2076c1cd423f938a241211bc57118f9078e2c481e282831bac17f830101670ed46da4057816608fc02b80f9000218f42c083ad09e238ec3ae86e30dd61b7434e80fd860e027c21f8435028208dc966409f8a6e053404f40b3816603e431e80fd047e02cc02b8799067603e497d853b0c4a1684465922c8f33217c059417f82fe2c6431f8b1a82ff19343238c5e8167015c11f80f9016618f4148850d121e13ac394857102fd1476486851d155908fe11f80f90c7a03f43cc450d8a1a18fc3268b2a8f3308fc07c879911ab43841d886e9244522b64568a7906622e1a456c337065e2a7a3ccc057115a1e64286890d0c7a13ac4a989de915b08fc42fc05701f218f43a6892d1cdd148e2918a57066629423d1c7a314f20ccc55747a3866a0cdc5cb47998c7e193407a8b0b15ee406459546378a4e300a11fc23f00ae03e431e8637053e0a4231bc23f00ae03e431e8637053f0a7c1c382e28c6f08fc16286f90c7a25cc46a438780aa0e1a11fc7a300ae03e4000863d05220c6411f4291915a1c4c42f423f91d2089410e894312dd06ee0dd830680af03e411f863d00ae03f628b87c680af08fc07e857f01f214bc37c805725e622a4406889d24f60a443a1897b0d32243c3cc8348847f08fc77480f8847f03e411f85170c7a1f3c1f38f8521da09ac183830902821e2431b46358ae2301211fc635135e1cd407c863d047e4a8c6ed88a9101a03fc4bdcd7f0e7508fe1f382290c7a) (ReplayFast.packedGroup 6 0x393c1c683970722082418482f708ca0c5425f88930882096c03c84a1065a04c2132c07725f608d448284cd0b6e05c211ac01300ee05c41a786ff0e2e22a4406889f0ff2218c33a83a7076e09943998691265a074c11a427b864249ba11ac5270469099637f8717113e218c3fc88a9101a19d41d3816904f60ecc800838d04c90ede00987171152203440f825b0d222b1c4598c46874f4d2c54b840f1c9d09ee37f8169076607f424e852704f50d3e37f87171152203444e87ef113e1fe426c8581015a4bec10d8f07033e071c0ad834f0ffa26ac6238b1905b20b844b790610dae12842c9859118ca0c4a190c66f1e19086e348821a82e3004c37f80770cea05c419088b1058a1c5c12d889f0d261fe45bd82f90d262dec6c4866f06450c860b8871306420d862c080bf074e03f61128581017e00ac77483ad0cca050427880f50eba1b8c07e432186c205c428380770cea1bfc00988b106410d861b0807702e21bfc0098717113e1fe49a0862925da400428d838d0a6e277c32f91b486c301dc0b8867500262714718417182e20ce611082f186120bc4375933285e3088482c83090b0a1bac72842338aea0ce20b8c01300ee05c4119427b8de24974178889e846719d445886ff00261bc438b889f0ff208cc13d83610e6630b46c4866f25d50d8637f8717113e1bc41d9887e84f71bfc38b889f0de240041c6867511621a4413282f1093a09ea178c5c70c4621d213dcaab241630aa132c8631c9e08242bc90f10fce11bc0558584846719d463e8691103e21fa0b8d2fb02e1086e38b889f2682218c10d41718dfe00341108219043e02b40b88f510bf1086e2e39001135e393a0b8c717113e05c46478c7d093a25ba0b8c8631e1e286a09ec65b06c10396416844d261a0372045c21b005501de03b808b0a2e1bfc00987171152203409e80e5141246ec2a387b4827b04f48e781710dfe04f48e785c70d224a2c1049001071a1c5c454880d113e4d043fc867d1f52243c0b98954827b145c37f8717113a49ec09e92b120be0f0a0b8d1bb23861ed2072c1710e260994711409f8db21c5a045c0770116027c178857101ca004c13d86ff0e2e227493d889f0de20ee4320823285e3004c03b808b013e039413d86ff05e2096c34983b7104a29ca1dcd3ef17550bc64f2807684f71bfc38b88a9101a2294439889f0b321fe41108fa9152e0ee413d82211f220bc4628427b844209ea1dcc221188609947c88c35162a27d462440e581ca0ee2211c18714e10ee600983b90e6a1cc49a5857113d2296c8e18a7087731bfc0098717113a49ec211890d0772096a211c6ff0e2e227444f86f10d2201e40b48335130e236453940e58026039437f87171152203444f87f926962a5c8b5840f84123ea2072c6ff00261c5c44e927b081e4fbc62780e515990a7e37f86f1053d103e37f8717113a227c378869102d2207c46c87d0876f1bfc29a43a786120dd6375830105fe180c1d383bb0071027e1db801300ee022c1ba87130b0202fc015833b1dd20eb450384f10282199400e8711044a1b8c04f922e876f0edc009807701160dd437f8717113e1fe42ec801300ee022c1ba86ff0e2e22748b5820906120bdc25f89ec876f004c03b808b06ea1bfc38b889f0ff20edc12d86910bb10ede37f80130e2e227444f86f10e66241411f88d913450dd637f8717113e4d0478389bf038e46ac1ba822100190dd6623840f189d0ae610c85f884f709ec8db429f91ce19cc2114233a7de2b0a098cdf70cf2359415c90ea8117022c005cd5508da15f41db821d044a002a060c0c10d26413c5c280e583a646aa060c16904660dd2045c01300ee039414f813101161bfc38b889d24f603041dcc69327de2ee2060c01300ee039414f813101160302119c6f1137a24ac53b40c1802627a42e9408b8afa0a7c25681310f664ac426883b90dda12bc18482190072023404588ef018208ca3d9c29f02621bfc3d98716904b074c6b447b3895a15f4454880d113a49ec44f87f906920b4c04e84d50bb61de41dc84cb028a05ec3d9815b0ffa4fbc62741318dfe1a4482e916b02d20e34104856902610a7e19a86ff0e2e227493d829f27de2b32072c6ff00ee004c38b889f0ff2039427685d992e61bfc2b6c0130a6b047c38b44eda2fe12b42ed83071e0e052c3ab440f893625ba1e1d3ef0a5632c219cc56d15550c86162825a83a347ac1e1417b8432161203bc17b24c601dc37f80130de2497444f88a5113a229c43988410a6a07444588321104a0ce412d869314da2e3c5c688bf09da0e3482a840e8673209c274833886431bfc0bd801324c6497429a88a510e60c841108f911912140c59243218a6a088403b86ff02f6004c931925d03a2227442088a510e63e4419085d9117e09ee1c6827a8bb331ac63f89f51645074644081d1002617643d04881a0ca1cee1db8ee683a305c43498947030b0edc6aa84ad030a07422ecc171058914d600986ff02f6498c29a925d113e218c2ec8c6d190e3f8463c45d9802605ec37f9263023e497229ac6ff02f601dc21bc0130bb2498c29a84368bb34194773838d20021cea21bc013086e1e8229ac3b3053f1ccc2e390011f4a0e34104857d026105ee0bd807704ca1994774829e82f701dc37f80130de21c5c44f89f9116205ec43f84378d2207ea0bdc7d10dfe))) (q (ReplayFast.packedGroup 6 0x1b7c4d441ad99de165c67d41718ebe05c42498ecc830f200c41b418587263e7c50f417f8c764c2417e86ed060905c68e483f91d8d05ae06d93c482d3070c11d833c821f1bcc08741318e123fa207ec70725de03f465a8519195503f67348e2481a308f4669856f158d01de0a8806b057a1e12023c077008e2fb407e8a8f0ae6074c0688c050a4e074c19a80131ad10346009867501a2303c37e87e081fb01dc023871302624bec31a80fd17f600ac023807725f630142938bed002630741c9871b113e218c2cc8079105e2ddc369800d021308242f840fd8e26042450389fb01f90426023807702624bec60285270c6a004c3898c1d0e36227c4318109015a35b40068943071a08241e24131808e01dc60786fd0ad904265bb8bdd06b60d8460e40699e0e2742023c069008e01dc389800b08720ce41b0409f8ae22db2034c0470e6a01dc009809f0212034439484c100ee03440b480130e262db45ea8223041e0b6c0344109802601dc023809f02121ca42b88b6d14062c0a084c01300ee1c6c44f8047013e1cc439a810912a61a7c50189fc821312b43ee886322fe176c18482091c9e2fa45848b7306522f6204fc09f01a210e439486f90435034633a89f924c1027e2b4871b013e227c276886312a6129450d80c1871a135204fc71b113e4d04431873108721ca42e38fa5135e286a023c07700261c4c04f800b0672247c06080471dd218dc37d825b0d26252a060c0770026027c19c891f0e261c6c4a888a90d2620345b4836102fe29a204fc07700261c4c0608109013e27440688950813f04240608077002604c44ac809e82d3149c5f14131818201dc009871b12a222a4348880d17d204c40bf8a8a82632fa4454880d1e0e071c1a54109818201dc009867513f2498438d8951114e1a444e8885d17d2302c27689131515030603b8013123e0304084810112de1b3c10d8be9021b0cb45ec410997c60cb45ea40c18cea13b4060410192f623ea068c09f1ee6088c107894a818725e448040c180ee25ec86389f9086d027e2938c0080fb06b40cd4077813e01dc06087cf00fa030c00586ff00261c5c454880d02120344293810103a650648d58b1c821305fc53d41018dfe004c38b88a9101a151c53240d195922ecc0ae8b46818701f403b80c1156230c459680c301a2055c64940d180ee276c03e809f1732004c37f81851902149c92e889f0ff230c42bc82710201030e7c8910d1939030604f823f00fb1bfc06880130e2e22a4406809f00ee01f40608adf1792074ca0c8b5c81831f3c37f80130e2e22a4406889d0fde227c3fc810d01822b642a1813105f21ff4937908b06960c4c6dd8187021229ec0b580c30a8e1ea47fa8720826315cc550410d802604c44eb40c18f9e1bfc06040cd8ae21e0a03ec6ff01a2004c38b88a9101a227c3fc809f00ee217c03e8c6117921ff49378feb0692056c14481c704b615a40cd407d813e01dc068807d019a15c437f80130e2e22a440687b7168d033603b809f01a201f442f86ff018245d4293810c8183004c060407d8b0202fc37f80130e2e227c3fc87dd10c61c4c85984ad00fa176c295830706120824122810d0e6203342fa8509071a495426b8093220e056c3fe8b8912fa2c72086c85f0dfe004c38b88a9101a229c42e889d0fde49ec44f816900f2216c4ae895b0219034603b8c99013e2e6437f801301a232042b8852724ba227c1ad8c3081a301dc04f850717321bfc00986f10cea27e484a925d113e03449a18ab081a31bfc00980771932027c283867513f2425492e889f10c6276c25685db019a0c2446585090f4215ac64940c18e2e4fd4441409f86720304140807701a205c404f87bb0dfe004c38b889d0fde227c3fc86f115be2b2455085270ae20be43fe926f211607ac1898dbb021209bc9fd812e82e319d404f86ff00261c5c44e927b11d10436786930706920ad42dd859305c2111c0e292bd11121a9c90e84f904620bec10b830e81a301dc06086ff00261bc45588c990ae61f1c618810d1902149c12a81eb24ba322c44f889d0ff249ec0688c930af212c49f1815b1be61d12068c59901a1043633a8d7f1915028605084d4813f1bfc009809e818301dc37f8013021a1c5c44f87f90b0202b4783819f038e056c3fe80c10e664cb2060c33909da227c00980c102e2318429385711e1e3822060c0ad189603046294171a5f6312a086c077021a4bec64089db0dfe004c389852724ba227c43187f9015a27ec4a18c990da61b5c24e8c93054636dc2268c3102a2266410482630bde1ccc191410d80ee322c03b86ff0026148492e80ad09da3204060c49b128501de37f817100261c5c454880d00ee13640608dff046a0994162827b053e4cb437f8717113a1fbc44f852704aa074c0868a6a853f05fc538427b8dfe1c5c44f87f90d263c0454b816884cb08d4060823f8e260d82086c7f90ffa46ac0d2810c846b0ce4060410d8ff21bfc17c87fd053e0c4c086849d1b7d04c60e9932c818305c403b86ff002608d409882c50cea08fc12d869112ee149c060423f8dfe1c5c44f87f9113a4d2c54b82f90ffa3c0425f8423265904c60b882350dfe004c38b889d24f6227c3fc81310d221a4c13d8b84826316040b882350dfe004c1328131047e0952098c6ff0e2e22743f7889f2682218c37885c72002) (q (ReplayFast.packedGroup 6 0x298a266c65f04710d9e1b383d2898335fc60544bf83a634b225dc6991002232478644af84c649b2253c7991dcd0956321861282f715ec12a4021804205ea152c65f0549129605f898c89270cb42c344578e6a16b202dc45700b511c6381875087ab38fc34c83d488db3f6c978446795ea18fc57b4463916e2db48868b7e88c32dcc8868b8488af0234048856288a314a472e44478d32457221bcb9114e622f438a43e98dd248120afc15f00721bb41f4851485e30bc421b429d853a00aa21dcb0716ae2bcc0898b16886f10dc00383ad0632399a21bc413008e00c41678308884714a405e4413a69202d4023440f8a8e2dca125cfcb1c5e092c7e043fd8c7a05a21fdcad318aa055c60843eb85b645f21efce111fba1a2a1e2c33512550f0e1998297234a151a1dfc65f0d850eee626851918a90bfe17f89f6877330048868cda876f487c5bc43b3865a4c621d3c6ff05f2444a1cdc78f065e23d21cbc23118b10e4616d8f8e87172ed428c8bbc81ef083c07b436d95d22c743208a54824b0c6409242438486222c89f436586ca301a1b4cf8b19bd0d9e13188e686cb1464608436183a64c621a7c21d016504ae121812b03ed0ca657081d319350c863da8b530a322d22059c69d01650bf61e6858e81d7091407542c385862acc1988c3285e7338c2ba8ae485930c242c086ed0dc21bac1808071059202a422a925485db18f407b42eb8ae62b82167c6eb0b160eec30142c78de635f212cc2591a090b0e19a832d15450afe15f8ee284cb099406942bf8dd21a3a15ec54b24ca127466542bb8ffa0a7c93742b38ae2309a152c6a90bae43a214fc26302b60ef2102c7410d3637e4460417f82fe2e6c0bf8204852715ec7c9428f865a21fc39b880710023ea213ec38d25a909ee650832d18d109be7088dab0d0d099601988b484b715f46f4423d849e08f20b8c4bb02e109666318267179509564c5836f0ac1093e1978333186508f65c5832d173508ee671869b19c108d6305860922a500c62ee82590061088e341827c840b0cd453e41e5840a104c0f2923d080248e2102c4a707fa48ec201923483cb10341fd924483b73b849158405243506c64b282671375066e29e84d10e7a1c920bfc33706662aca0b8c0290d52491a0acc15718dd01c62c5825900e103de3798f6e81a74ba434340718dd600c42c5403b8b1a33d2018c4530d1900661ef843a8013115c3bf40078076001c4368030800f00c418c8019000e00ac3318070800f4bd400380b500620c6400c81e1061605640a7836d001213dc39e80550336162c95984512575001e97a8e05115602d401883190e9a162c02a800702d64332003c74d0736001c0ed40718e1a0a3a018c3190f1a0064977831902e21d340bf807106da0d9c0da81b11c2203dc06980310d8903de07b8468837f1e2c15d8aa283631d3418c817f06ce0db40da83430d621b120bfc17106320bbc05a817f1c220c2c1839405036211a20bfc2ef016a05c418c801907d60e6c0df81e482e30c6400c874d233205c41b68367040a1d3442a86c482e30a2c0bf874d0632006417582f30616501418386ed0dc205c40b58369040a07a41618469043717f4335417185d60bbc3a68171073505fe18c874d23320c1c3a680190e1e1bac0bf81dd040a0c2c11f93dd0c7505fe13586eb0e9a0db41b486b902fd081618386ed0dc234220f2c30b0f9626820d8c21b056505c60df853309b614520afc29302be00e2096c105025901c636380bb0d8900660388319047a252418c807100320c2c1838d1f060207841b282a502a501c600c81710e9601c20b8c9490032056618c81e102b101c60f0807080331c1c00c41698d524b5c46783d2825749dc17291c481fb03f474a41118222182c30691f08223451430491508033006401dc74d063208ea00cc01902560c6401d81108257381408881e503ba4bfc14586eb04061a24802855c82231d3403840eb8ea603aa07ed145080a4522075c6890d16024401440cd8636457c14740198632006418583190e9a08d200cc01906321d3418386e1078e00ec038c31902220da2030d0110d7d006618c874d04760c64185801906321d34030803b06d9018600c83190e9a0c1c180825506d200ee2a081dd04b5006618c830b0cc60c643a6801901fa0334030836d038e01c43f4803b0cba198c0388319070a008c1f892ff060605c2038c65d0445018600c80cd01fa198c32e831905de091497f838504aa1fa4181802305da0fc40e38171007732d4280812b0ce100668d686630cba0c643a683450446091411f92ff070a37743768303004600ec02a83f100320db41b381dd036205a41a1816b057e0abc167856700c215141df4061929a08140388e2d1cbe3aa40308e1880e303ac12782e71b4201c2102d1a323420ffc75940198cba198c1118319070a008c1f8805525fe0c0c373828b0e9a08fc12286b904aa373c4d082ed08e206c4132801904de477c7b891d31d8a4744070820484df450c7af8e95107641a2132c1710af2119c2a28fe684470c643a682ef214e087c0ca85fb25fe1bb437386eb058e3a2c11182a908c238fc808838a84b721140aa4255854a1f2a11fc2fd264a0d9a11ec74b04770c2c11ac9ad223d04461838111029d088e39f84630551000e01f803d0005009601287928437016418541eb8dd2) (ReplayFast.packedGroup 6 0x494422780ad0b02266413984a4814718f403380718bae05a2012c0250212193431f864b00ae178407180470c7a42cc03882910a1a2c2c31284ea80e3175c1e986a925ae1b0c714844f01ae13bc77580330145009608480470062015c2c0872b0bc201c40719295017e0b2412282bf0ea6089c07583d307be0cfc12886b724aa351c22f802480e3042402b8047067600c438985810e56178485981e1252a02fc03882c9048a1d4c11380eb04a21ab435586b70cc205c429b835f21b616e4915435f867648ba0b8c72b02e10b1623c892e857f16040548e6c83c316040548e6280531ba401481752499077e2b58c7a839b1d3477e41a98e9a0eac3e0405b8af6387402d410980ae04062f080f681ff114c1cf85dd222103de18c81e106160f74783838481df1d3496d40a18d2a03da03ac1630f71015e03a81cd008e18f405085d707fa175c35486c31e2a0f4c39580568143193431f863d0e2607342f0850d00ce13445858a6309d6145c1488557182e3aec0f14075839a011c39585e100ea03fc07789690d52175c96b83d306be1104131827300ae038c0e693f9113e218c08087330e6a14ac505881f0afa176c05040578cbe1b0c02b81a882034fe444e927b113e1fe4080810924de0b12084c52b097e260c5444101a7f2227493d889f0fee0734023810109f2420c615410197ce2a045e881630a9d03be07786f90e2e227493d81cd00ea0424080908303f903be37c87171152203444e87ef24f6227c3fc81cd01fe0a0403a810903be0d241a586f9008e19b415f80ef06da0b1625f90831535077e37c87171152203444e927b03be13544598bda83bf1c5c44e927b097e27bc5444109839a0b1408481de858b2f9c4f78bea857f12fc26a41df985e2abc0ab8c90821307344f78b27221a30aa07fc1cd008e03fc08486a907a6197c93b86c30c6606a680283088213073416286f90e2e22a4406889d0fde49ec44f87f900ea0734023866d021206a4983834906960afc07781df0b122f020efc1df06db49bc845921f06fd077e4f78b82835301d407f81090df21c5c453885d113e1fdc2cc853d0a1229a45b88e6f182e074c2208fc716dd042637c8717113a49ec44f81cd20ca342c5cb89ef172503fe03a81cd008e03fc1e98263021206a4199833527f2262453a41a9839a011c2eb8607039a011c33693f9113e227445388a924f6217440681df069213e49838f0d056a0d2c24281a90d4e03bc44482bf127e25040e242bf80f20b6c29941df8a2a342c2314109839a042474f89708213073483293f90c32227c45386950ff2217423192eb16f503fe03a81cd0df21c5c44f88a5113a229c431859910e649ec42e810901fe0ccc3d1833513de29d207fc07503be1c4c37c8717113e218c2cc88a510e6229c42e81091152203444e927b0bc219ac07f8f0c842b486c308915a83bf1be438b889f10c616644528873114e217408481cd0a7a118a084c6f9039a146c084843b06d904265c98b8d172e2bac211852b0b9a2e3c33a843680eb07340238579057e042496a83af00ea0734023857908aa085406281cd008e11542bc83d482130734023845525ae1be438b889d24f6077c052810909b60402084c6f90e2e227493d81cd008e136c3f383f10bc2038c389866b0df21c5c44e927b113e218c0e680470212119c2a584bf1519152e0e6833b079a486a084cbe5105604244f9443b8a4622dc3d141df83be073402386f90e2e227493d84da86db1a541b688b718e624f4557436d86da295a0efc1cd008e115496b86f90e2e227c2cc88630af2030c28d853d16ea29a45b5869f0876074c5b690df105e160c0ef453d8df21c5c454880d113e218c34a853d116e50640e98a8c8a7b0db4529451b97d62da445b8afe89770aec25d8e2880eb01d475886e9267d029622a8579220a12c46db90ef1bda06f423580a50c72080c4b644db9e1a228c9834467897e2a1a231ca6916d62da45b8852b0b121c5221dc047095639ac6f643d59cd6084a0e6c1cd0026001c395864d0c7e18f42f0874d025208e44d98dd3158a1be4148846709b61f221cdc2ef07a9073629e81cc832b0c640ca436d8ae618620e6c46327f2227493d889f0ff21bcc2f0874d000e04a42b6836d0a36482c0e6869113a2420c5e1436da7f2227493d88a510e6227c3fc86f90de6152c21d836d0fd20e6c28192f10aba22b22b6c12908c64fe444e927b113e1fe437c856d0a360d6c53a908314d1146e56c851b022614522b6caa114d6402c52a455d8d323f7a2a5d3f9113e1fe437c843b0ade342c30c8691171110ee5c18c5b201610ea03ac0750a0209d41b7446388c614f68078e3e88c74fe49fa903b27f204a4231874d000e26cc29e83370a8b0cc45c1453d913e218c4c48a7514be22dc56b4535a5e2111c4cf45158ae61452084c5c30dd64b54184838d021114ce2b9906c8a3715ac2b98a748a2b15ac54444638e564fe444f874d1b9e001c2b48d0b1366118c85382ef0a3638fa231d3f9113e16643fb88a710ba04a43958dcf0afa1424431851515de118c5d845159bc6145228dc6ab024914565e08af3221a2e0a284ca6916da2dc4293850793621ee40c18e0e8a0338a46f6869924a513e69fc889f0ff2362443592ea89b724cc23344d5951a420c56b43e58d5e0f947ce44238726108a268c50d066a))))) (q (q (q (ReplayFast.packedGroup 6 0x10400b8101008e0f3c90882ba80371cac6ae84fc802f0784103801703c20404035873503be0f3c896870504ea0b6c3cf801b213d005e14f8025002e1cac241429f83c2081e103823788aa1cd414f86990fea1a2c2c18263260e5044975420783c2040403582b3046e151c88784da83c307841d58041205a1cb42b48e8b0a96081c012872883c301ac81684390e5a15a40f082db1d16081c4c89401250d10e60808438875715c4601435b85960bde80988b685733ba4003410180820bdc08042378ae22c52080c101225a1d34020800702a30eb496d8db482030404020406b80d60104436806b0ad20d6c5d6409f86361694003406b8756027c11b8025008202b439a8017044e081c15d82f91ea201ac10f82b880d701ac0a8826305a64fc4191428da7f234b444f88a9038e1fe440688fd06920b4c0ad89eb133108de19c852f051a08da297c57119bd0aee2b88c4c851b16dc394409f875614bc5d6828d222e0aec2c1853f013d152e774802a8a7f011c6f686e909750aee1d5852f0df22eb414691170e8a23043fc809f0576011a297c571176910e62b88be283c315c458140a7855a0a9c05381e0879f15c429743ab8ad23a2c14ec6e725fd0a362b88b7e80830a749a58057051a010214fc7050e6a1d0c46087f925d60a7c9f1429d93ce0a721adc72d1b9d0a7621c8ac511620a3402080470ba212ec54b428d958a1cb424141f1893215943ce41a98b023a2c4fd41658cce001a03ccc6716c601e4104816515c607c45e6820f0352340a0f8c079041205940068ae283534b8414e41658352327c0f88165179907c603c820916c606a464f832d0596083c40388051a061fe493d8d5519c23efc14686931d5a0c8c68381630da233fc1d5874280f306a464f832d00f22b8c0f88bcd16c60b6c16588070fba208c683880524f615cc04593ef06b633fc67982651a0507c603c8ae30352327c0b2c8b3100a49ec0b285830a1505960d48c9f050205940ad832d1166201c0458cff03a613448288cf282cb22cc402927b100e1fe43e18ead0d961b440f883c5112a1d1433785910fb5022e2c4816313a501e603c8a4d079e059404543cf80f2340c1e786911a0e13b467080ad0b0206a464f832d1e0e067c0e3815b069613444038cf30fee02943dc8cfe879f340c37980790352327c19683cf19c215c46b98535838e3c1a1e7c4ed00f32d8c0d48c9f179a0b2c16d8807100a218c3ee87f924f6208c68383cf27de33cc27e8d0300f21a542f7857100ce0df467041a998ce06a470385348a7b00ac1d8c665076114d607b8ae3025233fc0ab8c208a371c1447241a983522b8c610812919fe055c63342658ba215e422a84b104c9111e2c48eaf088e36420e6c84d210506a60e68bcd1842341c63381a911da33820d4c1a9000d145616986c683f307e41e94147935a051c185450d810e36c2284c5430b4113e603f93270ec113be0038046875f001c5f043118a72114a0cdc3af03350ac638282b106210b362e786590e16427446880db059a0fb476144d1a32a4fba257c22105e10f7e003833b095e2ccc1ef8cb317e608c41219140895f0f7c5998cb317e60c7465b910d186d0f7e1ef86990d5211e465b80131b110f7e00383df008e32dc23cc70b0cba0f1a1efc5d7263a1e9c93b8d211ff23dac65b800718da18f49fc889f0ff22fcc023931d04c649bc61b43af8dda4bfa001c00300e50e7e2c68620857f3b148a0825323b909e6590855714b1088e084804683f307e411182bf0ea613c433285d104f10bfe67f8c1904622d62111c223057e1d4a111c223005509f67ee86be84ef07e413b90050d823772111c7491dfa3772103c571180d065e34886f313aa3dcc448838d041221e433e417b875e05ec548857308aa4b5c610827d183e0e7c0cb822305fe00cc10383de84fb05ec54883af16f20cdc2b9845525ae30842e2869508f209f416343af82f62a442b9845525ae308409480a517de30440e9858d075e0fbc28b8957180d05ee5ef818109a205ec5bc4207895612c46038c110a3209f410343cf8daa12bc1e744d5875a00aa268ca9102d302b42c0816881d7269c07543bd8ba213c217fc6990d360e7c611417b82f62fbc17bc72d087505ee587832f0a8e201c40287dd0ff249ec1de926d09a20c9c17b86d1183e056c184874505fe08942c1817a877b2c3c2a3880524f6201c3fc826718460ef40ad87c30da21d0c4518744877b099c61182630779134623c8695065e0a5c16d8b0e894b34848f7846488f3083c58744678c86171430a4463913e22743fb927b0a69114e3868726889f0fe41f943eba6f2206c27284811212085a1e1c2db078506c620e84031dad023e857808f126e278c4b283eb0362293a21dc5811b9d10de5a48b6315f628045b243e98912169a1d8c3b107d217fa211cd4708d10f7e2bc845511690f762e48dc284471d94340822324950f561c68758875f1c0451843ab8d320e7e2e88e2886ff13a4463436d965e0cd4533435f8b1201d40b18852867f15cc53342e98ae2338a164c57116910a466b69251071a11040ec42758ad646f2128c53f000d084e2bc821281530ebc05489b4844f15c464142078faa20aa101c44f040d077e2b881de83c309d402d4171840638fa012c057004a02b42c08109008e05a6928844f01d703ac17484a481d7) (q (ReplayFast.packedGroup 6 0x3f24080842f085a452474a914f01e200fc03980010ed6206c1ec83430221008e8a18003228e00448a4802308663a54997876b101e011628484f48047450c0019147229203c41fb9145229e008c83481bd089e20cc41893a11aa602dc27a81110a864452011c001229203c47e48101004635441d540238306041c02682d68023071c00191471442450c8a480f100220fdc2148e95265e1dd441a9226802313cc24683ed00460042013c7390b410046080807f0382053a007c65d04d1000e8a4800f216e077c0019145001e42dc0248fc9261613cc00883f7085241a474a80e90a860382008c4f3037a012a001c00f216e45247e48003228600448348085020e06940c1805f009e009c04881010089017e23a806301e201343134011809e009c8a4800322860fe423a800f216e03c40248091020206f406e82af0346136427b9021034e0042027d149001e0782013d149001e42dc24481de802b4afc6a0400f812204048a48027228a121c00780dd036a4502007c0492292003c00a8027228a496c6908427229e181c00191431d2a4cbc3b988770fd610440768517055e14ec00b82c12272240c173817d0caa194c19985e90341009e02482b308ea012400780270006450c00a8e95265e1dac9bc93cf01da01740808217229a068c0f49069055e02140d593a2804f3f2408282b2802b0524024400f8006450c024800f0ed64cbc2c3400f89b2000c8a1804910364de42ca914509e600f48a6400380923f2422f8f5f001e0dec8a29149002a039c0c58189216e41a40a48e9501fa000c3b5813f20420fac013914c80930124241914c80933f240908f5f2296117c8a4914300923a54997876d102647848a281550a0a0ba2024c1211ebe117c8a1914922963f24027914523c2204440d90770b720124810404f82423d7c02780ab015a3f248a5845f2286130c0269149081a4ac40c99069020e0e0405790f700be36e455a8797085620648a785eb0739017e8a1914b229210340428fc9030642dc0db813b2042017c0d581f7085634bc2739139012e45420fbcfc9030642dc87b914b2286130c9588101229e18141c785eb19be311c009816325aa334a057c101117604847af804f015a040413a90b704721d8c0f4404f9f92452c0908f5f08be450c261804d229210340c99069020e040402780af030236e43cb8819073a17841c2830a809f3f248a5804f0ae1064e8a4914b02423d7c241914d0ab6273c0c98206838716c48a541219f92048485b816d831600520a9c101084904868a58fc9229200540c490690872156c24492b681c312342d581c3228102660b68072809304ec85b4045855e12cc8a04015a292039c7e480450132452c0709143081a130c6c080490ef6005409040e18132452c8a48fc9008a04040a9837901c2451c23982bb07ee106c20c8e95229e014c22d85b105be4532070c153079e04042978fc9008a03820a9c099229645247e48045228a100423a82ba813345240738fc9008a054c04c84d9029242dc0a190211a4e350204cc1532292039c7e4804507ae451404c8777101e0fcc0a481f687e710a469091472292450c27a85430b4245342da83db829242da1ebd1491f92011423a83d722860fe415d43d782a6040421786b482a73f240228e9502a603821bdc4211a41054e8a48e950b96450c0738da907ee03f420e8a21229e45347dd877b270600f48f7861f0c2e033e32e83790a82132c06786ee807b3f2426c84fb267a4082007c4d9012204040a983f7084210bc21691451d2a45248a787e308ea1dac40d83db0222122c01e800f216d054e26c8fc902a60f3c98584fb229a40840d787190f364af49de87710fc63a540a485a482a745241bd81531d2900f67e4818b00790dee8a2847701ce3f2402280730eea20d41f9400f801e45020a9c45f1ebe039c23b837b228a11d426c83d72296054c09d820682a7136404881012042144c6c58153091207a41578d1b20d245043be8511001e1a221ebcfc90292050c85b90211aea069c1eb877688ef13648a28fc9080203f48a5845f02923d7c85b81431aea40843bd93831a810f3e1fb8101079e15742b643cf87ee04048a684770d6a0f3a23bc3f71a421364243810108be45247af80e708ee16a481086b5091d16a60418fc9020204140d78c650e320abc3cd8723277a16966ba90b6879f3a541fb8d2109b23f2401f906908be45242478f5f01ce40840c483cf013115761fb930b0aba452a160c2c12281162e3638d1f0c01161e0a48e948097123402545719d2a4cbc3b69347111915be99791488adb1ad474a455d88364522297c4251d29123e8a48e95083603f427d914a81c31f8c0708d3887af206c9bc83d7002a04ba01ec0f1007a3742241d14b0b62452221cc5b122990f3e3e28780875745441a1c3c922810ba62d085431d2a4cbc3b5880f09ea451c2448d77258e16a2164c5b90b6242dc8a6848d254d0aee073891901310ace09f9020853f16d48a44275a29616e48a44227a44e451a103c5b9216d07de51081e1a16e077e2da914c820303140638343228101ae0fb90f280834b84247401780d6040400b80470082077c908822680d7081c035829f04ce07843cf82db04ea040400b8047059109d6035820703c20a7c133879f05b601049088274853f040400b80470082335c90882e8840f) (ReplayFast.packedGroup 6 0x5b60b6898f02ca05b44f08087126a06244b182db0f3e26e20c4c16d02ca278404289b902fb14d41d9416d82ca05b20bdc0850112153c425908282db05b418e833b010e46020b6c17b02da1d249f4929482f7091c6ae416d811205b404180ad010e3da42c08fa11efd05b60b680ad0fae05eca0e899882f702b40be416d82f64844056816d0e1a1c2c19d925b032606e40c4416da422062c6eb81931f2611740b6872b0d09064e056808501063d1a0c5d2111de21cac6ae418981063e0c7be8f3d09ca162450c417b82f606f40db88fc82f7484405683e9255a02240418d3b09464a047c9855900661bbc2d380830112021c7b480db0922123427f817b0aa505f604180871ecd05ee3ca82411ec505b67788f4d250105ae6b0824682cb059404480850252058451a87071426352442888c7260e263a0b2c12902c2162451a416184a246b2053c57b014e265402d405f8a42017a0afc0db0405055659781d314cd054e59783c514cd053e2e286430141014e26b80530f7d052693b8899054d00460a48713123a388c0238223239e0bc4112801082931c1c023413f84420c1209dc32d1ae504e610c82ac81e30bdc2a340bb8d2602ea01fd055007e03c209bcaff03a6294a016c705005901ae172806a805f41642094021805e0082002c6b3000904d6387815e824b1cf40924123865a238a090c225069d047e19883608233174425d403d865e00f2088c8851182179c80d40e38e0a28c2048c09101c6041e14e8d5c8083041c02080e2820f038c3318911044a044484785fa8123038c0838091023e040c3488b3b0e561d246e981191661047e33180e28233001c5908a5901c61d248cc8b3506be2c4a088c31d01c50246071831d01222cc452c811101c60c441f783de8123296408880071642038c18e809107be13445894111800e074c5904107800e2c8452c80e303a615cc0838b0104f20d642c686f307be380c081410794b2001c590810707be16342ab8b00820f14e4071c007167a038c59e8b21005629640e9800b1662149c2d18b12820730ec0588479000e31c45fb8749065a2cdc65f921f0f561d9c16988c91fb640ba080c3350f2103f632b807081e319747c8908f0599004618c8010809f090c02740ed8e96094486140e9863a0c2a073c31d033503862e382c681bb0b4c1cf40d58ba24382067c255148a17b2066c66313e1032e76786008177099c1e140b98d26186205bc701213d02be03c8b53079a2cf2055c30107060b3a04cc5d701a9025e0bd8c1880330b8c10e8003076a00641c140918a62114a047c7030b1a1bd49da407f83b606c490a840b1db501ce1bf93ee80c7075486c80f306a1017e08f871a80bb1274231405186de1402014c0291c51013e1188000809b4d241b1808e809712646f6404984860002022c165019900fe210862e807b172434d8022802300441a7402d86660b6c84f40238d26099c17c82828007281c3188003269200b2001c0230746000c1c140238c62008c6ec802d84420a2c19d8413011d008e001805112c1000e1d68002802b0c64008c035005a17ea001c537026a12d4008850f00060f8c6ec8035017207fc6da86f70dd61cf408c877d0eb9004636e85fe800704d46c585fe8003005474a800107ee3f2401f914901da01cc3ba88350006089a000c0151d2a01148a1800108224522000c049229a008c0229143002a3a540088001007a4af43b8856e8003008c0228fc92286452c261801502aa04d409b8003228e01248a6847d06e63a5401f8001216e0e644088819101e1dd422180cb0fc6150c83481611ebd01260118015002214142798154804745240019147008a450c00a8e95265e1dac3b6880f004613d42c4914c808b00441bc804509b20fb40b59140808b012400a91490022011405d91510096452c2d8914d0a0a0552025c0151d2a45240768003228e11fc7e4805d0022000485b8101144213ec8a69021007a04140d793831f32143415782b5228244cc89c83570a220bd492881e6809345240088045002a3a546d491ef07be187c30b841b019e452a022d149229e005474a8011083a0f7c0229021068e13ec0e1914c808b005474a914f083a3f2401f80ed00e61dac9bc8011024e1c640d7914d1442055200ac01102a600548a591490022000c8a38fc9228601341b9840d09860e6440a8811102e150c407884703da19b4022842b229e004c29684d9059101160018422802b00041ed4011802a00448a28001216e000c8a38fc9229204ec74a80fd007e03b404c4015a292451400a914b0022000485b813b1d2a10247e4803f0366136407680730a321db49a381390206048a00ac001216e04fc008d145000242dc8108011002a137c0a4914a802b00448108003228e451400a91f7000242dc0a4914b0802452200acfc9020a000c8a3837708f6040440e88211aa64af422282170f0245348349141011a0f2445c88de80233a5407e8fc9007e000c8a3914508f645240768fa680030a7c13a914d0022000400a804501fa351c7af4015802a4532022c16d1f91005600191470022451423d8377002a0114418914901e2489a022cd530006451c28484428047354c0224015802245140019147002a3f22000c011228a000c8a38fc907ee0004011801589b213dc8fb8015204100061fb8003228e00448a2837708f6))) (q (ReplayFast.packedGroup 6 0xfc015852301961be406b8699007e00ac36184eb05a604dc78940cb808e37641c685d1007e00ac065804114ae2cac2b9852b0c8a4c5c4c2889f036e166422880bd164a099459340cb81962f84076cc73221a3092065c65127f2227c3fb80470ba2032c0d886991c521a1c4c28c9108823abc0db40cb807e00ac32893f9113e166429580ed0106032a076c0471bb20e342e88a810ae626140db8829017a2f941328be6819719441788047025637642e8826f04121f9411882fd04ba3f4c8bd80cb05a6052c0a6810511fe045435281aa80c305b403086bf0d32045402080ed1655045608a81b198e619446c4416d80c21afc34c80d702da00b46c481a38c8e19445d2416d8df200fc01580c3022a2fe45468b750a560e4208ac6471b1103ce295857303a624f42e094191e261a5c07989390345035e02080d7161603b6322852b2641035e295811480c301842e886bf0d323764137930f007e01e406b803f005605fc0768b0f02aa3c34464880d0a2a0d32076c03f02fe03b453e8b79244a249a076c2db016d035e2e8858b007e31dc5978bef0c92163c1188ea500ff10148bc4061807e00ac023807900c21bd403f8ab3173631dc5978bef19421924320886f0a0501fe03084bd002e00fc02380790e0200ac0bf930f086e0cec03f81bd038101fe3a180b711860b6c3f983b717150186023803f0ede06dc603823b169200b45da403f807e198c076403f83aa0ce43a486630fb200fc0b6806103624c3c06b941b00fe024418e82be83ab198c3a486c6807f00fc69141cb835e069a0e2c0790d3649a411d8d0100ea2b920d4c1a902a9070e0d78010835301e41188bef03a62a420b0c52b0a4a33620a0c72d035104fe0a08ced02c2289411084af06ea01e418e813e8283050464481c30d2233c43958c0d004a01e40e28d5d11923144567880d1165071626d908319cd070e60681c3260e050464486f3004a078c1e2807924222b3a0e1cc0d0282322437988c9101a00944938079159e48446288ce7065a146a0b0c16100f207146768bbb0386248c3de41c59776058403c8b4f0df2070c40493f524ea4bcc38b83df0a4e134c66641c3969e05042a38c8882c32eec0b08acf028232241998b4f05b6303489d921103c505865a78c0d028232240e99419100a49ec40382db0666039c666913b0dea078c32084db19e105060b0870700f233342938ddb038633b4178821d044a001c5128c0d0e22071467885d100ba339c0a08370838b01e466681c319da12bc5dd88ed18a1070e0128078838308d410a41bda11e09f20dbc1b70367320c0d98c7f184e2c8c8868be2836f06cc63f81b7164506e617c82b0836f05ac5f141b388f206cc63e8c830cae011c77480708367009464141b19a3e1e1c3024011802234c20d5c01106b9069e0088c64834700440e241a1802250c20a4c88b0291066e062830705264c4a0c9c5fb043e0c2a0c5c1290c1d062624d858d1109044617c86f30e0a126c2c693ef0a32044409840cf8d221a6c06741878b9a061c73b40e79476039a06ac65f01a9007e00f801482f71d247ff416d8cd23ff20b5c23102cb0c74024414586320122084c31b013e0122065d02b028a45ea044c4cd000d021e199814e810b0cdc0a740838b221a8c2fb40818ae6072c2c985bc80a3004426284a1093e4d6a008c0510022059404188c1262a227c4038ddb0b663932028c0850ffe1ec404188c10022259c7868699113e05949fc80251b2626ac46e863d00a217448e280cb1dee0202042c083113e0594008896727f218f44608f0d0d32201c028808502d617448e280cb1dee020449388dc8103020c44f816524e6145c04085e30a4e2672042c083113e05949fc864d120d020e3fc8165010612bc044816a810702143ee801102ca020c04382f1041204244a086bb120d04263fc8189002102260128164810b02243fc87dd0022020c084897d002202140438ead120d042604287f90022021c756894081131fe40b5405182ca00441a280468023059402880890022004c0b68f0913010046008816502120224028801102ca4fe431e80d50aa6264449040d58e9a210a044c08900a205944c8855320aa0eb40c5408982f601440b2808912364fe46ed8d83002614ac48a80d50121062e0b286f902ca1c5c4c8863d002601c42a9417b825200420b6c01102120592028c01102da04a444f87f702ca02140448109145a3524028416b930205ac4d5416d913e059425787f70ff21f74042808902da153c09489a482db059400382f1041205b40b5893a82db020c043832f052a0b4c3a6867a82d702140438d5a80a31c1c502401182ca00440b6820905e20592008c05111c205943898089010e05ac4ec801302f62734008889f268200ac33f8ee90aa500460b280130e36149c00892fb138505ee727887d1bed05ae0b2816b02db00944e6416b80a2006c4704051921605940408085011205ac4e682f1095e08741128209128a0cdc2b9816d0d2627642e884f1138249d4328889f0fee153c02889c882db05943788083010e3ee20b5c18100ae05960b5816d02ca23ac0bd88d682cb05ac0b2818b066a27240bd896a831705ac0b28193139225ac0ab899282d7062c0b6816b0af23a2a0c9c1d3209a364a0c5c16d11f205944f08d930f5a4f244dc816513c2062604280871d59) (q (ReplayFast.packedGroup 6 0x27c544800f0172012204fc041013e0c7400380450aea02ac06880f30e920d546428187001e3242079c7050aea193c1c99047241e201c40488630b321fcc73b84c9098a046c08e86d30dae127c2f88313062a082c0e140d18156010418e800717ce1d245eb83551c9a3024274880a8157010404f8393063a039c00381d30e920d54055883724f6001c2a8409f81ce001c041804515aa323c06881d3000e323c6098b550dea0d649078807101220143fc87f324f63c3462b92eb243e027c67b40838672005401f8bc515b62d640408041000e306464a802d2202151c36d81d3090a3c0c403880910161fcc42e8dff19b2058437a90d90c82125468080fd00f20bfc90e86a5061e0bec0e540818cca281c2788ee9075a423c2e8838704022492037cb5518ae2efc1658c8e802b015c03780151826020462b401585e20894017810302420054079406f80ae020c3788b1715e62c1c5aa82f90a66416c5ab85d109e201ba081c06f09dd03ce1de804681e30be437c87fb10024fd43f988c91bb61c5c9838517022e18f42c1861d19c9027e13186990cde4c7467c4083895e015c6098c5716aa020603882f9221a001c6bf8cf719ca305c1f38cd30a4e1da47db8583024e2332037c0070082011403080fd0c7a01bc5938a5f099e2c1a037c4af27f222a4406806f15122f9c0ae8b7080df0bc410484af008a027c03782db099e29d2037c04505e2082404f93f9114e217445287cd113e16642578aab1726271c8328c9105aa0b7430c852b01060204118828904be01bc00581b701e2131402886d30dae07d2078d3f9113a1fbc45288730df20ffc1fa8614813f4fe4454880d04ba0d2476e404583fa03c41988b171856011462e8109013e0e5c5eb404581e20cc4022805718ad03c60fe804515562b54078805715b503c652f8109013e2a2405cc23115ad01160fe80b9095e088407883311556011456d40f19856011462e40b98172151453a40b9865e0cdc54d40958cda004c19780b880e301c402b81fb00e2015c02386ff012a325c2eb82a50d5238a41fe8c8f13121c5a04ac07100ae2ca48868c2c80e3025402380f30206155c023809501e6040c49386ff100a442c31e80570e2601c4078806680e301c42c1880927ea49cc28b861d100a49ec02b84db1eb1040e02b8add0bae0ff415281ee812b1bfc02b80f30c8e025453040f380ae1bfc02387171d622274454927b101a249c2c484db15a9025619a80f303a6411c9078807101220143d787f324f61d0c30586a50d461124187908b05f613740d785270b12069c097879b26be05bc3f6818f012a04b2079c3351ca903c63898add066a074c36d8e5319da305c93540d78462051205dc00700fe2cba058d277263902468e78368810f056c8cd40658dea16240434041808211e4058404180822fe40038c7300ca040c3798705017602441968c3c817701045fc80b10d2233143958e8b1aba30f42bc8abd02ae32ea048c041016223941e28cbb24222af2032c03f0161010600381050082230485f404180820aac058803f02061bcc03280bb0c0e21fc34880f2808302c490880d717ea16240588041020a1a6c3038091007e040c32185c5029203c4399870110f608140998d5c820b02c4303806501e702440b58bfa81e3024406b806517f6172402080bb016200fc0818643032d019603280b10e561d2494a800723322a945f081591849021e24e888480cb0244395860701621d24078823117a64a548cc825b15062fd41af8bf0808302c401f80410176181c05881030122021c0b58b6a8083001c0208103171a02ec0488065029d010630380b1008205ac5f040f182ca02c205dc569016202ec06b800716d60cec3a4873f00db1b9c0b3806d09f1035e048860702d602c205dc0bb012202c401f810301e20eba05dc091016202ec01f8102817722dc20a88610fde487c0038c24816302ec27780d7016103b624e858907aa02f206bc0bb000e035c5f0804100c2195c07640d781760104257802b00c218f49fc88a9101a035a030c4af000e01c403040d78a8e0452065c589220102ee05d8ba9000e024463b8bfd05b600b42a38699100e1fe462080b10f3e044c13191c5199102ee19c80b0815706dc11981d10989025e04b8c2280b3016437a8f910412195c89083cb01ae2d245da80bb1899016682a8f9100b20e3432b821d0156032c1e58016815744842e78ee90796423c06b869312ca2ea448b8bb5015607340398bc5177a1c3c1b840d7a11e44845e78b65149e440407a80ab0076228425a872d092d032e06b83330196465a06bcf91043a195c8908345078a29f4015813d047a04c45de40cb8666225c39b93c9101a3c042a38b1e80ff01e4587807f019a0ce457d80cb16b22c7c01e811916c9032e1a2815506da234a03fc079050e2bec03f833311aa005c5a486f521420ef45b2407f850e00ac03c8afb068a05545338b0f124e155c95288050b121a6c93d8b5909b62d92030c0610e7a00fc01585e1008e1be417885d11bb204ac13780cb01ae041497988a9101a151c37c92f31152203445287cd0412068c08a80c322d201fc12f40c3a5e622a440688a710ba011c336813701862dd45348081010608bc079413784621e8c25f8a78822b249c537410585e2089410e802f0a2e1efc48b90e30f7a151a06bc0410a56) (ReplayFast.packedGroup 6 0x1744278802e814b020401740a387e2348496b409b8abe0052045c71f0029015e4fc802e809f015c0388be8806f318c01b8c9b000e2d7c027808b063214dc60f82f9008a0f9c2ef826d25ea049c04d408b983e013c0d68015006e326c631870719be0d4c07b8ae0809f00dc0948c9a808b013c03c4037806e028c5704037808a177c2ab8c1e804300dc0104045868a0344631804519de0ca4268404598c6022c5e583450089022e1a28c6301a22b8419488b3100e022c0b980b919bd022e1a28c6301a22b84459880524f6201c3fc83350af2029468280d50da2022c3a283a11d59035693683250cde056c86b874681a303dc64d80a381a2028c29a8cef09a2318a068c0f71796011463140b7854e09cc07240a3983e318c05b8345008a2f2c06880150af612c405185830ac2056c0be40a3a60e028c82340d1868a01145e580b70b12030e29a9046816f0cb463140b182520052045cc9b1a0a098c12c808b002a02c419680c3016e0b4ca0a839f213e201c677866f10fe4bec22540c39936098c058832d15c20ca44598895100e19bc43f844b0173048c60f40b784c6266412c40a3838e23043fc80a281630bac00b92fb19de03744cc408b8a86096464d832d0bbe1d1446088c90116203457080a78a6a3932022cc9b06660a045af82db0a8e0e7c403880519de1fe493d80a701620c7c43f804515c102c664d8b5f0a8e201493d88070ff20b6c1cf8cef050227fc8dc80ab896249346f6815b0b060a62053cc9b0d921b2c225874524da12a42c185df1bda0962051c07d183d027e5f28099013e11e409f409f964a08c4303816501333234023802f004a321c2e8802509e2321a030c4af004a321a02ec56b250a42642de40438af20052017c08f0086002c017404389de023c31e8060805f4fe444e927b011e00bc27785d1000e026400a804300ba06da021c08f09de00bc9fc889d24f6026400a85d10e260104021802b0a56229c42e805d0b121c5452d409985e209c46fe4043a7f222a4406808f095e0bc427786f90e26001c10485d10bc2010401580fd00c2086c02180150a8e14ac9fc889d0fde49ec061825d05c20b6404c805d16d902669838f0d25a212142cb859b061e0bec0d3408f804a00f202fd043050900f601e8007008e1c4c051805f0132023c3ab86f90a2e1c5c44e927b013e3c1c0e391ab014d027e0038713008e028c04c805f011e2f64196828c811f01c454581d3011d026602f80070e26011c05193f9113a22a493d880d0156103c584405f800e1c4c02380a3007a2fa403892fb00be321a01ec007008e19b43898041014602640c0809f036e2fa459485290dfe4fe444f889d0ff216643f78ddf254630b434c848505f20e9c90f8341035e325c98e803d04c61cd4195810b0d4e221c2c49290813f001c02080470e26028c04f86ff0e2e227493d80470157420c26d8014814f4c1c9f78589189e029400a409f8132011c6008b0927f214a4454880d021a377c951834b0692151c2c18699038e0b4c5b982a10b12029c00a4099808e19b40388a8b12fe2fa46008b090aea0cd49fc8529259622a4406808f039e07246ef92a30692151c24282b50eb60682047c0710df22a2c0808be88097160c025801480e71d34177846d11ee0052037c62b016101ae03580b0808b4bec00b4023833a344415440158046041c00a4023808a008c00a8047011e13f46098c5700de33dc8868b5480df008c0478045008e01cc140801509fa01bc9fc863d1826315c17c912507a61aa43d385d704c6351419180f11ff101ce0398099011e008c2578c5680e7008c0228047002a0264047809f00e6304c6bf8ce516aa4bec8868cd319ee149c1b3409f811e011419c8c8e8133023c0118045008e005427e8bbe80df22a4406804500dd023e0128022808b011400a80898056020e3a6815080e712bc011404581ee005201ed3f9113e1fe46c4804525d5008e00a8c5d004633ec27e802b06720ec42a58d0109e22f1466c801700f21a4c133869b01de093c37a83dc8047317400a85811832008c64a803d178a02b403983b302b6067a039c015007a14d45e2403d98ba008c64a8c19007a044c9378d0104c60f4c03c841516b100f63fc88070a8e2d62011cc5d183200542c0874d062e34042e3886d178a0cbc01e802300f21a647ef800680930e4c02040458d32026200ac015063a00540248555002a01248b28015008a2f9c593816b1921011600a8049008a39643d282d30d3201cc7f68c1480e7011405b4015802a41ec0398c95010633ec3798b59009201140448bc50d2a083c0a7889100f21f7c047826318ba099c1e98d00811f0a5c169874d1fc9022600a8073192a020c67d804901121a4468080d505fe0512044c01520f601cc64a80450e0e3364044808f19d5022600a8c5d002a28dc022808319f62b6c83d804900e6325437987070632064c07f8c19112e212498f8089038901ce00a8b59010633ec3798adb009201140e983c50d2234044fc8cd907de0d2c6758809100a0a943f9887124f601e43808c1905fe142c2338431061d012602080150092020c67d8007192a306456d804500e6336433a86db19d501ce5ac852503a603ca024c0410092149418e80e700e5012618e80e7009201ce0078b4117fe05ac66a4049863a0104024874906aa01cc5a54049863a)))) (q (q (ReplayFast.packedGroup 6 0x149425e80170e0a4c1c3668a311182231c085805b034a060c2cc84e9098e02a436b84a1093e0e54158826d04560042059c047010604049839101118203fc2cc80a906720e4c01b40a98a4a12f400b92cf017a131426486cf0dae28c40c18d8504da011a052c07b0206155c048407f886a0794020405580fe016a022c1b7078a00ba01dc00705de1d3401d8025008a015405281b51b65029601d8025008a01540ee836a80ab429c0b840458076009418b90a705de1d3436280c9024900ee70380370e9a0bbc363863d099a1b141cd88c510da00ec06c8e7d0922084c00a89ef00f100ee26682ef0e9a1b143368389032900a60ba8014804b0094022802909da03e2012c02501f200a6076802901e6155c01d8116804b02a4022853d006e04843798025002a02942b5816c804b011429e81210152011429e80370de602940b68045005203cc01280ed220216bc0914045805203cc0728045002a04bc07880a9024215e405280dd0056152c26a80cd1b32281c03c846f0baa015438080b31c3a160c3a288c9101a059a06ec045002a029401480f301f2074c26880dd023e03b2078c0ed025e1cc43998045002a03c401480f302d603e42bd8141014a00dc088853501ba059444783b282d703b40228015005203cc2ab803b8076047e01480f30aae160c82880a502b6047a097c0f10dea00a4097816b01e504be09780a901e21bd401480f3002e40d4012416d805203cc199887f100e059e1658024825f005c078802901e602940978045002a15ec37a8023912e4a6c6b993c905a6071c0568022808b03c4022816682d70f1407c41678dea00a40768705025e2392022c543022e03c424e80450242059c9288441133e214474c80ec82cf1ccc2a18117005203cc07c81d301da0596014904701e5011619c8543022e02a401480f3004a440407640098012011201bc009006d02ee00480ba82c300241fd40978012025a02cc00900b1057600481a882b300241c5415580120d9203fc00900fd054e0048f8082a300240aa414b8012054a026c009009902be00480ae80f3002403c4145801207c209fc009067d00ee004803a827b00241dd4137801224a2099c009058504c6004817e825f002413d412d8012415a094c0090475048600489fe823b002411e411b8012093a08cc009037d045e00488a0822b0024920410d801241ea085c00913b904260048cd0820f0024608410580123152081c009186504060048a6681ff002453e40f980122b92079c009194103c60048ce281db002461140e58012293a06ec00919e9035e0048bee8173002460340b7801224c2058c009176902ae0048b9a815300245e740a5801231a204ac009171502460048bde811f0024626408580122de2041c009156501ee0048aa280e7002458f407180122ef2030c00916a501760048afa80b70024597405780122c3a027c00915a5011e0048a90807b00245a4402f80122b2a014c0090052381c01780f715c900be0048c69025200540ab8c22805300240148ae5000e2f3c634832f0e0e338c17986f5005e27fc01e8c230e0a04c498f93b519ea1a642c185370c3500f6004802f006e00a438382f315ca2d945e7808500f100be004831916ca0ae40228c22805300245b28007149e0c6497a80f7184624b402283e10cb609aa012c00916c9006e70e8014802712ac00a4009805212bc0238029002600f400d8025005e013c39e8149017e015c19d8d7f00e2149c02e8ddf254600542c186990542016c10f807b0012092c0308c4f092601ca038c02f008e00a4027873d017e03e401e801b004a0ee4623405d9bb6229c42e889f0fee013c39e80470b12127402e404f808e3bf400940098af60024151844d016d00a60418071008e004c395801b004a00a45ec804f11522034165843b17d100a6038808f008e00f400980250e26024451e8d7f027e0df493587692546162434c8015015200a2048c08300e2011c00d802513224434454880d0a8e03dc616408380e200f400d802508c22f1a038c0b90025015e07b8046809f00f400d80251322306a01ac035024222aa023c0e5005e00f400d802513f2011c323804e808f00bc4fc803d004a011c027cadd1836336c04a8070808f00949fc802f13f2011c5458c010db2015c058804e808f00f400d80d700e100f606e8025007a004c38989f9008e02446ed889f0fee020c11487a68107005c2208455002a3d6415e4073804a1302023c013054a00ba009c047002612bc0178083014901a64a7843e802700bc4fc80ab00e601a40098025002e03b421e861881db004c00b80250c3214746f180b0815701cc03489d712ee011c04ac12900ae0052039c04705de1d3400993f9113a49ec2369199002901a607b804680af149c6ed88a710ba227c3fb85990a0d006e02b8025002e03c400d8a6116322d0c29380250df24bcc454880d113a49ec44f87f70b321fe403992cb01da00540948b29262a39342c189cb038e14fc055806880e71be4979889d24f60094196832f165201cc57a401b81e20254017801b09e203bc0234095895e00bc00b8a5514a202541de8a6481e3060401280f101ca2c62078c02501e2149c0798ddb113e22a43fb880d00ea22cc00a8129165103ce0c080e481e306040128b4301cb00bc257808081bb3ba401740d58b06034620f80148173) (q (ReplayFast.packedGroup 6 0x5443f80e113aa1fc4403820900360c2437686e100ed005601285c70dea0404099832d0b0202fc02d80d70e0a0be4067818900f20264085870f00ee082410c821f1ad6218493d87ef260e0054189401b8296093412b941501ae1c1484540158b06049c00d80f8802304740018017002202c437a887f112e201c46093c9010a4c1c9f7816f2106160c038858102160254519801480230074008803d00ae009447680728023004400e8017000640d437a844b017200b402c8128803b005c008811d00060074058803d00561b24365844b09fa0ef405980fd009a02e2015c03d000640d200ec017023a000c37a802b002e000c08e86f5112e212403c8701005e017401f803709fa174400e8447006500fe38086f51122219c02581f2805f01e438080170006047437a887f100e00440178037007e012e1c688e502d900fe00b811d029e17140088003058e083410880b70e021bd4457883d10fe230442c880700ae1d1478680f30b22164c352806300a100be27e83bd017602cca0c4011800606dc00b86f5023a225c9e4887f0fe2016c00880d680574b5c2eb81670245004608e81030156487c08992eb00f2257c0124003800600dc3488025007e1cac034803f0076013c00180370d22009400881b7005e02e40ab85570db6160c0688108802300fc01d804f0056000c01b8691009204bc01287310096035c06c801101c5012e012804b012e011c0b180f080971cc43998065107e232405e84c500964c1a032c2f9101a1d9c4008e4d25a24bac4af815c807f013c0158003006e1a4401286950e6202c448b804900ca4b5c03c85c50e0201ac12480710e0200fa035c2f90109019622081d90245013e00180370d2a0254015808f025e000c01b80490d22009404881cd0246013c928807a809f00ec047802b025e02440018037009207340818691004a01ac06a86cc8057013c00180370d2a0254058802b00e21cc439981110109013e0158003006e1a44012803b009e019403d806b820a1c0c0818731027a054c0e98a3080cb023c928813d0522048a027c02b000600dc34880250e621ccc0328169008e013c088802e80d3160494a80ad01d5019601d802b000600dc0328069036e1b6c05c40698d221cc439982b70222025a032c03b23ce000c01b8691004a1cbc084809f020e0d7c17c8043024605dc96b809300f206442e2815b028a04b42c188848057000c01b8691004a01a401d833b054a01e438081490056010c068811719d201ac08d844d0d5a09cc168402b8e6600ac08180910b12030c052402b80f200ac17c80b901ae27bc08a88c9008e2034053402b800600dc2e28691004a01fc0158065017101fe032803c80d7048c0688997013501a600180370d22009415280790e02171434a8095007f021402e802b85f21cbc3998231243e0ac43f8858305360342001c00300d601fc003833900d203f4015803f0102040c041815701ad02060408547100e032c3fb80b9008e01d40484081816202541af80fe80d30ce439980250d260254055805d010a02a438282f900b201360868448805717440194003811201ac27e804d00561354066800301ea392c034892e80d701ac012869301a6007600e8339016201c405483ee80ff0eb4040866513350076015858109aa03342a5801d0eba0b1492d814d00fd034e01d800709e203bc040406b877a150471183390062028c00380fd00d600fc19d807922ae485c1188137020d00ce08580328073056c069812b021e00e20bbc04308d505d61f3826a82e7042c00a41718b8e00920b7c0ff124e02aa0b6c043024611920b5c0ab0aae0212070c0e1004903c62b58589065a03c44e9811f8d9e37c208ac15706be035a086c23100f1034e08a811f0255026e08b811b0c7101be086809a80ab4b5c1e9826100de42a2019c1230086034c095809b006605da01fc03f00a9059e44b8849088e3abc380844125ae01e209ac58d026a1c52020c40300810596202804082a310440204141880e010209fc64f008104de1e68040826b147c020412f8a4a010200ac561002904b62b180148257159400a41258ace0052091c4550029047e22c80148237167400a41178b3e005208ac4b70029043e25c8014821b15dc00a410b89620052080c72d0029033e32180ce80071994001401d803a00aa035c06b025500ae01f802a809b416402640f98b7e04d2079c45703ad03c6429854c81db0394983809081cb046c133832681bb0374086873b002d037601b801713f201040868735026e04fc32780dd046e236c0128861094d03762b980468023001c0a88041010604b4072802501ba00dc32780110b1a16cc04f8675036e043c0c6818481cb001c06c8011800e035c0418011002a055c08140dd800e02cc19c86930151004600380d70e0a15e406e8179036e04cc0818745002223c206ec0070082026406e802508aa035c96b810302ba06e206ec12d01ba230446384e90366002c01b86f30d2204cc43f40dda60e035a06cc583022a163420f809e8167001c0a88041067204c405480b30106035c0968705001606dc37a8fbf0e6e22bc460880109d2027c3a28583022a41440ad93e3020502ce0e982db008e44ec2a3858d0b1216bc403804f002a21fc37a92f7005d02a607f81d30155004600380410a4a02cc00880d7066a1c540e993108023) (ReplayFast.packedGroup 5 0x47c949401b800627e433a8071003604dc381885700f249ec96b87450b12048a00ec86910ba2194006813101ba00dc37988f30037000c4fc800d0cea02ac038813501fd005e00189f9002e0504020800313f200dc09f801b000619d4030401b81ba11c200bc01b001a000c4fc857d0cea19ac19d806d0e7e1af4674801d0046005c2cb85091dbe05949144023800615f4674800d0266037401b8005004a03044ea401d93f215f46a38779029a04e4029401b801a04cc06e83c10036007403c401f8006004c2be86f3011604ac2c18123276a1a44012401d806e09ac18482091ee60154012401b801a000c4fc86750c0e04dc057801982920cec9098106800b001400a4017800619d40b040158afa19d40098123004e0046091801300dd0036383800280131634038400380220c2c008800d000e00ec05a80350bca004400a8017001a00ec001844b001201740309131065e01ca004c011002a0064004801b020d0026006874d047e00ec05a800700120f944d0401b801a112c00b803b000644c407b8118803300343a6823f0002112c01b801523ce001c01d8019016201c4042883909361634004830d110a197c4218170803300dc00a801900f2002445b8d29020d006600a800d0e9a08fc00383e5067a197c000844b003200ec05a8035002e000c07b81bb04ee04641e980250316006c13391310209006e8c49071231a462c8c2854904a60494754842903d500660068007007602d401a874d002a005c0aa81590642007c00483830cbe112c13b813d07a60be482d8024802b0034003801f0a6e0054332828b003100560068e05001a00ec05a80f7023200dc0038537003e005c001820911560c1c37686e70dc2005418187d300f21714176843e802b197c0ba401186320036008833908960054081800d01ba04cc03d80031f5500360088015011e160400d80ad001a00840cf821f005217e200dc581015a0244043819e802b004419c8015003604cc225800301ba225c424844b0006011403a851b008d006e00880150672112c01b8003003a06dc06b849d0b120be428d8705110a171c00d8024803b005c0018581065a008a00ac0110672112c01b8003002e00540db813b065a01140e388970b024f2403e80b8802b1bd400880170006005400d887f112e23049e4801d25360b4c04e866d0086025c091828f0ffa086410f8038803b035c06c9306803700440b48132802b1bd400880170006009400a838d0092006c6b68132803721fc44b88c12792006c06b804327de4f8c983809902b6160c0b9401ba5360b4c02184650882105c8188699077e01e200ac0250dea004400b81010006))) (q (ReplayFast.packedGroup 4 0xc4fc857d0cea052c8f3801d027e007c9da8a1b011a03040044005800627e42be8017001a19d400880052602019c252866b2435004e001857d006e19d400d8015024200942e380190202004c7ab9205071a0e948bf83a90b0a0824122805f0be61c44430802724f64fbc0384019800619d4090800d023a00dc37991e711c9005600d8003002a000c33a85890a1227e400b800d0062028c19d9218802b004400a849102bd005e0118017006e000c8bf8019005200ac042874f06120be4001867500e21bcc38193ef0c5a07e446084e31cb60092015c01b002d00a60118017012a006e2768002803301e4001801b000619d403889f900f200dc001867500c2190c006866b0031008e01b800d000619d401480790046027c082835b00c100a6001801705020ea48bf857f07821d3c1848245004e1b7c37286e903d63adc31d90750f11009e10480370502000c2bf800d0cea3d5c902923325f21d4c2df838d08be441c346815b004a35ac430927b279203b407281528047000c00dc9f9026d005e0068017006e1bcc00d8121004602ac1e280fe8047005c00d8121004a00dc2e3800d0262000c4fc80dd0de6052c00ec13f0141006e0068131000627e406e80370cea007400d802300f204dc45b8060804700dc34a86f325ae110409185891a16) (q (ReplayFast.packedGroup 3 0xcec8644001800603ec00384e101be031406380090e3a213c00583070006050c0738d47000e0cec37683d11ef63d3c00691db23a612040008a5d14b6139441c400180024204819822d0ea90036003833b12ea2a1a005cd470192348444d84688013000c00486e1078d002697f8002800b0c74001c0030016000c33a80050b1214244fc857d002e0034256800900420cec90c84a51a420fb484d92d72442036c91880250cee09fc8c94009802600142c4800d006e04c4008869500110046006816b01fd0026001867523ce00142c4801301ba00dc37993b4800b00dc379801301ba00340998005004a1a4444888670b8e) (ReplayFast.packedGroup 2 0xc18e800302f6000c0078001000e3b14002800b23de00248e8400b8002002c7624007800e0cea005d1d302ca475a004c15123ad00168958002800300140018d47000203a40a386a103360662000c0010d420c2a000c0032256213c00080fb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39499 : (runProg 6 (evenMask 217) (s39499,get4 s39499 0) p39499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h74 h76 h84 h90 h91 h93 h94 h102 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39499 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7159 u74 74),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z4560,(R (R Z7761 u28 28) u104 104),(R u65 Z851 65)⟩,⟨Z1823,(R Z5467 u91 91),Z1823,Z1823⟩,⟨(R (R Z2608 u118 118) u122 122),Z6652,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨Z194,Z3811,(R (R Z7353 u28 28) u31 31),Z194⟩,⟨Z1076,(R Z4953 u91 91),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5613,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2758,Z6791,Z2758,Z2758⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4130 u84 84) u91 91),Z7505,(R Z386 u104 104)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5090 u84 84) u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2230,Z5833,Z2230,Z2230⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6871,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z652,(R Z4347 u91 91),(R (R Z7643 u28 28) u31 31),Z652⟩,⟨(R u65 Z1698 65),(R Z5226 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6292,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3380,(R Z7005 u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7217 u28 28),(R u65 Z22 65)⟩,⟨(R u90 Z908 90),Z4602,(R Z7784 u31 31),(R u90 Z908 90)⟩,⟨Z1846,(R Z5501 u91 91),Z1846,Z1846⟩,⟨Z2648,Z6725,Z2648,Z2648⟩⟩,⟨⟨Z287,Z3860,(R Z7383 u104 104),Z287⟩,⟨Z1108,(R Z4975 u93 93),Z1108,Z1108⟩,⟨(R u57 Z2093 57),Z5648,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 Z2840 63),Z6814,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4167 u84 84),Z7546,(R Z462 u12 12)⟩,⟨Z1464,(R Z5115 u84 84),Z1464,Z1464⟩,⟨(R u48 Z2248 48),Z6016,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3118 u122 122),(R Z6888 u74 74),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4386 u93 93),(R Z7689 u28 28),(R (R Z704 u74 74) u94 94)⟩,⟨Z1740,Z5250,Z1740,Z1740⟩,⟨(R (R Z2448 u112 112) u127 127),Z6392,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3428,(R Z7046 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R Z7261 u31 31),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),Z4688,(R Z7818 u104 104),(R Z966 u84 84)⟩,⟨Z1871,(R Z5530 u93 93),Z1871,Z1871⟩,⟨Z2669,Z6750,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z318 71),Z3882,Z7428,(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5000,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2147,Z5694,Z2147,Z2147⟩,⟨(R u120 (R Z2926 u118 118) 120),Z6837,(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4199 u93 93),(R (R Z7588 u28 28) u31 31),(R u76 Z580 76)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5149 u84 84),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2289 u112 112),(R Z6108 u74 74),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6912 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4423,Z7715,(R u71 Z749 71)⟩,⟨Z1765,Z5287,Z1765,Z1765⟩,⟨(R (R u48 Z2480 48) u64 64),Z6472,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3498,(R (R Z7086 u31 31) u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3775,Z7303,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z996 u28 28),(R Z4915 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u102 Z1959 102),(R Z5573 u93 93),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2700,(R Z6770 u31 31),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z335 7),Z4071,(R Z7463 u104 104),(R u7 Z335 7)⟩,⟨Z1199,Z5045,Z1199,Z1199⟩,⟨Z2202,Z5781,Z2202,Z2202⟩,⟨(R u121 Z2957 121),(R Z6854 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z606,Z4246,(R Z7607 u104 104),Z606⟩,⟨Z1651,(R Z5183 u84 84),Z1651,Z1651⟩,⟨Z2344,Z6232,Z2344,Z2344⟩,⟨Z3328,(R Z6962 u31 31),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z796 76),Z4463,(R Z7741 u28 28),(R u76 Z796 76)⟩,⟨Z1794,(R Z5431 u91 91),Z1794,Z1794⟩,⟨Z2560,(R (R Z6552 u28 28) u104 104),Z2560,Z2560⟩,⟨Z3534,(R (R Z7131 u28 28) u74 74),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R (R Z7165 u74 74) u104 104),(R u1 Z7 1)⟩,⟨Z864,Z4570,(R Z7767 u28 28),Z864⟩,⟨Z1827,(R Z5473 u91 91),Z1827,Z1827⟩,⟨Z2619,(R Z6680 u104 104),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,(R Z7358 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1080,(R Z4958 u91 91),Z1080,Z1080⟩,⟨(R u71 Z2018 71),Z5620,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2767 u118 118),(R Z6796 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4136 u84 84) u93 93),Z7516,(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5096 u84 84) u91 91),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2235,(R Z5918 u31 31),Z2235,Z2235⟩,⟨(R u57 Z3034 57),(R Z6875 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z657,(R Z4355 u91 91),(R Z7648 u28 28),Z657⟩,⟨(R u65 Z1704 65),(R Z5231 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6312 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3386,(R Z7011 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R Z7222 u104 104),(R u65 Z26 65)⟩,⟨Z917,Z4614,(R (R Z7788 u31 31) u104 104),Z917⟩,⟨Z1853,(R Z5512 u93 93),Z1853,Z1853⟩,⟨Z2656,Z6730,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z291 102),Z3864,Z7387,(R u102 Z291 102)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4982,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2112 121),Z5667,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 Z2852 120),(R Z6819 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z505,(R Z4172 u84 84),Z7550,Z505⟩,⟨(R Z1472 u61 61),(R Z5121 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2256,Z6044,Z2256,Z2256⟩,⟨(R Z3123 u122 122),(R (R Z6892 u31 31) u74 74),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4398 u93 93),(R Z7693 u28 28),(R u7 Z714 7)⟩,⟨Z1746,Z5256,Z1746,Z1746⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6412 u28 28),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3445,(R Z7050 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7274,(R u1 Z42 1)⟩,⟨Z971,Z4702,Z7828,Z971⟩,⟨Z1897,(R Z5546 u93 93),Z1897,Z1897⟩,⟨Z2676,(R Z6755 u31 31),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z322 71),Z3886,Z7442,(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5017,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,Z5703,Z2162,Z2162⟩,⟨(R u57 Z2933 57),(R Z6841 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4206,(R (R Z7592 u28 28) u104 104),(R u76 Z590 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5155 u84 84),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2310,(R Z6144 u74 74),Z2310,Z2310⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6925,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z761,Z4439,Z7721,Z761⟩,⟨Z1770,Z5299,Z1770,Z1770⟩,⟨(R u57 Z2518 57),Z6492,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,(R (R Z7097 u28 28) u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R Z7322 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R Z4922 u91 91),Z1038,Z1038⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5582 u93 93),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u120 Z2709 120),(R Z6774 u104 104),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u7 Z339 7),Z4088,Z7472,(R u7 Z339 7)⟩,⟨(R u120 Z1212 120),(R (R Z5059 u84 84) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2210,Z5792,Z2210,Z2210⟩,⟨(R u121 Z2961 121),(R Z6858 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,(R (R Z4316 u91 91) u93 93),Z7616,Z620⟩,⟨(R Z1655 u94 94),(R Z5209 u91 91),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2348,Z6245,Z2348,Z2348⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩,⟨⟨Z811,Z4482,(R (R Z7749 u28 28) u104 104),Z811⟩,⟨Z1805,(R Z5437 u91 91),Z1805,Z1805⟩,⟨Z2572,(R Z6576 u31 31),Z2572,Z2572⟩,⟨Z3548,(R (R Z7138 u31 31) u74 74),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,Z7182,(R u1 Z14 1)⟩,⟨Z883,Z4582,(R Z7773 u31 31),Z883⟩,⟨Z1831,(R Z5479 u91 91),Z1831,Z1831⟩,⟨Z2632,Z6708,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,Z7370,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1086,(R Z4964 u91 91),Z1086,Z1086⟩,⟨(R u71 Z2023 71),Z5627,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2777 62),Z6804,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4144 u84 84),(R Z7524 u28 28),(R u65 Z427 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5102 u84 84) u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2239,Z5968,Z2239,Z2239⟩,⟨(R (R Z3069 u91 91) u127 127),Z6879,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z676,(R Z4364 u91 91),(R Z7656 u31 31),Z676⟩,⟨Z1720,Z5238,Z1720,Z1720⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6332 u104 104),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3413,Z7019,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R Z7243 u104 104),(R u65 Z30 65)⟩,⟨Z926,Z4631,(R Z7795 u31 31),Z926⟩,⟨Z1860,(R Z5517 u93 93),Z1860,Z1860⟩,⟨Z2660,(R Z6740 u74 74),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z302 7),Z3874,Z7405,(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),Z4987,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z5674,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 Z2858 120),Z6826,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4181 u84 84),(R Z7559 u104 104),(R Z518 u12 12)⟩,⟨(R u62 Z1510 62),(R Z5128 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2271,Z6060,Z2271,Z2271⟩,⟨(R u62 Z3191 62),(R (R Z6896 u74 74) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4403 u93 93),(R Z7702 u31 31),(R u71 Z733 71)⟩,⟨Z1752,Z5272,Z1752,Z1752⟩,⟨(R u48 Z2459 48),Z6428,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3456,(R (R Z7063 u74 74) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z7279,(R u65 Z64 65)⟩,⟨Z977,(R Z4904 u84 84),(R Z7835 u104 104),Z977⟩,⟨(R u102 Z1902 102),(R Z5554 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2686,(R Z6759 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z327 71),Z3955,(R Z7454 u31 31),(R u71 Z327 71)⟩,⟨Z1177,Z5025,Z1177,Z1177⟩,⟨(R (R Z2185 u74 74) u122 122),Z5759,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z2941 57),(R Z6845 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),Z4224,(R Z7596 u28 28),(R u76 (R Z594 u74 74) 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5161 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2320 u61 61),Z6188,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3318,Z6939,Z3318,Z3318⟩⟩,⟨⟨(R u48 Z773 48),Z4450,(R (R Z7733 u28 28) u31 31),(R u48 Z773 48)⟩,⟨Z1777,(R (R Z5418 u91 91) u93 93),Z1777,Z1777⟩,⟨(R u121 Z2538 121),(R Z6516 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3517,(R (R Z7102 u74 74) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3787,(R Z7333 u28 28),(R Z162 u12 12)⟩,⟨Z1049,Z4927,Z1049,Z1049⟩,⟨Z1977,Z5592,Z1977,Z1977⟩,⟨Z2725,Z6779,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z343 7),Z4102,Z7477,(R u7 Z343 7)⟩,⟨(R u120 Z1224 120),(R Z5064 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2217,Z5807,Z2217,Z2217⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6862,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z626,(R Z4324 u91 91),Z7621,Z626⟩,⟨(R u1 Z1663 1),(R Z5214 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6260 u31 31),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3355,(R (R Z6992 u28 28) u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z828 1),Z4494,(R Z7753 u28 28),(R u1 Z828 1)⟩,⟨Z1815,(R Z5444 u91 91),Z1815,Z1815⟩,⟨Z2584,(R Z6588 u31 31),Z2584,Z2584⟩,⟨Z3574,(R (R Z7143 u31 31) u74 74),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7197 u104 104),(R u1 Z18 1)⟩,⟨(R u90 Z895 90),Z4591,(R Z7779 u31 31),(R u90 Z895 90)⟩,⟨Z1835,(R Z5486 u91 91),Z1835,Z1835⟩,⟨Z2643,(R Z6721 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R Z269 u38 38),Z3841,(R Z7378 u104 104),(R Z269 u38 38)⟩,⟨Z1101,(R Z4970 u93 93),Z1101,Z1101⟩,⟨Z2083,Z5639,Z2083,Z2083⟩,⟨Z2825,Z6810,Z2825,Z2825⟩⟩,⟨⟨(R Z436 u74 74),(R Z4156 u84 84),(R Z7533 u31 31),(R Z436 u74 74)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5109 u84 84) u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u48 Z2243 48),(R Z5996 u31 31),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6884 u74 74),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4376 u93 93),(R Z7673 u104 104),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1734 u38 38),Z5243,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u63 Z2415 63),Z6360,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3422,Z7025,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R (R Z7252 u28 28) u104 104),(R u65 Z34 65)⟩,⟨Z940,Z4674,Z7801,Z940⟩,⟨(R Z1867 u104 104),(R Z5524 u93 93),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2664,(R Z6744 u74 74),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z314 7),Z3878,Z7416,(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),Z4994,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5681,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 Z2911 120),Z6832,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4193 u91 91),(R Z7578 u28 28),(R Z545 u91 91)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5133 u84 84),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R u76 Z2278 76),Z6077,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3195 126),(R Z6900 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4415 u93 93),(R Z7707 u104 104),(R u71 Z742 71)⟩,⟨(R u102 Z1756 102),Z5279,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u48 Z2472 48),(R Z6456 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3472,(R Z7075 u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R Z7297 u28 28),(R u65 Z71 65)⟩,⟨Z986,(R Z4909 u84 84),(R Z7844 u104 104),Z986⟩,⟨Z1914,(R Z5561 u93 93),Z1914,Z1914⟩,⟨Z2694,Z6763,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),(R Z4064 u91 91),(R Z7458 u31 31),(R u71 Z331 71)⟩,⟨Z1187,Z5032,Z1187,Z1187⟩,⟨Z2189,Z5766,Z2189,Z2189⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6850 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),Z4236,(R Z7602 u31 31),(R u76 (R Z598 u74 74) 76)⟩,⟨Z1641,(R Z5170 u84 84),Z1641,Z1641⟩,⟨Z2334,Z6212,Z2334,Z2334⟩,⟨Z3322,(R Z6950 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z785 76),Z4455,(R (R Z7737 u28 28) u31 31),(R u76 Z785 76)⟩,⟨Z1788,(R (R Z5425 u91 91) u93 93),Z1788,Z1788⟩,⟨(R u121 Z2547 121),(R (R Z6536 u28 28) u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R Z7122 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3801,Z7340,(R Z166 u12 12)⟩,⟨Z1072,Z4932,Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z5608,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2740 u61 61),Z6786,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4115,Z7495,(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5069 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z5824,Z2223,Z2223⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6866,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z647,(R Z4336 u91 91),(R Z7625 u104 104),Z647⟩,⟨(R u65 Z1689 65),(R Z5220 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6276 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3373,(R Z6997 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),Z4500,(R Z7757 u28 28),(R u65 Z843 65)⟩,⟨Z1819,(R Z5449 u91 91),Z1819,Z1819⟩,⟨Z2590,Z6616,Z2590,Z2590⟩,⟨Z3591,(R Z7154 u74 74),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7160 u74 74),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z4566,(R (R Z7762 u28 28) u104 104),(R u65 Z853 65)⟩,⟨Z1824,(R Z5468 u91 91),Z1824,Z1824⟩,⟨(R (R Z2611 u118 118) u122 122),Z6660,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3817,(R Z7355 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z4954 u91 91),Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5615,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2761,Z6792,Z2761,Z2761⟩⟩,⟨⟨Z387,(R (R Z4132 u84 84) u91 91),Z7506,Z387⟩,⟨(R u90 Z1316 90),(R (R Z5092 u84 84) u91 91),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2232,Z5855,Z2232,Z2232⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6872,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z653,(R Z4348 u91 91),(R Z7645 u28 28),Z653⟩,⟨(R u65 Z1700 65),(R Z5227 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z6300,Z2401,Z2401⟩,⟨Z3382,(R Z7006 u31 31),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7218 u31 31),(R u65 Z23 65)⟩,⟨Z909,Z4603,(R Z7785 u31 31),Z909⟩,⟨Z1847,(R Z5504 u91 91),Z1847,Z1847⟩,⟨Z2649,(R Z6726 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u102 Z288 102),Z3861,Z7384,(R u102 Z288 102)⟩,⟨Z1114,(R Z4977 u93 93),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z5663,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2842 63),Z6815,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4168 u84 84),(R Z7547 u104 104),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5117 u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2250,Z6020,Z2250,Z2250⟩,⟨(R Z3119 u122 122),(R Z6889 u74 74),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z705,(R Z4388 u93 93),(R Z7690 u28 28),Z705⟩,⟨Z1741,Z5252,Z1741,Z1741⟩,⟨(R Z2449 u112 112),Z6396,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3430,(R Z7047 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7265,(R u1 Z39 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z4694,(R Z7823 u104 104),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1893 u38 38),(R Z5542 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2670,Z6751,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z319 71),Z3883,Z7437,(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5012,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z5696,Z2151,Z2151⟩,⟨(R u120 (R (R Z2927 u104 104) u118 118) 120),Z6838,(R u120 (R (R Z2927 u104 104) u118 118) 120),(R u120 (R (R Z2927 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4200 u93 93),(R Z7589 u28 28),(R u76 Z581 76)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z5151 u84 84),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2295,(R Z6112 u74 74),Z2295,Z2295⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6920,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4431,(R Z7718 u104 104),(R u71 Z751 71)⟩,⟨Z1766,Z5288,Z1766,Z1766⟩,⟨Z2507,(R Z6476 u104 104),Z2507,Z2507⟩,⟨Z3500,(R Z7088 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R Z7311 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z4916 u84 84),Z1023,Z1023⟩,⟨(R u102 Z1968 102),(R Z5575 u93 93),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u120 Z2703 120),Z6771,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4072,Z7468,(R u7 Z336 7)⟩,⟨Z1203,Z5049,Z1203,Z1203⟩,⟨Z2204,Z5784,Z2204,Z2204⟩,⟨(R u121 Z2958 121),(R Z6855 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z609,Z4247,(R Z7613 u104 104),Z609⟩,⟨Z1652,(R Z5185 u84 84),Z1652,Z1652⟩,⟨Z2345,Z6236,Z2345,Z2345⟩,⟨Z3333,Z6965,Z3333,Z3333⟩⟩,⟨⟨Z798,Z4464,(R Z7742 u28 28),Z798⟩,⟨Z1796,(R Z5433 u91 91),Z1796,Z1796⟩,⟨Z2561,(R Z6560 u28 28),Z2561,Z2561⟩,⟨Z3545,(R (R (R Z7132 u28 28) u74 74) u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3618,(R (R Z7166 u74 74) u104 104),(R u1 Z10 1)⟩,⟨Z868,Z4571,(R Z7770 u31 31),Z868⟩,⟨Z1828,(R Z5475 u91 91),Z1828,Z1828⟩,⟨Z2620,(R Z6684 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,(R Z7359 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z4960 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z5621,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2769 u118 118),Z6800,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4139 u84 84),(R Z7517 u104 104),(R u1 Z402 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5097 u84 84) u91 91),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2236,Z5956,Z2236,Z2236⟩,⟨(R u121 Z3046 121),(R Z6876 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z663,(R Z4356 u91 91),(R Z7649 u28 28),Z663⟩,⟨Z1706,(R Z5233 u93 93),Z1706,Z1706⟩,⟨(R u48 Z2406 48),(R Z6316 u31 31),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3388,Z7016,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,Z7225,(R u65 Z27 65)⟩,⟨Z919,Z4616,(R (R Z7789 u31 31) u104 104),Z919⟩,⟨Z1854,(R Z5513 u93 93),Z1854,Z1854⟩,⟨Z2657,(R Z6733 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u102 Z292 102),Z3866,Z7398,(R u102 Z292 102)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4983,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z5668,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u120 Z2854 120),(R Z6820 u31 31),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z512,(R Z4173 u84 84),(R Z7552 u104 104),Z512⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5122 u84 84),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u48 Z2259 48),Z6048,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6893 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4399 u93 93),(R Z7695 u28 28),(R u7 Z716 7)⟩,⟨(R u102 Z1749 102),Z5268,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R Z2453 u127 127),(R Z6416 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3446,(R (R Z7058 u28 28) u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7275,(R u1 Z43 1)⟩,⟨Z973,Z4703,Z7830,Z973⟩,⟨(R u102 Z1898 102),(R Z5547 u93 93),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2680,Z6756,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),(R Z3903 u84 84),(R Z7446 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5019,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z5755,Z2164,Z2164⟩,⟨(R u57 Z2937 57),(R Z6842 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4208,(R Z7593 u28 28),(R u76 Z591 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5157 u84 84),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2316 u61 61),(R Z6148 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3303 126),Z6926,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u48 Z762 48),Z4446,Z7722,(R u48 Z762 48)⟩,⟨Z1771,Z5301,Z1771,Z1771⟩,⟨(R u57 Z2521 57),(R Z6500 u31 31),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3506,(R (R Z7098 u31 31) u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R Z7323 u31 31),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z4923 u93 93),Z1041,Z1041⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5588,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R Z2716 u84 84),Z6776,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4091,(R Z7474 u104 104),(R u7 Z340 7)⟩,⟨(R u120 Z1217 120),(R Z5060 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2212,Z5794,Z2212,Z2212⟩,⟨(R u121 Z2962 121),Z6859,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,(R Z4319 u91 91),(R Z7618 u104 104),Z621⟩,⟨(R Z1656 u94 94),(R Z5210 u91 91),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6248,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3351,(R Z6983 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4484,(R Z7750 u28 28),(R u1 Z814 1)⟩,⟨Z1808,(R Z5438 u91 91),Z1808,Z1808⟩,⟨Z2576,(R Z6577 u31 31),Z2576,Z2576⟩,⟨Z3550,(R (R Z7139 u31 31) u74 74),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7183 u104 104),(R u1 Z15 1)⟩,⟨(R Z885 u26 26),Z4583,(R Z7776 u31 31),(R Z885 u26 26)⟩,⟨Z1832,(R Z5482 u91 91),Z1832,Z1832⟩,⟨Z2635,(R Z6713 u74 74),Z2635,Z2635⟩⟩,⟨⟨Z247,Z3835,Z7371,Z247⟩,⟨Z1088,(R Z4966 u93 93),Z1088,Z1088⟩,⟨(R u48 Z2035 48),Z5628,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u62 Z2781 62),Z6807,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4150 u84 84),(R Z7525 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5103 u84 84) u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2240,Z5976,Z2240,Z2240⟩,⟨Z3071,Z6880,Z3071,Z3071⟩⟩,⟨⟨Z680,(R Z4371 u93 93),(R Z7657 u31 31),Z680⟩,⟨Z1726,Z5239,Z1726,Z1726⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6340,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3415,(R Z7022 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R (R Z7248 u28 28) u31 31),(R u65 Z31 65)⟩,⟨Z928,Z4636,(R Z7798 u104 104),Z928⟩,⟨Z1864,(R Z5519 u93 93),Z1864,Z1864⟩,⟨Z2661,(R Z6741 u74 74),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),Z3875,(R Z7406 u104 104),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z4989,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z5675,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2863,(R Z6829 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z519,(R Z4182 u84 84),(R Z7568 u28 28),Z519⟩,⟨(R u62 Z1515 62),(R Z5129 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u76 Z2272 76),(R Z6064 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3192 62),(R Z6897 u74 74),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4404 u93 93),(R Z7703 u31 31),(R u71 Z736 71)⟩,⟨Z1753,Z5273,Z1753,Z1753⟩,⟨(R u48 Z2461 48),(R Z6432 u104 104),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3469,(R Z7064 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R Z7283 u104 104),(R u65 Z65 65)⟩,⟨Z980,(R (R Z4906 u84 84) u91 91),(R Z7836 u104 104),Z980⟩,⟨(R u102 Z1903 102),(R Z5555 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2689 u56 56),Z6760,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4050 u84 84),(R Z7455 u31 31),(R u71 Z328 71)⟩,⟨Z1182,Z5027,Z1182,Z1182⟩,⟨(R (R Z2186 u74 74) u122 122),Z5762,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z2945 57),(R Z6846 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),Z4232,(R Z7598 u31 31),(R u76 (R Z595 u74 74) 76)⟩,⟨Z1637,(R Z5163 u84 84),Z1637,Z1637⟩,⟨(R Z2321 u61 61),(R Z6196 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,Z6940,Z3319,Z3319⟩⟩,⟨⟨(R u48 Z774 48),Z4451,(R (R Z7734 u28 28) u31 31),(R u48 Z774 48)⟩,⟨Z1779,(R (R Z5419 u91 91) u93 93),Z1779,Z1779⟩,⟨(R u121 Z2541 121),Z6524,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,(R Z7105 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3789,(R Z7334 u31 31),(R Z163 u12 12)⟩,⟨Z1053,Z4928,Z1053,Z1053⟩,⟨(R u7 Z1981 7),Z5593,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2726,Z6780,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z344 7),Z4103,(R Z7481 u104 104),(R u7 Z344 7)⟩,⟨(R u120 Z1228 120),(R Z5065 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2220,Z5809,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6863,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z629,(R Z4330 u91 91),Z7622,Z629⟩,⟨(R u1 Z1666 1),(R Z5216 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6264,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3357,(R Z6994 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z830 1),Z4495,(R (R Z7754 u28 28) u104 104),(R u1 Z830 1)⟩,⟨Z1816,(R Z5445 u91 91),Z1816,Z1816⟩,⟨Z2585,(R Z6592 u31 31),Z2585,Z2585⟩,⟨Z3575,(R Z7145 u74 74),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z7208,(R u65 Z19 65)⟩,⟨Z897,Z4592,(R Z7780 u31 31),Z897⟩,⟨Z1836,(R Z5494 u91 91),Z1836,Z1836⟩,⟨Z2645,(R Z6722 u31 31),Z2645,Z2645⟩⟩,⟨⟨(R Z270 u38 38),Z3854,Z7379,(R Z270 u38 38)⟩,⟨Z1102,(R Z4971 u93 93),Z1102,Z1102⟩,⟨(R u57 Z2086 57),Z5641,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2836 63),Z6811,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z447,(R Z4159 u84 84),(R Z7535 u31 31),Z447⟩,⟨(R u90 Z1433 90),(R (R Z5110 u84 84) u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2244,Z6004,Z2244,Z2244⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6885 u74 74),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4382 u93 93),Z7674,(R (R Z701 u74 74) u94 94)⟩,⟨(R Z1735 u38 38),Z5245,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u63 Z2417 63),(R Z6364 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3424,Z7026,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R Z7254 u28 28),Z35⟩,⟨Z941,Z4675,(R Z7808 u104 104),Z941⟩,⟨Z1868,(R Z5526 u93 93),Z1868,Z1868⟩,⟨Z2665,(R Z6745 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),Z3879,Z7417,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z4996,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2131,Z5682,Z2131,Z2131⟩,⟨(R u120 Z2913 120),Z6833,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4195 u91 91),Z7582,(R u76 Z577 76)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z5134 u84 84),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u76 Z2283 76),Z6080,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3198 126),(R Z6907 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4416 u93 93),Z7712,(R u71 Z745 71)⟩,⟨(R u102 Z1757 102),Z5280,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z6460 u31 31),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3479,(R Z7076 u74 74),Z3479,Z3479⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7298 u31 31),Z88⟩,⟨Z989,(R Z4911 u84 84),(R Z7846 u104 104),Z989⟩,⟨Z1923,(R Z5562 u93 93),Z1923,Z1923⟩,⟨Z2695,Z6764,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z332 71),(R Z4066 u93 93),(R Z7459 u31 31),(R u71 Z332 71)⟩,⟨Z1193,Z5034,Z1193,Z1193⟩,⟨Z2194,Z5774,Z2194,Z2194⟩,⟨(R u121 Z2954 121),(R (R Z6851 u31 31) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z599,Z4237,(R Z7603 u31 31),Z599⟩,⟨Z1642,(R Z5178 u84 84),Z1642,Z1642⟩,⟨Z2336,(R Z6216 u104 104),Z2336,Z2336⟩,⟨Z3323,Z6953,Z3323,Z3323⟩⟩,⟨⟨Z787,Z4456,(R (R Z7738 u28 28) u31 31),Z787⟩,⟨Z1790,(R (R Z5426 u91 91) u93 93),Z1790,Z1790⟩,⟨(R u121 Z2548 121),(R Z6544 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,(R (R Z7123 u74 74) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3803,Z7346,(R u76 Z182 76)⟩,⟨(R Z1073 u93 93),Z4933,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1990 7),Z5609,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2741 u61 61),Z6787,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4116,(R Z7496 u104 104),(R u71 Z365 71)⟩,⟨(R u57 Z1251 57),(R Z5071 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2224,Z5826,Z2224,Z2224⟩,⟨(R u57 Z3020 57),Z6867,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4338 u91 91),Z7628,(R Z649 u93 93)⟩,⟨(R u65 Z1692 65),(R Z5222 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2384 126),Z6281,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,(R Z6999 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),Z4506,(R Z7758 u28 28),(R u65 Z845 65)⟩,⟨Z1820,(R Z5450 u91 91),Z1820,Z1820⟩,⟨Z2596,Z6632,Z2596,Z2596⟩,⟨Z3593,(R Z7155 u74 74),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7162 u74 74),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4567,(R Z7763 u28 28),(R u65 Z854 65)⟩,⟨Z1825,(R Z5469 u91 91),Z1825,Z1825⟩,⟨(R (R Z2612 u118 118) u122 122),Z6664,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3818,(R Z7356 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1078,(R Z4956 u91 91),Z1078,Z1078⟩,⟨(R u7 Z1997 7),Z5617,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2764,Z6793,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4134 u84 84) u93 93),(R Z7513 u31 31),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5093 u84 84) u91 91),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2233,Z5858,Z2233,Z2233⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6873,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z654,(R Z4350 u91 91),(R Z7646 u28 28),Z654⟩,⟨(R u65 Z1701 65),(R Z5229 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 Z2402 48),Z6304,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3384,Z7009,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3651,Z7220,(R u65 Z24 65)⟩,⟨(R u90 Z910 90),Z4604,(R Z7786 u31 31),(R u90 Z910 90)⟩,⟨Z1848,(R Z5509 u93 93),Z1848,Z1848⟩,⟨Z2652,Z6728,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z289 102),Z3862,Z7385,(R u102 Z289 102)⟩,⟨(R Z1123 u94 94),Z4979,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2099 57),Z5664,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 Z2843 63),Z6816,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4170 u84 84),Z7548,(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5118 u84 84),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u48 Z2253 48),(R Z6032 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3120 u122 122),(R Z6890 u74 74),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4391 u93 93),(R Z7691 u28 28),(R u7 Z707 7)⟩,⟨(R u102 Z1743 102),Z5253,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6400,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3441,(R (R Z7048 u74 74) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R Z7267 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z4695,(R Z7825 u104 104),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1894 u38 38),(R Z5543 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2674,Z6753,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z320 71),Z3884,Z7438,(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5013,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2157,Z5698,Z2157,Z2157⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z6839 u28 28) u31 31),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z582 76),Z4203,(R Z7590 u28 28),(R u76 Z582 76)⟩,⟨Z1606,(R Z5152 u84 84),Z1606,Z1606⟩,⟨Z2304,(R Z6124 u74 74),Z2304,Z2304⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6922 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z754,Z4434,Z7719,Z754⟩,⟨Z1767,Z5290,Z1767,Z1767⟩,⟨(R u57 Z2509 57),Z6484,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,(R Z7089 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,Z7314,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1028,(R Z4917 u84 84),Z1028,Z1028⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5577 u93 93),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u120 Z2704 120),Z6772,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4082,(R Z7469 u104 104),(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),Z5052,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2207,Z5790,Z2207,Z2207⟩,⟨(R u121 Z2959 121),Z6856,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z615,Z4248,Z7614,Z615⟩,⟨(R Z1653 u94 94),(R Z5188 u84 84),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2346,Z6240,Z2346,Z2346⟩,⟨Z3337,(R Z6966 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z801 76),Z4474,(R (R Z7743 u28 28) u104 104),(R u76 Z801 76)⟩,⟨Z1797,(R Z5434 u91 91),Z1797,Z1797⟩,⟨Z2563,(R Z6568 u28 28),Z2563,Z2563⟩,⟨Z3546,(R (R Z7133 u28 28) u74 74),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7178 u28 28),(R u1 Z12 1)⟩,⟨Z871,Z4574,(R (R Z7771 u31 31) u104 104),Z871⟩,⟨Z1829,(R Z5476 u91 91),Z1829,Z1829⟩,⟨Z2623,(R Z6688 u104 104),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3825,(R Z7364 u31 31),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1083,(R Z4961 u91 91),Z1083,Z1083⟩,⟨(R u71 Z2021 71),Z5623,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2770 u118 118),(R Z6801 u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4140 u84 84),Z7520,(R u1 Z405 1)⟩,⟨Z1355,(R (R Z5098 u84 84) u91 91),Z1355,Z1355⟩,⟨Z2237,(R Z5960 u74 74),Z2237,Z2237⟩,⟨(R u121 Z3047 121),(R Z6877 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z664,(R Z4362 u91 91),(R Z7650 u28 28),Z664⟩,⟨Z1712,Z5235,Z1712,Z1712⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6324,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3390,(R Z7017 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7232,(R u65 Z28 65)⟩,⟨Z922,Z4627,(R Z7791 u31 31),Z922⟩,⟨Z1858,(R Z5515 u93 93),Z1858,Z1858⟩,⟨Z2658,(R (R Z6738 u28 28) u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u102 Z293 102),Z3868,Z7400,(R u102 Z293 102)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4985,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z5670,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 Z2855 120),Z6823,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4175 u84 84),Z7555,(R Z514 u12 12)⟩,⟨(R u62 Z1504 62),(R Z5123 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2266 u12 12),Z6052,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6894 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4400 u93 93),(R Z7699 u31 31),(R u7 Z720 7)⟩,⟨(R u102 Z1750 102),Z5269,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u48 Z2455 48),Z6424,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3451,(R (R Z7059 u31 31) u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,Z7276,(R u1 Z44 1)⟩,⟨Z974,Z4704,(R Z7833 u104 104),Z974⟩,⟨(R u102 Z1899 102),(R Z5549 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2681,Z6757,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z325 71),Z3923,(R Z7447 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5023,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,Z5756,Z2173,Z2173⟩,⟨(R u57 Z2939 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4216,(R Z7594 u28 28),(R u76 Z592 76)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5159 u84 84),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2318 u61 61),(R Z6160 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6928,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u48 Z768 48),Z4447,(R Z7723 u104 104),(R u48 Z768 48)⟩,⟨Z1773,Z5305,Z1773,Z1773⟩,⟨(R u57 Z2522 57),Z6508,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3512,(R Z7100 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3784,Z7325,Z141⟩,⟨Z1044,Z4924,Z1044,Z1044⟩,⟨(R (R u102 Z1975 102) u118 118),Z5589,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2719,Z6777,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),Z4092,Z7475,(R u7 Z341 7)⟩,⟨Z1222,(R Z5061 u84 84),Z1222,Z1222⟩,⟨Z2213,Z5802,Z2213,Z2213⟩,⟨(R u121 Z2963 121),Z6860,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,(R Z4320 u91 91),Z7619,Z623⟩,⟨(R Z1658 u94 94),(R Z5212 u91 91),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2354 62),Z6252,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3352,Z6986,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),Z4490,(R Z7751 u28 28),(R u1 Z817 1)⟩,⟨Z1813,(R Z5439 u91 91),Z1813,Z1813⟩,⟨Z2581,(R Z6580 u31 31),Z2581,Z2581⟩,⟨Z3551,(R (R (R Z7140 u31 31) u74 74) u104 104),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,Z7195,(R u1 Z16 1)⟩,⟨Z887,Z4584,(R (R Z7777 u31 31) u104 104),Z887⟩,⟨Z1833,(R Z5483 u91 91),Z1833,Z1833⟩,⟨Z2637,Z6715,Z2637,Z2637⟩⟩,⟨⟨Z258,Z3837,(R Z7372 u104 104),Z258⟩,⟨Z1097,(R Z4967 u93 93),Z1097,Z1097⟩,⟨(R u48 Z2048 48),Z5630,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u62 Z2790 62),(R Z6808 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4151 u84 84),(R (R Z7526 u28 28) u104 104),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R Z5105 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2241,Z5984,Z2241,Z2241⟩,⟨(R Z3092 u64 64),Z6881,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z682,(R Z4372 u93 93),(R Z7658 u31 31),Z682⟩,⟨Z1727,Z5241,Z1727,Z1727⟩,⟨Z2412,Z6348,Z2412,Z2412⟩,⟨Z3417,Z7023,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7250 u28 28),(R u65 Z32 65)⟩,⟨Z932,Z4643,Z7799,Z932⟩,⟨(R Z1865 u104 104),(R Z5522 u93 93),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2662,(R Z6742 u74 74),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z305 7),Z3876,Z7412,(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z4992,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z5676,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2877 u127 127),(R Z6830 u31 31),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4183 u84 84),(R Z7569 u31 31),(R u76 Z523 76)⟩,⟨(R u62 Z1516 62),(R Z5130 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2276,(R Z6068 u31 31),Z2276,Z2276⟩,⟨(R u62 Z3193 62),(R Z6898 u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4408 u93 93),Z7705,(R u71 Z739 71)⟩,⟨Z1754,Z5275,Z1754,Z1754⟩,⟨(R u48 Z2463 48),Z6440,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3470,(R Z7069 u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z7284 u104 104),(R u65 Z67 65)⟩,⟨Z982,(R (R Z4907 u84 84) u93 93),Z7837,Z982⟩,⟨(R u102 Z1905 102),(R Z5557 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2691 u56 56),Z6761,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),Z4056,(R (R Z7456 u31 31) u104 104),(R u71 Z329 71)⟩,⟨Z1183,Z5030,Z1183,Z1183⟩,⟨(R (R Z2187 u74 74) u122 122),Z5763,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u57 Z2946 57),(R Z6847 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),Z4234,(R Z7599 u31 31),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1638,(R Z5166 u84 84),Z1638,Z1638⟩,⟨Z2325,(R Z6200 u31 31),Z2325,Z2325⟩,⟨Z3320,(R Z6941 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u48 Z778 48),Z4452,(R (R Z7735 u28 28) u31 31),(R u48 Z778 48)⟩,⟨Z1782,(R (R Z5421 u91 91) u93 93),Z1782,Z1782⟩,⟨(R u121 Z2542 121),Z6528,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,(R Z7111 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,Z3795,Z7337,Z164⟩,⟨Z1056,Z4929,Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5594,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2729,Z6782,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z361 71),Z4108,Z7490,(R u71 Z361 71)⟩,⟨(R Z1229 u84 84),(R Z5067 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2221,Z5812,Z2221,Z2221⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6864 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z632,(R Z4332 u91 91),(R Z7623 u104 104),Z632⟩,⟨(R u1 Z1669 1),(R Z5217 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 Z2367 62),Z6268,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,(R Z6995 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z833,Z4496,(R Z7755 u28 28),Z833⟩,⟨Z1817,(R Z5446 u91 91),Z1817,Z1817⟩,⟨Z2586,(R Z6596 u31 31),Z2586,Z2586⟩,⟨Z3579,(R (R Z7147 u74 74) u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7209,(R u65 Z20 65)⟩,⟨(R u90 Z899 90),Z4598,(R (R Z7782 u31 31) u104 104),(R u90 Z899 90)⟩,⟨Z1837,(R Z5495 u91 91),Z1837,Z1837⟩,⟨Z2646,Z6723,Z2646,Z2646⟩⟩,⟨⟨(R Z271 u38 38),Z3858,Z7380,(R Z271 u38 38)⟩,⟨Z1103,(R Z4973 u93 93),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z5643,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2837,Z6812,Z2837,Z2837⟩⟩,⟨⟨Z458,(R Z4160 u84 84),Z7539,Z458⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5111 u84 84) u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2245,Z6008,Z2245,Z2245⟩,⟨Z3105,(R Z6886 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z702 u94 94),(R Z4383 u93 93),Z7675,(R Z702 u94 94)⟩,⟨(R Z1738 u38 38),Z5248,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2438,(R Z6368 u31 31),Z2438,Z2438⟩,⟨Z3425,(R Z7028 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R Z7258 u31 31),(R u1 Z36 1)⟩,⟨Z943,Z4676,(R Z7810 u104 104),Z943⟩,⟨(R Z1869 u104 104),(R Z5527 u93 93),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,(R Z6746 u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z316 7),Z3880,(R Z7418 u104 104),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z4997,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z5685,Z2136,Z2136⟩,⟨(R u120 Z2922 120),(R Z6834 u104 104),(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4196 u91 91),(R Z7583 u104 104),(R u76 Z578 76)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5136 u84 84),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R u76 Z2284 76),Z6088,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3202 126),(R Z6908 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4421,(R Z7713 u104 104),(R u71 Z746 71)⟩,⟨Z1758,Z5283,Z1758,Z1758⟩,⟨(R (R u48 Z2477 48) u64 64),Z6464,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3489,(R (R Z7077 u74 74) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,Z7300,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u28 28),(R Z4912 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z1955 102),(R Z5564 u93 93),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u120 Z2697 120),Z6766,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4067 u93 93),Z7461,(R u71 Z333 71)⟩,⟨Z1194,Z5042,Z1194,Z1194⟩,⟨Z2196,Z5775,Z2196,Z2196⟩,⟨(R u121 Z2955 121),(R Z6852 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z602,Z4239,Z7605,Z602⟩,⟨Z1649,(R Z5179 u84 84),Z1649,Z1649⟩,⟨Z2339,Z6224,Z2339,Z2339⟩,⟨Z3324,(R Z6954 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z790 76),Z4461,(R (R Z7739 u28 28) u31 31),(R u76 Z790 76)⟩,⟨Z1791,(R (R Z5427 u91 91) u93 93),Z1791,Z1791⟩,⟨(R u121 Z2550 121),(R Z6545 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,(R (R (R Z7128 u28 28) u31 31) u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3805,Z7347,(R u76 Z185 76)⟩,⟨(R Z1074 u93 93),Z4935,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1992 7),Z5611,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2744 u61 61),(R Z6788 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4122 u84 84),Z7499,(R u71 Z366 71)⟩,⟨(R u57 Z1254 57),(R (R (R Z5088 u84 84) u91 91) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2226,Z5828,Z2226,Z2226⟩,⟨(R u57 Z3021 57),(R Z6869 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4340 u91 91),(R Z7634 u31 31),(R Z650 u93 93)⟩,⟨(R u65 Z1694 65),(R Z5223 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6284,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3376,(R Z7002 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z847 65),Z4554,(R (R Z7759 u28 28) u104 104),(R u65 Z847 65)⟩,⟨Z1821,(R Z5452 u91 91),Z1821,Z1821⟩,⟨Z2602,(R Z6636 u104 104),Z2602,Z2602⟩,⟨Z3594,(R Z7156 u74 74),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R (R Z7163 u74 74) u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4568,(R Z7766 u28 28),(R u65 Z856 65)⟩,⟨Z1826,(R Z5471 u91 91),Z1826,Z1826⟩,⟨Z2613,Z6672,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3820,(R (R Z7357 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z4957 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5619,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2766 u118 118),Z6795,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4135 u84 84) u93 93),Z7515,(R u1 Z392 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5094 u84 84) u91 91),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2234,Z5864,Z2234,Z2234⟩,⟨(R u57 Z3033 57),(R Z6874 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z656,(R Z4352 u91 91),(R (R Z7647 u28 28) u104 104),Z656⟩,⟨(R u65 Z1703 65),(R Z5230 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2403 48),Z6308,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3385,Z7010,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,Z7221,(R u65 Z25 65)⟩,⟨(R Z913 u84 84),Z4608,(R (R Z7787 u31 31) u104 104),(R Z913 u84 84)⟩,⟨Z1852,(R Z5511 u93 93),Z1852,Z1852⟩,⟨Z2655,Z6729,Z2655,Z2655⟩⟩,⟨⟨Z290,Z3863,Z7386,Z290⟩,⟨(R (R Z1124 u94 94) u118 118),Z4981,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2100 57),Z5666,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2848 u56 56),Z6817,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z493,(R Z4171 u84 84),Z7549,Z493⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5119 u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u48 Z2254 48),Z6040,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3121 u122 122),(R (R Z6891 u28 28) u74 74),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4392 u93 93),(R (R Z7692 u28 28) u104 104),(R u7 Z710 7)⟩,⟨(R u102 Z1744 102),Z5254,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6404,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3443,(R Z7049 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R Z7273 u104 104),(R u1 Z41 1)⟩,⟨(R Z969 u91 91),Z4696,Z7827,(R Z969 u91 91)⟩,⟨(R Z1895 u38 38),(R Z5545 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2675,(R Z6754 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z321 71),Z3885,(R Z7439 u104 104),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5015,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2159,Z5700,Z2159,Z2159⟩,⟨(R u120 (R (R Z2930 u104 104) u118 118) 120),(R Z6840 u28 28),(R u120 (R (R Z2930 u104 104) u118 118) 120),(R u120 (R (R Z2930 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z589 76),Z4204,(R Z7591 u28 28),(R u76 Z589 76)⟩,⟨Z1620,(R Z5153 u84 84),Z1620,Z1620⟩,⟨Z2308,(R (R Z6136 u31 31) u74 74),Z2308,Z2308⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6923 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z758,Z4437,Z7720,Z758⟩,⟨Z1768,Z5298,Z1768,Z1768⟩,⟨(R u57 Z2512 57),Z6488,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,(R (R Z7090 u74 74) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,Z7316,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z4919 u84 84),Z1032,Z1032⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5579 u93 93),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2706,Z6773,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z338 7),Z4084,Z7471,(R u7 Z338 7)⟩,⟨(R Z1207 u56 56),(R (R Z5058 u84 84) u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2208,Z5791,Z2208,Z2208⟩,⟨(R u121 Z2960 121),Z6857,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z618,(R (R Z4315 u91 91) u93 93),Z7615,Z618⟩,⟨(R Z1654 u94 94),(R (R Z5208 u91 91) u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2347,Z6244,Z2347,Z2347⟩,⟨Z3339,(R Z6973 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R Z808 u112 112),Z4478,(R Z7748 u28 28),(R Z808 u112 112)⟩,⟨Z1799,(R Z5435 u91 91),Z1799,Z1799⟩,⟨Z2566,(R Z6572 u31 31),Z2566,Z2566⟩,⟨Z3547,(R (R Z7134 u28 28) u74 74),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z7181,(R u1 Z13 1)⟩,⟨Z877,Z4576,(R Z7772 u31 31),Z877⟩,⟨Z1830,(R Z5477 u91 91),Z1830,Z1830⟩,⟨Z2630,Z6704,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R Z7366 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1084,(R Z4962 u91 91),Z1084,Z1084⟩,⟨(R u71 Z2022 71),Z5626,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2771,Z6803,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z424 65),(R Z4142 u84 84),(R (R Z7522 u28 28) u31 31),(R u65 Z424 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5100 u84 84) u91 91),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2238,Z5964,Z2238,Z2238⟩,⟨(R u121 Z3058 121),Z6878,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z675,(R Z4363 u91 91),(R Z7654 u31 31),Z675⟩,⟨Z1714,Z5237,Z1714,Z1714⟩,⟨(R u48 Z2408 48),Z6328,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3412,Z7018,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7242,(R u65 Z29 65)⟩,⟨Z924,Z4628,(R Z7792 u31 31),Z924⟩,⟨Z1859,(R Z5516 u93 93),Z1859,Z1859⟩,⟨Z2659,(R (R Z6739 u31 31) u74 74),Z2659,Z2659⟩⟩,⟨⟨Z294,Z3873,Z7404,Z294⟩,⟨Z1129,Z4986,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z5672,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 Z2857 120),(R Z6824 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4176 u84 84),Z7556,(R Z515 u12 12)⟩,⟨(R u62 Z1509 62),(R Z5125 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2270,Z6056,Z2270,Z2270⟩,⟨(R u62 Z3188 62),(R Z6895 u74 74),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4402 u93 93),(R Z7701 u31 31),(R u7 Z723 7)⟩,⟨(R u102 Z1751 102),Z5271,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u48 Z2458 48),Z6425,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3452,(R Z7062 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,(R Z7278 u104 104),(R u65 Z62 65)⟩,⟨Z976,Z4716,(R Z7834 u104 104),Z976⟩,⟨(R u102 Z1900 102),(R Z5553 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2682,Z6758,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z326 71),Z3927,(R (R Z7448 u28 28) u104 104),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5024,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u122 122),Z5757,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2940 57),(R Z6844 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4218,(R Z7595 u28 28),(R u76 (R Z593 u74 74) 76)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5160 u84 84),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2319 u61 61),Z6176,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3317,(R Z6937 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z772,Z4448,(R Z7725 u104 104),Z772⟩,⟨Z1776,Z5308,Z1776,Z1776⟩,⟨(R u121 Z2535 121),Z6512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3515,(R Z7101 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z157,Z3786,Z7326,Z157⟩,⟨Z1046,Z4925,Z1046,Z1046⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5590,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z2723,Z6778,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z342 7),Z4100,Z7476,(R u7 Z342 7)⟩,⟨(R u120 Z1223 120),(R Z5063 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2216,Z5805,Z2216,Z2216⟩,⟨(R (R u121 Z2964 121) u122 122),Z6861,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z625,(R Z4322 u91 91),Z7620,Z625⟩,⟨Z1659,(R Z5213 u91 91),Z1659,Z1659⟩,⟨(R u62 Z2358 62),(R Z6256 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3353,(R Z6987 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z823 1),Z4492,(R Z7752 u28 28),(R u1 Z823 1)⟩,⟨Z1814,(R Z5441 u91 91),Z1814,Z1814⟩,⟨Z2582,(R (R Z6584 u31 31) u104 104),Z2582,Z2582⟩,⟨Z3572,(R (R Z7141 u31 31) u74 74),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,Z7196,(R u1 Z17 1)⟩,⟨(R Z888 u26 26),Z4590,(R Z7778 u31 31),(R Z888 u26 26)⟩,⟨Z1834,(R Z5484 u91 91),Z1834,Z1834⟩,⟨Z2642,Z6716,Z2642,Z2642⟩⟩,⟨⟨Z268,Z3840,Z7377,Z268⟩,⟨Z1098,(R Z4969 u93 93),Z1098,Z1098⟩,⟨(R (R Z2053 u38 38) u56 56),Z5638,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6809 u31 31),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4154 u84 84),(R Z7532 u31 31),(R u65 Z431 65)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5107 u84 84) u93 93),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2242,(R Z5992 u28 28),Z2242,Z2242⟩,⟨(R (R Z3093 u28 28) u64 64),Z6882,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z693,(R Z4374 u93 93),Z7667,Z693⟩,⟨Z1732,Z5242,Z1732,Z1732⟩,⟨(R u63 Z2413 63),Z6356,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3420,Z7024,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,(R Z7251 u28 28),(R u65 Z33 65)⟩,⟨Z938,Z4644,Z7800,Z938⟩,⟨(R Z1866 u104 104),(R Z5523 u93 93),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2663,(R (R Z6743 u74 74) u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z306 7),Z3877,(R Z7413 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z4993,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5678,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2909 120),Z6831,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4184 u84 84),Z7572,(R u76 Z526 76)⟩,⟨(R u62 Z1520 62),(R Z5132 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2277 76),Z6076,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6899 u74 74),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4414 u93 93),Z7706,(R u71 Z740 71)⟩,⟨(R u102 Z1755 102),Z5277,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u48 Z2467 48),Z6452,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3471,(R (R Z7073 u31 31) u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7285 u104 104),(R u65 Z68 65)⟩,⟨Z983,(R Z4908 u84 84),Z7839,Z983⟩,⟨Z1911,(R Z5560 u93 93),Z1911,Z1911⟩,⟨(R u120 Z2693 120),Z6762,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4063 u91 91),(R Z7457 u31 31),(R u71 Z330 71)⟩,⟨Z1184,Z5031,Z1184,Z1184⟩,⟨(R (R Z2188 u74 74) u122 122),Z5764,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u57 Z2947 57),(R Z6849 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z597 76),Z4235,(R Z7601 u31 31),(R u76 Z597 76)⟩,⟨Z1640,(R Z5168 u84 84),Z1640,Z1640⟩,⟨Z2330,Z6208,Z2330,Z2330⟩,⟨Z3321,Z6942,Z3321,Z3321⟩⟩,⟨⟨(R Z779 u12 12),Z4454,(R (R (R Z7736 u28 28) u31 31) u104 104),(R Z779 u12 12)⟩,⟨Z1787,(R (R Z5423 u91 91) u93 93),Z1787,Z1787⟩,⟨(R u121 Z2544 121),Z6532,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3522,(R Z7112 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3799,Z7339,(R Z165 u12 12)⟩,⟨(R Z1070 u93 93),Z4931,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),Z5596,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2735,Z6785,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),Z4114,(R Z7491 u28 28),(R u71 Z362 71)⟩,⟨Z1235,(R Z5068 u84 84),Z1235,Z1235⟩,⟨Z2222,Z5823,Z2222,Z2222⟩,⟨Z3018,Z6865,Z3018,Z3018⟩⟩,⟨⟨(R Z646 u93 93),(R Z4334 u91 91),(R Z7624 u104 104),(R Z646 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5218 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2380 126),Z6272,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,(R (R Z6996 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),Z4498,(R Z7756 u28 28),(R u65 Z840 65)⟩,⟨Z1818,(R Z5448 u91 91),Z1818,Z1818⟩,⟨Z2589,(R Z6600 u31 31),Z2589,Z2589⟩,⟨Z3589,(R (R Z7153 u74 74) u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z7210 u104 104),(R u65 Z21 65)⟩,⟨(R u90 Z907 90),Z4600,(R Z7783 u31 31),(R u90 Z907 90)⟩,⟨Z1838,(R Z5497 u91 91),Z1838,Z1838⟩,⟨Z2647,Z6724,Z2647,Z2647⟩⟩,⟨⟨(R Z272 u38 38),Z3859,Z7381,(R Z272 u38 38)⟩,⟨Z1105,(R Z4974 u93 93),Z1105,Z1105⟩,⟨(R u57 Z2091 57),Z5645,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 Z2839 63),(R Z6813 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4166 u84 84),Z7540,(R (R Z461 u12 12) u26 26)⟩,⟨(R u76 Z1439 76),(R (R Z5113 u84 84) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2247 48),(R Z6012 u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3117,(R Z6887 u74 74),Z3117,Z3117⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4384 u93 93),Z7677,(R (R Z703 u74 74) u94 94)⟩,⟨(R u102 Z1739 102),Z5249,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2440,Z6380,Z2440,Z2440⟩,⟨Z3427,(R Z7029 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R Z7259 u31 31),(R u1 Z37 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4680,Z7813,(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1870 u104 104),(R Z5528 u93 93),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2668,Z6749,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z317 7),Z3881,Z7421,(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z4998,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2141,Z5693,Z2141,Z2141⟩,⟨(R u120 (R (R Z2925 u104 104) u118 118) 120),Z6836,(R u120 (R (R Z2925 u104 104) u118 118) 120),(R u120 (R (R Z2925 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4197 u93 93),Z7586,(R u76 Z579 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5148 u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u76 Z2288 76),(R Z6104 u74 74),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),Z6911,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4422,Z7714,(R u71 Z748 71)⟩,⟨Z1762,Z5286,Z1762,Z1762⟩,⟨(R (R u48 Z2479 48) u64 64),Z6468,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3491,(R Z7078 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,Z7301,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z994 u28 28),(R Z4913 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u102 Z1957 102),(R Z5572 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2698 120),(R Z6769 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z334,(R Z4068 u93 93),Z7462,Z334⟩,⟨Z1196,Z5043,Z1196,Z1196⟩,⟨Z2198,Z5777,Z2198,Z2198⟩,⟨(R u121 Z2956 121),(R Z6853 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z605,Z4240,Z7606,Z605⟩,⟨Z1650,(R Z5181 u84 84),Z1650,Z1650⟩,⟨Z2342,Z6228,Z2342,Z2342⟩,⟨Z3326,(R Z6961 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z795 76),Z4462,(R (R Z7740 u28 28) u31 31),(R u76 Z795 76)⟩,⟨Z1793,(R (R Z5429 u91 91) u93 93),Z1793,Z1793⟩,⟨(R u121 Z2551 121),(R Z6548 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,(R (R Z7130 u28 28) u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3806,Z7349,(R Z190 u84 84)⟩,⟨(R Z1075 u93 93),(R (R Z4952 u91 91) u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1993 7),Z5612,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2745 u61 61),Z6790,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4124 u84 84),(R Z7503 u31 31),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5089 u84 84) u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2228,Z5830,Z2228,Z2228⟩,⟨(R u57 Z3022 57),Z6870,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4345 u91 91),Z7637,(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5225 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),Z6288,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,(R Z7003 u31 31),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z849 65),Z4556,(R (R Z7760 u28 28) u104 104),(R u65 Z849 65)⟩,⟨Z1822,(R Z5465 u91 91),Z1822,Z1822⟩,⟨(R (R Z2607 u118 118) u122 122),Z6644,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3595,(R (R Z7158 u74 74) u104 104),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39499 ok39499)
