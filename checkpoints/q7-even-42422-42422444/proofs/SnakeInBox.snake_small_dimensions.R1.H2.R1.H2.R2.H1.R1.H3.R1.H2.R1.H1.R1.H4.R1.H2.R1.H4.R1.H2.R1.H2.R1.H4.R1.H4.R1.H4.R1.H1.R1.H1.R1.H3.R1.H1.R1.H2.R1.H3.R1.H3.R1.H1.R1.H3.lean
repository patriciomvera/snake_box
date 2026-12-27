import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s29534 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 900803497418096664) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 981879287236100124) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 1035947774485250120) (lf 14161600707) (lf 14161600707)) (node (lf 1892581) (lf 1103475378334548006) (lf 1892581) (lf 1892581))) (node (node (lf 352267) (lf 98961684070411) (lf 352267) (lf 352267)) (node (lf 1368229) (lf 1080949680529866780) (lf 1368229) (lf 1368229)) (node (lf 129207314784459) (lf 17047568468) (lf 129207314784459) (lf 129207314784459)) (node (lf 141303419363537) (lf 7305541231908302716936) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812111379) (lf 123151745449995) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 819754096281436212) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 16443031590) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260681) (lf 828759097855049740) (lf 3260681) (lf 3260681))) (node (node (lf 6789122479188201341064) (lf 8412417942723020161048) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107974297) (lf 981894682143948854) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410617757850) (lf 1103489670777962516) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195205) (lf 7305793452179133595690) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 819740903416971292) (lf 1335435) (lf 1335435)) (node (lf 123708011454609) (lf 8855247889082935050268) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 139651399483464) (lf 125907840311491) (lf 125907840311491)) (node (lf 129207851638955) (lf 1103492970789290026) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552868493) (lf 98964099989515) (lf 112711552868493) (lf 112711552868493)) (node (lf 1342097980676988938) (lf 864785692092792876) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1495239061920104460) (lf 125352379449430) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859763) (lf 7674521149379438624776) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 17046757460) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 1144024268595068980) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 1103472077786349576) (lf 132506252353737) (lf 132506252353737)) (node (lf 3162395) (lf 882806691967041556) (lf 3162395) (lf 3162395))) (node (node (lf 14698111123) (lf 8412526029114077249560) (lf 14698111123) (lf 14698111123)) (node (lf 104465551409306) (lf 1144024269400375360) (lf 104465551409306) (lf 104465551409306)) (node (lf 1144036915530023070) (lf 107762206408726) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391829) (lf 7305793463174249873470) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 1080949681536499740) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338083) (lf 8265060165114212745244) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 1026932873280389196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855504637150434525356) (lf 134703329247300) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1695889) (lf 139650862153739) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 1008900880974118956) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 131957100593264) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141304358887647) (lf 855785093397463048) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 810733704834072708) (lf 15705260043) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466531) (lf 98964100251700) (lf 1466531) (lf 1466531)) (node (lf 6376054807) (lf 1103466580496564236) (lf 6376054807) (lf 6376054807)) (node (lf 3227943) (lf 7305793441184017317910) (lf 3227943) (lf 3227943))) (node (node (lf 87971467575436) (lf 1144026465739309080) (lf 87971467575436) (lf 87971467575436)) (node (lf 17114325151) (lf 139650862334016) (lf 17114325151) (lf 17114325151)) (node (lf 15772459235) (lf 111061009776666) (lf 15772459235) (lf 15772459235)) (lf 3539301))) (node (node (node (lf 1237127) (lf 1008900880973791243) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 139648446414876) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899512329) (lf 15705260116) (lf 4899512329) (lf 4899512329)) (node (lf 9372026984762366017742) (lf 1103492972534120516) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2214731785) (lf 112155823800331) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 139652607868972) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 139653682069604) (lf 13893198023) (lf 13893198023)) (node (lf 17248952513) (lf 7453151215494289850380) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143619768341) (lf 139653278367755) (lf 18143619768341) (lf 18143619768341)) (node (lf 170428463505430) (lf 8412724202890844700724) (lf 170428463505430) (lf 170428463505430)) (node (lf 8120868937) (lf 111060070252556) (lf 8120868937) (lf 8120868937)) (node (lf 3375413) (lf 7305793446681575456800) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 139648177979416) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695649) (lf 109956934828104) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369543845) (lf 1103496268653133856) (lf 15369543845) (lf 15369543845)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 1008889888475185176) (lf 548899) (lf 548899)) (node (lf 106113677910169) (lf 8855211860285916020764) (lf 106113677910169) (lf 106113677910169)) (node (lf 8338874188302428700867) (lf 139652608098376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974501) (lf 1103486373450989606) (lf 1974501) (lf 1974501))) (node (node (lf 1400971) (lf 98965375336500) (lf 1400971) (lf 1400971)) (node (lf 1368201) (lf 7527082324569524437036) (lf 1368201) (lf 1368201)) (node (lf 129207314768067) (lf 125358956118102) (lf 129207314768067) (lf 129207314768067)) (node (lf 17248952529) (lf 6051198663690790535176) (lf 17248952529) (lf 17248952529))) (node (node (lf 12013707411) (lf 125353654517844) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 981890283963154484) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858317001) (lf 16443228222) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195149) (lf 936849886958714892) (lf 3195149) (lf 3195149))) (node (node (lf 828750302635278472) (lf 1144000077459849240) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526453) (lf 119858981945398) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195727) (lf 1103503964429336596) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342663) (lf 7305766433879904206896) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 85770967351324) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624773776) (lf 981884784794320924) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026932878649893058) (lf 128656551346252) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1062978719843958954) (lf 134702523875376) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112711552966797) (lf 100064618512438) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 1144019870011621420) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323595) (lf 17047568470) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007221) (lf 7305631303900850290696) (lf 2007221) (lf 2007221))) (node (node (lf 83418980732527781374738436) (lf 125353386082390) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 8265060178308352278580) (lf 12953460881) (lf 12953460881)) (node (lf 8855446076609906966728) (lf 134702523547656) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3440925) (lf 8191246162823429537812) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 1144013271599579160) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432179319744348190) (lf 105558888316992) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332689952801) (lf 1103503964563554326) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277145) (lf 7674737355146901635140) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 810742499986800684) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 85767679016988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035937878814244998) (lf 1080976068808933452) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203907735787) (lf 134704134553680) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302663) (lf 119860189790215) (lf 1302663) (lf 1302663)) (node (lf 1351106279510409228) (lf 94566053740588) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 139654084640880) (lf 6376005711) (lf 6376005711)) (node (lf 140204310388927) (lf 999900281473581064) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447000599) (lf 14630871160) (lf 47832447000599) (lf 47832447000599)) (node (lf 20669964308) (lf 1026919677798563892) (lf 20669964308) (lf 20669964308)) (node (lf 5839167561) (lf 1103472078054785036) (lf 5839167561) (lf 5839167561)) (node (lf 3244331) (lf 8781587010278994346006) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 1026904284635758616) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 119859653312576) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1103512760925143066) (lf 15504007363) (lf 15504007363)) (lf 3408241))) (node (node (node (lf 79791760533807327459983364) (lf 94567060668460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 1053965468576776220) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 1026943867054456916) (lf 14027399365) (lf 14027399365)) (node (lf 9372026984762097385646) (lf 1103492972668338246) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5436088337) (lf 1026932871938015243) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 1144037462197927980) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 128658296471654) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 8781325796003048243212) (lf 3187075) (lf 3187075))) (node (node (lf 2214797335) (lf 131957099724811) (lf 2214797335) (lf 2214797335)) (node (lf 135802505339063) (lf 1144037462734798900) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510157849) (lf 1103512759985618956) (lf 6510157849) (lf 6510157849)) (node (lf 3506485) (lf 7305658340891777351716) (lf 3506485) (lf 3506485))) (node (node (lf 14966579355) (lf 1053965468308340760) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231119008) (lf 128656282910792) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 196819964190790) (lf 1103473179177041956) (lf 196819964190790) (lf 196819964190790)) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 1080947482513244184) (lf 1204357) (lf 1204357)) (node (lf 106113677893785) (lf 7084360458003596869660) (lf 106113677893785) (lf 106113677893785)) (node (lf 46734412161093) (lf 1144037464076976200) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407546245347) (lf 1103496269055787046) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 42334217805837) (lf 1008905281906409524) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515685) (lf 8264952087519248678956) (lf 1515685) (lf 1515685)) (node (lf 8634058123378647646346) (lf 17047437398) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023669) (lf 7231790284410349322248) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 15704162315) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 864790092555223092) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595529) (lf 16443490398) (lf 132505178595529) (lf 132505178595529)) (node (lf 3244303) (lf 8191246158425383026700) (lf 3244303) (lf 3244303))) (node (node (lf 1270031589404983306) (lf 774702704563159064) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 864792845495992472) (lf 8486511180285328752694) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 140202833862815) (lf 1103472078725873686) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391821) (lf 891817192172601406) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 85771235803164) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 112158239801420) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726093) (lf 1103490772168654896) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980976582794) (lf 105562176667712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452195) (lf 1144024268058198060) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323589) (lf 1026943874973335648) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654554501302) (lf 7305649318299359805448) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 86321931657349) (lf 15704178699) (lf 86321931657349) (lf 86321931657349)) (node (lf 8855301943827497320592) (lf 1144026467618357300) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609906933904) (lf 1103490769484300296) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178785) (lf 8191075027137100775446) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305635340) (lf 8855301930079440338968) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 17114341567) (lf 1035933474257272896) (lf 17114341567) (lf 17114341567)) (node (lf 123710025113761) (lf 1103473178505953306) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440993) (lf 8191291226307494019142) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 918828887084204043) (lf 13221666949) (lf 13221666949)) (node (lf 15369281699) (lf 128653330120732) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453701) (lf 125351037157460) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735727) (lf 1103489673596534846) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695903) (lf 1008916276754251848) (lf 1695903) (lf 1695903)) (node (lf 130303739125925) (lf 94566053756972) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 1144039664710877280) (lf 7449731147) (lf 7449731147)) (node (lf 1153061708850118846) (lf 7453367386077380771848) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 100615582834835) (lf 128657893621771) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 98964100268084) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967255) (lf 1103478675124649996) (lf 8120967255) (lf 8120967255)) (node (lf 3457325) (lf 7453250302382673575962) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 83570937462808) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 1144037463540105280) (lf 175926222913568) (lf 175926222913568)) (node (lf 8634112179769926238370) (lf 1103478676466827296) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506545))) (node (node (node (lf 10268778629) (lf 139649519812619) (lf 10268778629) (lf 10268778629)) (node (lf 12282290339) (lf 1053967667600064540) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 139653009899604) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 1103512763877933126) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 11879456909) (lf 112159515148364) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 139653681610796) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434569) (lf 17047568504) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293443) (lf 7305658327697637818380) (lf 3293443) (lf 3293443))) (node (node (lf 1677893641) (lf 17047568395) (lf 1677893641) (lf 1677893641)) (node (lf 7010591510958326464662) (lf 1035926878395613236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900401952093700120) (lf 1103472078591655956) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3350935) (lf 7305766427282834440228) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 128653061980184) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 119860189904968) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 1103486373316771876) (lf 16577847527) (lf 16577847527)) (lf 702645106632753163)))) (node (node (node (node (lf 1204359) (lf 774704900767711243) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 981883685282676764) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505150469) (lf 128656283205704) (lf 55530505150469) (lf 55530505150469)) (node (lf 130307900137643) (lf 134702523826218) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 95117487743109) (lf 128654941184052) (lf 95117487743109) (lf 95117487743109)) (node (lf 1515657) (lf 1144013272941756460) (lf 1515657) (lf 1515657)) (node (lf 44535388921869) (lf 123153356161110) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 6493929528659879837704) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 9060679764) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 981894682009731124) (lf 16174686383) (lf 16174686383)) (node (lf 114912724066449) (lf 81372987424776) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195157) (lf 828750302298767380) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 1144008873553002520) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752142506) (lf 1080963974181027894) (lf 12752142506) (lf 12752142506)) (node (lf 1008928926708908190) (lf 134702523662358) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3539277) (lf 936857586492899398) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483134469) (lf 1026906483658555403) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 900805693018800156) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8412724216084984234060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177901) (lf 114361021104176) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187979) (lf 128655745875979) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 918828890037256236) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697860) (lf 1080989269525135460) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007277) (lf 7231916385199915925512) (lf 2007277) (lf 2007277))) (node (node (lf 6641530511650192507012) (lf 9329115222) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 1026919677798547508) (lf 12148170899) (lf 12148170899)) (node (lf 119860928987282) (lf 1103503963624030216) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195173) (lf 7674593214670058078230) (lf 3195173) (lf 3195173))) (node (node (lf 88521223397517) (lf 900803494129762328) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292335) (lf 139650862317632) (lf 12819292335) (lf 12819292335)) (node (lf 123709957996704) (lf 12349292570) (lf 123709957996704) (lf 123709957996704)) (lf 3391845))) (node (node (node (lf 188423) (lf 94567328809004) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 1008892084881113116) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 8053768276) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485263) (lf 1103503967247908926) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1140957193) (lf 1080973870792310856) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907620) (lf 1035947772606201900) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 1080987063925211232) (lf 14027448523) (lf 14027448523)) (node (lf 17249067249) (lf 7674737322161552801800) (lf 17249067249) (lf 17249067249))) (node (node (lf 819738705199775878) (lf 128658162089995) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1098977826827436180) (lf 128657491656756) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120885273) (lf 1103486371706159116) (lf 8120885273) (lf 8120885273)) (node (lf 3211569) (lf 7674737332057157451802) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 1026904284635775000) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 128655746334784) (lf 106115691323553) (lf 106115691323553)) (node (lf 195719848296484) (lf 1103489671583268896) (lf 195719848296484) (lf 195719848296484)) (lf 3408249))) (node (node (node (lf 7379382255801213173892) (lf 900818890580885556) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 1035913684256079900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 139653278367828) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194349) (lf 1103512764549021776) (lf 16175194349) (lf 16175194349))) (node (node (lf 14027202705) (lf 9328836692) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 819754093999734836) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 16442900502) (lf 62128917192781) (lf 62128917192781)) (node (lf 3482023) (lf 7305676342096147333132) (lf 3482023) (lf 3482023))) (node (node (lf 88520954929289) (lf 17046634507) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651826838) (lf 1080962874669400116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 96766955749396) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473729) (lf 7305793449980110340134) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293661) (lf 6641602571436743295004) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 1080973869248593992) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 1103492970386636836) (lf 15503777959) (lf 15503777959)) (lf 810731499300257803))))) (node (node (node (node (node (lf 286725) (lf 83571944095768) (lf 286725) (lf 286725)) (node (lf 88521357631641) (lf 8264916049926136627228) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235342531) (lf 128657491820616) (lf 15235342531) (lf 15235342531)) (node (lf 1974503) (lf 1103478676869480486) (lf 1974503) (lf 1974503))) (node (node (lf 614411) (lf 98965375320116) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 139648446693404) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 131949449314388) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303419363505) (lf 7674476113383164837896) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812127763) (lf 123154631229524) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 7527136372163099492404) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 16443064362) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293449) (lf 7305703363693911605260) (lf 3293449) (lf 3293449))) (node (node (lf 720660063086346376) (lf 8486204919017992585240) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526455) (lf 119858981929014) (lf 12953526455) (lf 12953526455)) (node (lf 999919527894007962) (lf 1103490770289606676) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162439) (lf 7674737340853250474026) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 864776894657298443) (lf 1597579) (lf 1597579)) (node (lf 7084274890716363292816) (lf 810733702887145500) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125907840344261) (lf 112155958083660) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071986469458690250) (lf 111062083518506) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 95118293049477) (lf 98965375615028) (lf 95118293049477) (lf 95118293049477)) (node (lf 1342096881098178570) (lf 864785692227010604) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1495237412451287052) (lf 139653278367830) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1728691) (lf 8191029983444245594120) (lf 1728691) (lf 1728691))) (node (node (lf 29139004465157) (lf 17046339595) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751766673) (lf 918833285667848244) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 1103473177297993736) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244315) (lf 936849887495585812) (lf 3244315) (lf 3244315))) (node (node (lf 8043492070650799079562) (lf 8486313005409049673752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 918839882737614912) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1103490770423824406) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 7674737351848366751806) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 1080949679992307723) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275619) (lf 1053954473460334620) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007083520195) (lf 1035940072535146572) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 134703463465030) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 918844284206678088) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458404) (lf 1026915279752036396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 15705260152) (lf 1695823) (lf 1695823)) (node (lf 141304358887615) (lf 882806691161735176) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 810733705035423876) (lf 131956025982987) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1466515) (lf 139650057011252) (lf 1466515) (lf 1466515)) (node (lf 5839052823) (lf 84671790792716) (lf 5839052823) (lf 5839052823)) (node (lf 3309863) (lf 7453376400973216923670) (lf 3309863) (lf 3309863))) (node (node (lf 86321998758028) (lf 83568655761432) (lf 86321998758028) (lf 86321998758028)) (node (lf 140200551833775) (lf 1026940574693621824) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789635) (lf 1103496268250480666) (lf 15369789635) (lf 15369789635)) (lf 3359079))) (node (node (node (lf 1368199) (lf 1026915279751708683) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 1026940572277702684) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416009) (lf 131956025983060) (lf 5436416009) (lf 5436416009)) (node (lf 9372026984762366017710) (lf 1103496271069052996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288473609) (lf 112159514853452) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 8412724198492798189612) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1080989262948466788) (lf 14966972619) (lf 14966972619)) (node (lf 17248821441) (lf 6493929530858903093260) (lf 17248821441) (lf 17248821441))) (node (node (lf 13745439023113) (lf 126452897874022) (lf 13745439023113) (lf 13745439023113)) (node (lf 170427993604118) (lf 1053965470187388980) (lf 170427993604118) (lf 170427993604118)) (node (lf 5704851481) (lf 1103496267310956556) (lf 5704851481) (lf 5704851481)) (node (lf 3391797) (lf 7674728328156437577760) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 1026940572009267224) (lf 14966595743) (lf 14966595743)) (node (lf 141300197630113) (lf 119860189888584) (lf 141300197630113) (lf 141300197630113)) (node (lf 9003074083391570215076) (lf 114359947362336) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904286984699928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 774704905868115996) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 8412724213885960978504) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 1103489671985922086) (lf 1876169) (lf 1876169))) (node (node (lf 1663115) (lf 119858847449095) (lf 1663115) (lf 1663115)) (node (lf 12416589989) (lf 810742496564248620) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 15705260118) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16174948529) (lf 6124985639985762959368) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161191059) (lf 126450682986507) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 8265006135112823734324) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 16443277380) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 7305793435686459179020) (lf 3244301) (lf 3244301))) (node (node (lf 828750302635262088) (lf 6641602569237720039448) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115288703129) (lf 1035927976699150390) (lf 106115288703129) (lf 106115288703129)) (node (lf 140202833862875) (lf 1103512760522489876) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162443) (lf 7305793455477668479024) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 85767544340491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671624741008) (lf 8264961085922410414108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 918844288368394372) (lf 112158239785036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071985919098699946) (lf 12349472816) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 6346382602072256233604) (lf 105562176651328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611234467) (lf 900814489111822380) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 131949449314390) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114783975) (lf 7674566185375712411656) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321931657363) (lf 126452897726550) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174817457) (lf 1053954475070947380) (lf 16174817457) (lf 16174817457)) (node (lf 8265082710607389065360) (lf 12349145096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3473693) (lf 8191291198819703324692) (lf 3473693) (lf 3473693))) (node (node (lf 18143888187405) (lf 864774696976515096) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 119859653017664) (lf 12953575607) (lf 12953575607)) (node (lf 6510223393) (lf 1103512760656707606) (lf 6510223393) (lf 6510223393)) (node (lf 3342681) (lf 8191246189211708604484) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074117765) (lf 810742494416699403) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1008892084881096732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177416278150) (lf 139651667918924) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 132507192090831) (lf 134705074077790) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 119860190306376) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 139649520140332) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 17047437432) (lf 7449747535) (lf 7449747535)) (node (lf 140204310257855) (lf 7305766411889671651336) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84022336846697872777953286) (lf 17047437323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347742228) (lf 1035926877187522612) (lf 169328347742228) (lf 169328347742228)) (node (lf 8120885333) (lf 90169349013516) (lf 8120885333) (lf 8120885333)) (node (lf 3309867) (lf 8191075029336124031002) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 1035911484024717336) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 8412724209487914467392) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1103472079396962336) (lf 15504007331) (lf 15504007331)) (lf 3441009))) (node (node (node (lf 9740205138888510980100) (lf 94566053412875) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 1008892086491807772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495625) (lf 128657893621844) (lf 13490495625) (lf 13490495625)) (node (lf 9372022478413690945710) (lf 1103496271203270726) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5436219409) (lf 128656551280651) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 1144039661221216300) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1080990362460094566) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 7453178237092054122508) (lf 3195139) (lf 3195139))) (node (node (lf 1677910025) (lf 15704580216) (lf 1677910025) (lf 1677910025)) (node (lf 105015642841239) (lf 1053967669210677300) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967193) (lf 1103464382010146836) (lf 8120967193) (lf 8120967193)) (node (lf 3522869) (lf 7305676355290286866468) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 1008889887468552216) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231053472) (lf 1080973869248577608) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 196819964190758) (lf 1103475378200330276) (lf 196819964190758) (lf 196819964190758)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 83571944390680) (lf 1335429) (lf 1335429)) (node (lf 123705863938201) (lf 7527082315773431414812) (lf 123705863938201) (lf 123705863938201)) (node (lf 55530505183301) (lf 1053967670552854600) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407546245323) (lf 1103503965637296166) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 80999653353768227677749252) (lf 1026919677798285323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351817) (lf 8412526040109193527340) (lf 1351817) (lf 1351817)) (node (lf 8634058124478159274122) (lf 1026943867054456918) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007267) (lf 7305577260705321746440) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 15704612948) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 1144019870548492340) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353743) (lf 16443621486) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260687) (lf 5903633724897170210836) (lf 3260687) (lf 3260687))) (node (node (lf 10671595675) (lf 981879286967664664) (lf 10671595675) (lf 10671595675)) (node (lf 12819259547) (lf 1008906380142968886) (lf 12819259547) (lf 12819259547)) (node (lf 140202699612367) (lf 1103473178237517846) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440973) (lf 891820490707484740) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2483101701) (lf 119857236639755) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 1053947876390469660) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878649892996) (lf 1026940575498928204) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906726061) (lf 108863462883376) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980775231620) (lf 119859652853771) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15772016811) (lf 918828887621337132) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 128657894621280) (lf 114912724033677) (lf 114912724033677)) (node (lf 3080313) (lf 7231871349203642138632) (lf 3080313) (lf 3080313))) (node (node (lf 99516339658901) (lf 131950455947350) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 98961818550324) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609772716176) (lf 108860778528776) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3244321) (lf 828752501456273430) (lf 3244321) (lf 3244321))) (node (node (lf 1279038238836817932) (lf 864774699392434200) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117047) (lf 128655746039872) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345490593) (lf 1103475377529241626) (lf 141302345490593) (lf 141302345490593)) (lf 3473761))) (node (node (node (lf 13221798021) (lf 94563637493767) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 1080949679992766492) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 126450683002964) (lf 4899528773) (lf 4899528773)) (node (lf 140203773485287) (lf 1103490773108179006) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695919) (lf 1026930675263766600) (lf 1695919) (lf 1695919)) (node (lf 130303739125901) (lf 139649520156716) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 1035951067651424352) (lf 6375989319) (lf 6375989319)) (node (lf 1153061708849987774) (lf 7674728314962298044424) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 100615985504407) (lf 123154362990688) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 139650057027636) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510272537) (lf 96766418878476) (lf 6510272537) (lf 6510272537)) (node (lf 3506477) (lf 7305703371390492999706) (lf 3506477) (lf 3506477))) (node (node (lf 4228112411) (lf 139648177963032) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 1026926276210622528) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 96767761055776) (lf 1876069) (lf 1876069)) (lf 3539313))) (node (node (node (lf 10268844169) (lf 819754097288069172) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 8855464061865049227292) (lf 15503515811) (lf 15503515811)) (node (lf 12175202411205714526218) (lf 128658162090068) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 202317723713584) (lf 1103496271471706186) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14026940557) (lf 5772050439) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 1080958476622889004) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 139654083838064) (lf 62128917192783) (lf 62128917192783)) (node (lf 3318163) (lf 7674593209172499939340) (lf 3318163) (lf 3318163))) (node (node (lf 2214797321) (lf 131950456012912) (lf 2214797321) (lf 2214797321)) (node (lf 9076653869361651925158) (lf 1080992565509881908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449786056728) (lf 1103473178103300116) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3375425) (lf 7674737337554715590692) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293663) (lf 1080947481506611224) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 1008916274136924232) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 1103489671851704356) (lf 16040911047) (lf 16040911047)) (lf 702645114081869848)))) (node (node (node (node (lf 1335431) (lf 810733703893778460) (lf 1335431) (lf 1335431)) (node (lf 106113677861009) (lf 8412526031313100505116) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926090784102505085681668) (lf 139653681840200) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962059) (lf 1103486373719425066) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112709673787525) (lf 1080962875676033076) (lf 112709673787525) (lf 112709673787525)) (node (lf 828759099600830600) (lf 819749695819005996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 139653009899606) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 828744803935240200) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465171) (lf 8053751819) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 8265042163909842763828) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353741) (lf 1103464381204840456) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227925) (lf 7674566191972782178324) (lf 3227925) (lf 3227925))) (node (node (lf 14698127515) (lf 810731501447970840) (lf 14698127515) (lf 14698127515)) (node (lf 12752142490) (lf 900825484228100160) (lf 12752142490) (lf 12752142490)) (node (lf 1144037465621479582) (lf 12349259798) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178833) (lf 999907981276201030) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 128653330538524) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 900805693153017884) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1053965471798001740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 1103503966308384816) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187975) (lf 1080969472745799744) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 1144026467081486380) (lf 26941055131685) (lf 26941055131685)) (node (lf 936861435992506508) (lf 125358956281956) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17181868268) (lf 7305703361494888349704) (lf 17181868268) (lf 17181868268))) (node (node (lf 702645114753925252) (lf 17046757462) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1499315) (lf 1035926877187506228) (lf 1499315) (lf 1499315)) (node (lf 5704818709) (lf 1103512759717183496) (lf 5704818709) (lf 5704818709)) (node (lf 3227941) (lf 7305703369191469744150) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 8265042148516679974936) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292319) (lf 119859653034048) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668512) (lf 1103489671180615706) (lf 140752589668512) (lf 140752589668512)) (lf 3424613))) (node (node (node (lf 319495) (lf 94567060389932) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 1026906483659030556) (lf 12148056197) (lf 12148056197)) (node (lf 4899528713) (lf 17046356052) (lf 4899528713) (lf 4899528713)) (node (lf 140203773485231) (lf 1103512763341062206) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214731789) (lf 109960223457352) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907596) (lf 128657491591212) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 139653010096224) (lf 14027448519) (lf 14027448519)) (node (lf 17249067233) (lf 8191246156226359771144) (lf 17249067233) (lf 17249067233))) (node (node (lf 819742003801809030) (lf 1080989262411497483) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1098979476296204436) (lf 1080983769416859700) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510256201) (lf 1103489670241091596) (lf 6510256201) (lf 6510256201)) (node (lf 3244337) (lf 7674755346455666966554) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 128653061701656) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 1080969471739166784) (lf 141300197744817) (lf 141300197744817)) (node (lf 195719848296484) (lf 1103490771094913056) (lf 195719848296484) (lf 195719848296484)) (lf 3424633))) (node (node (node (lf 1138699) (lf 900818886352863243) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 1080992563899269148) (lf 11879637157) (lf 11879637157)) (node (lf 129206509478091) (lf 126451891093588) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192107185) (lf 1103512765488545886) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7674638256168252833928) (lf 14630838356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 981884786404933684) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418129) (lf 16442933274) (lf 62127843418129) (lf 62127843418129)) (node (lf 3178761) (lf 7453250294686092181516) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349911) (lf 6346382606463792283672) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 1144046258827952180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 134702523645972) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522881) (lf 7674737338654227218470) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293657) (lf 6715389547731715719196) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 109959216545864) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 1103496268921569316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 810731505138958360))))) (node (node (node (node (node (lf 548869) (lf 83572212531224) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 8412490002516081475612) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 1080983770759037000) (lf 14161633475) (lf 14161633475)) (node (lf 1892553) (lf 134702523793446) (lf 1892553) (lf 1892553))) (node (node (lf 1155211) (lf 98965106901044) (lf 1155211) (lf 1155211)) (node (lf 1450151) (lf 6715425585324827770924) (lf 1450151) (lf 1450151)) (node (lf 129206509461699) (lf 139654083772500) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175177937) (lf 5534689829625983565832) (lf 16175177937) (lf 16175177937))) (node (node (lf 10134659219) (lf 125353386082388) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 864790090139303988) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298487312) (lf 16443113520) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326217) (lf 882806691430170636) (lf 3326217) (lf 3326217))) (node (node (lf 828750302635278484) (lf 1053928084912439320) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288719513) (lf 1008906378532257846) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826911) (lf 1103492969312894996) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 7674755355251759988778) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 900805696441352220) (lf 1335443) (lf 1335443)) (node (lf 8264866511433774596240) (lf 1144013271868014620) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 112713432342661) (lf 119860458324044) (lf 112713432342661) (lf 112713432342661)) (node (lf 1071986469458690218) (lf 1103503965905731626) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 112710479093893) (lf 139650056749067) (lf 112710479093893) (lf 112710479093893)) (node (lf 1342097980609806346) (lf 981890283426283564) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1495239061920055308) (lf 126451891093590) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1108019663920054450) (lf 828750301493461000) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801187861) (lf 123154362794070) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 918833285802065972) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178546321) (lf 93467615510536) (lf 132505178546321) (lf 132505178546321)) (node (lf 3277083) (lf 1071957876316946452) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 1053941279052169240) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 8265060184905422045248) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338129) (lf 1103492969447112726) (lf 6510338129) (lf 6510338129)) (node (lf 3490133) (lf 8191246185913173721150) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 85770967646236) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 8855355975473992138780) (lf 55528894341157) (lf 55528894341157)) (node (lf 927851487757353094) (lf 128656551641164) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856897103) (lf 13289062470) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433739) (lf 109960223162440) (lf 1433739) (lf 1433739)) (node (lf 1351106279510458380) (lf 128654403862572) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 17047568602) (lf 5436465227) (lf 5436465227)) (node (lf 141304358756543) (lf 891813890416492552) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1237015) (lf 131956026204272) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 119858847727668) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1103469879031496716) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 7674737329858134196246) (lf 3326247) (lf 3326247))) (node (node (lf 87971467526284) (lf 119856968663064) (lf 87971467526284) (lf 87971467526284)) (node (lf 140200551833759) (lf 128657491755072) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789603) (lf 114359544709146) (lf 15369789603) (lf 15369789603)) (lf 3457383))) (node (node (node (lf 1630343) (lf 128654403534859) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 128657491460124) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 14630715476) (lf 13490512069) (lf 13490512069)) (node (lf 8855513644349823500462) (lf 1103503967650562116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5435957257) (lf 119860458258443) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 1053965469650518060) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1144046262049177700) (lf 16040714443) (lf 16040714443)) (node (lf 1157564758318907584) (lf 7305586270103599759372) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1677910037) (lf 126451891093515) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091763) (lf 8855446060660679245876) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120868889) (lf 114358605185036) (lf 8120868889) (lf 8120868889)) (node (lf 3424565) (lf 8191237162221244547104) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 119856968957976) (lf 10671579287) (lf 10671579287)) (node (lf 869299194036617376) (lf 1008916274136907848) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892455) (lf 1103503965234642976) (lf 1892455) (lf 1892455)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 1035911486239457304) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 1144008873821437980) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530236715075) (lf 1053965471529566280) (lf 55530236715075) (lf 55530236715075)) (node (lf 1974473) (lf 1103490771497566246) (lf 1974473) (lf 1974473))) (node (node (lf 1155085) (lf 119858847449099) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 810742496698466348) (lf 11879620745) (lf 11879620745)) (node (lf 8634004080183119200394) (lf 131956025983062) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 141303419117745) (lf 6493920521460625080328) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403111059) (lf 15704162311) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 8412580087702768582708) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595533) (lf 16443293766) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162383) (lf 7453376395475658784780) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 7379472332187444281368) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 128655074967606) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195679) (lf 1103469879702585366) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195211) (lf 7674737344151785357360) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 85771235786780) (lf 1089541) (lf 1089541)) (node (lf 8265006124671490523280) (lf 864776895999770652) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8412634141899923931268) (lf 139651667624012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177963) (lf 1103486374122078256) (lf 16175177963) (lf 16175177963))) (node (node (lf 7526974222789667537028) (lf 105558753935371) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204227498147) (lf 900814489246040108) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886871749) (lf 139654083772502) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114783927) (lf 6272631650169745866760) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516071190675) (lf 126450683002891) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686353) (lf 8855355988668131672116) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 1103486371437723656) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3490077) (lf 828750302432985110) (lf 3490077) (lf 3490077))) (node (node (lf 10477894764999764770828) (lf 864774697110732824) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575599) (lf 1008911876090396736) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457250336) (lf 1103469879971020826) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162463) (lf 8781541999571487998020) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 1026906483659014172) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 14630436948) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090799) (lf 14899675230) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 119860189790219) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 119858310856748) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1053967672163467360) (lf 5302214727) (lf 5302214727)) (node (lf 140203773386943) (lf 7674701293364533772296) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 1026943867054456843) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 128654940749876) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839167513) (lf 1103473177566429196) (lf 5839167513) (lf 5839167513)) (node (lf 3391789) (lf 7305649328194964455450) (lf 3391789) (lf 3391789))) (node (node (lf 4228128799) (lf 128653061685272) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1053965470992695360) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 1103473178908606496) (lf 15772442819) (lf 15772442819)) (lf 3457393))) (node (node (node (lf 9740205143286557491204) (lf 94567329103916) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 1144037461124186140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399305) (lf 1080987063388209236) (lf 14027399305) (lf 14027399305)) (node (lf 1974385) (lf 114362497499206) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 1080976069815566412) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 1035922480349102124) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 139653412749414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3227907) (lf 7674566187574735667212) (lf 3227907) (lf 3227907))) (node (node (lf 18143619751945) (lf 15704612984) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 8855464075059188760628) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120770585) (lf 1103469879568367636) (lf 8120770585) (lf 8120770585)) (node (lf 3359031) (lf 7305703376888051138596) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 1144037460855750680) (lf 14966579351) (lf 14966579351)) (node (lf 1153027619828400288) (lf 109959216529480) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 196819494158374) (lf 1103478676735262756) (lf 196819494158374) (lf 196819494158374)) (lf 105562176487435)))) (node (node (node (node (lf 1597573) (lf 139648178380824) (lf 1597573) (lf 1597573)) (node (lf 106113677893777) (lf 810733700471226396) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042054213) (lf 1026930674257133640) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407546245291) (lf 1103512761730449446) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 81000833945388945089052676) (lf 128654941151284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515697) (lf 1053941280394346540) (lf 1515697) (lf 1515697)) (node (lf 1679437) (lf 128657893621846) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 7674512142180183867400) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 131950455947348) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 900818887158333492) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556937) (lf 1103458883646619656) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293455) (lf 828744804740546580) (lf 3293455) (lf 3293455))) (node (node (lf 120407194837147) (lf 8264916047727113371672) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819194011) (lf 8855464076158700388406) (lf 12819194011) (lf 12819194011)) (node (lf 140202699612319) (lf 1103475377260806166) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457357) (lf 909834889216999492) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630585349) (lf 1026906483658555399) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 864776898415689756) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 128657491853388) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 1103492971191943216) (lf 16175177957) (lf 16175177957))) (node (node (lf 647215) (lf 1026926274868150283) (lf 647215) (lf 647215)) (node (lf 15771984035) (lf 981896880496148524) (lf 15771984035) (lf 15771984035)) (node (lf 130306155323533) (lf 139653010899040) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105589) (lf 7305658325498614562824) (lf 2105589) (lf 2105589))) (node (node (lf 99516071190661) (lf 9060679766) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 119858847711284) (lf 1482931) (lf 1482931)) (node (lf 14698569923) (lf 1103492968507588616) (lf 14698569923) (lf 14698569923)) (node (lf 3277089) (lf 7305649325995941199894) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305586188) (lf 1144019868669444120) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200686117039) (lf 1080969471202066496) (lf 140200686117039) (lf 140200686117039)) (node (lf 141302345375905) (lf 93468823470106) (lf 141302345375905) (lf 141302345375905)) (lf 3490145))) (node (node (node (lf 1105927) (lf 94567060373548) (lf 1105927) (lf 1105927)) (node (lf 12148121765) (lf 85769960718364) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 15704178772) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994831) (lf 1103492972131467326) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7600842271574581133446) (lf 1035937874518523976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 1008926174841929772) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 128657893818464) (lf 7449731143) (lf 7449731143)) (node (lf 1153061708313116862) (lf 8191237149027105013768) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6715326495144419672198) (lf 123153356161035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296319140) (lf 1008926175378800692) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120885321) (lf 134702523580428) (lf 8120885321) (lf 8120885321)) (node (lf 3522861) (lf 7453277323980437848090) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 119856968679448) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 1144039662563393600) (lf 106115691389089) (lf 106115691389089)) (node (lf 23891583044) (lf 134702523744288) (lf 23891583044) (lf 23891583044)) (lf 3252619))) (node (node (node (lf 13490069641) (lf 819754097556504628) (lf 13490069641) (lf 13490069641)) (node (lf 12282355879) (lf 1026906485001322524) (lf 12282355879) (lf 12282355879)) (node (lf 1486229663507824650) (lf 1080989262411497556) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 1657386792661942320) (lf 1103503968053215306) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879587985) (lf 9060401236) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 139649520435244) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 16442785800) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326211) (lf 6494019602851450667020) (lf 3326211) (lf 3326211))) (node (node (lf 88520954929301) (lf 131950724448368) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925142) (lf 128654941028404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 1103475377126588436) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408193) (lf 7305703377987562766374) (lf 3408193) (lf 3408193))) (node (node (lf 35736342732825) (lf 1144046256948903960) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 1026930672914841672) (lf 5033746499) (lf 5033746499)) (node (lf 16040911015) (lf 107763145932836) (lf 16040911015) (lf 16040911015)) (lf 774702707851493400)))) (node (node (node (node (lf 1597575) (lf 810733698323546123) (lf 1597575) (lf 1597575)) (node (lf 123705863905425) (lf 8486313007608072929308) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 1080973869785677896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407411962027) (lf 1103489672254357546) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 1080962874132037643) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 981884785868062764) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 128658162090070) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 7231799291609604079624) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 9329115220) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 1053952276047659060) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 1103466580228128776) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162391) (lf 8191075026037589147668) (lf 3162391) (lf 3162391))) (node (node (lf 10671579283) (lf 810731501582188568) (lf 10671579283) (lf 10671579283)) (node (lf 12752076954) (lf 900825484362317888) (lf 12752076954) (lf 12752076954)) (node (lf 9371954918371161129118) (lf 1103486372377247766) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244369) (lf 936859785516154954) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630683653) (lf 128653329661963) (lf 4630683653) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 900805695434719260) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 1008918474770874444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 1103512762401538096) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302673) (lf 105562176946240) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 94563772039212) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697804) (lf 139653279334500) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141304358953199) (lf 7674638242969750470664) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 810733705035423890) (lf 125358956118023) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282388643) (lf 128654940733492) (lf 12282388643) (lf 12282388643)) (node (lf 186922681532436) (lf 81373255860236) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162407) (lf 891813891356016662) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 900803496411463704) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325175) (lf 1026926274868330560) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564843680) (lf 1103490770692259866) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457381))) (node (node (node (lf 581639) (lf 119858310512647) (lf 581639) (lf 581639)) (node (lf 15369412773) (lf 1035913683047989276) (lf 15369412773) (lf 15369412773)) (node (lf 5436416069) (lf 123159932829780) (lf 5436416069) (lf 5436416069)) (node (lf 140203773452495) (lf 1103490773510832196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473613) (lf 139651399606344) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 1080983768879988780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 1035953266674679908) (lf 14966989007) (lf 14966989007)) (node (lf 17249067201) (lf 8191291192222633558024) (lf 17249067201) (lf 17249067201))) (node (node (lf 819742003734659206) (lf 125353386246244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 119858848006196) (lf 1499191) (lf 1499191)) (node (lf 8120967253) (lf 1103490769752735756) (lf 8120967253) (lf 8120967253)) (node (lf 3309873) (lf 8781559990880253329434) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 1080947480969527320) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 139650862612544) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676933) (lf 108862389141536) (lf 15906676933) (lf 15906676933)) (lf 3449251))) (node (node (node (lf 106507) (lf 918833285130780683) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 128653330415644) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 131957099724884) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248952559) (lf 5460866824533992112136) (lf 17248952559) (lf 17248952559))) (node (node (lf 1204243) (lf 14630420491) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 8264961099116549947444) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 16442982432) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211529) (lf 7674611223571009454092) (lf 3211529) (lf 3211529))) (node (node (lf 88520954912905) (lf 7084252369413516525592) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719541) (lf 139650057306164) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489244826) (lf 12349243412) (lf 122060489244826) (lf 122060489244826)) (node (lf 3547567) (lf 8191246172719034187814) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 7527046286976412385308) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235326147) (lf 139651399204936) (lf 15235326147) (lf 15235326147)) (node (lf 16175128805) (lf 1103503965503078436) (lf 16175128805) (lf 16175128805)) (lf 819738704125280280))))) (node (node (node (node (node (lf 286739) (lf 83571944112152) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 1053936881274028060) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 119860190183496) (lf 15235375299) (lf 15235375299)) (node (lf 16175112393) (lf 12349390886) (lf 16175112393) (lf 16175112393))) (node (node (lf 1269899) (lf 98961818288139) (lf 1269899) (lf 1269899)) (node (lf 1515687) (lf 7084360466799689891884) (lf 1515687) (lf 1515687)) (node (lf 129207314800843) (lf 17046634580) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057660081) (lf 5903624711100845686792) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094675) (lf 125351037141003) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 864790090273521716) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298454544) (lf 2007224) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 828746454143238280) (lf 702645112806801432) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 128655074951222) (lf 12416639129) (lf 12416639129)) (node (lf 12913153249393488019486) (lf 1103496267847827476) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293511) (lf 936849889374634032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 918820090991050763) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773784) (lf 819740899725983772) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125907840311429) (lf 1008918473160163404) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071986469458493610) (lf 1103512761998884906) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 112711552835717) (lf 139650057461812) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745468587) (lf 864785694508711980) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 15704457302) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007269) (lf 7231844327605877866504) (lf 2007269) (lf 2007269))) (node (node (lf 83417800140907063963435012) (lf 123154631229526) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833297) (lf 981896881033019444) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 1103478674856214536) (lf 132506252353681) (lf 132506252353681)) (node (lf 3391773) (lf 7674737328758622568468) (lf 3391773) (lf 3391773))) (node (node (lf 18143888236565) (lf 810731503863889944) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211743) (lf 918839885153534016) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338081) (lf 1103496267982045206) (lf 6510338081) (lf 6510338081)) (node (lf 3178841) (lf 7453376426261984362564) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221568645) (lf 85771236081692) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 918820093944234012) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 139653681872972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897071) (lf 134703731900490) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695883) (lf 109960223178824) (lf 1695883) (lf 1695883)) (node (lf 1351104630041640972) (lf 1080958476085788716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 131956026048624) (lf 5436465223) (lf 5436465223)) (node (lf 140204310388959) (lf 936849886690279432) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47830836387863) (lf 14630715403) (lf 47830836387863) (lf 47830836387863)) (node (lf 20669964324) (lf 1008905279020646452) (lf 20669964324) (lf 20669964324)) (node (lf 6510272597) (lf 87970325725196) (lf 6510272597) (lf 6510272597)) (node (lf 3162411) (lf 8191246163922941165590) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 1008889885857841176) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 1080983770222166080) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15772475619) (lf 1103503964831989786) (lf 15772475619) (lf 15772475619)) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 1080958476085461003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 8412724189696705167388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 17047437396) (lf 14027399367) (lf 14027399367)) (node (lf 9372026984762365821102) (lf 1103512763743715396) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3288604689) (lf 1026932874287022156) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1008900882584829996) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 139653278531684) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 7674521151578461880332) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 126453166309478) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 1008905280631341108) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967241) (lf 1103503963892465676) (lf 8120967241) (lf 8120967241)) (node (lf 3473717) (lf 828753601907441700) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 8412724187497681911832) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231119024) (lf 1026930672914825288) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 1103512761327796256) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 128653062103064) (lf 1138821) (lf 1138821)) (node (lf 88521223381137) (lf 6715425576528734748700) (lf 88521223381137) (lf 88521223381137)) (node (lf 55530505150531) (lf 1008916275747618888) (lf 55530505150531) (lf 55530505150531)) (node (lf 131956832239816) (lf 1103492970520854566) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 42333143965709) (lf 1008905279020367883) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450149) (lf 981883686356418604) (lf 1450149) (lf 1450149)) (node (lf 8634058124478226456714) (lf 14630715478) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9445818464107209818288) (lf 828743704423596040) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013723795) (lf 15704580180) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 1053947878001082420) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085573321) (lf 16443375696) (lf 123709085573321) (lf 123709085573321)) (node (lf 3211535) (lf 7674737324360576057356) (lf 3211535) (lf 3211535))) (node (node (lf 10404098780955983101962) (lf 774702704428941336) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526425) (lf 1026940574022533174) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862863) (lf 87970996813846) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244363) (lf 8191246178216592326704) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 85770967367708) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 864776896133988380) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 1008918473160179788) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726117) (lf 1103489672657010736) (lf 15906726117) (lf 15906726117))) (node (node (lf 7527046280383705464964) (lf 105562445086784) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15772000427) (lf 981894681472860204) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 17046634582) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 7231862342004387381256) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 15704580182) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607889) (lf 918833288083767348) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906966672) (lf 1103489669972656136) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3522845) (lf 7305631311597431685142) (lf 3522845) (lf 3522845))) (node (node (lf 1279039888305635348) (lf 1053947876122034200) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575583) (lf 1026926274868314176) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 1103472078994309146) (lf 141302345490641) (lf 141302345490641)) (node (lf 3318163) (lf 8191291225207982391364) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 900814492534374444) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 1035913683047972892) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 123151745466452) (lf 1646665) (lf 1646665)) (node (lf 140203907735759) (lf 134706147819630) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433759) (lf 119860190339144) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 1008900880974135340) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1026943868396666976) (lf 6375989323) (lf 6375989323)) (node (lf 1153061708850118878) (lf 7305793433487435923464) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 84023517546408279848181766) (lf 128657893941344) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973740181) (lf 1080962874132316212) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510272585) (lf 1103475376589717516) (lf 6510272585) (lf 6510272585)) (node (lf 3440941) (lf 7453232287984164061210) (lf 3440941) (lf 3440941))) (node (node (lf 6375612447) (lf 1080947480969510936) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 1008911877701107776) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 1103475377931894816) (lf 15772442787) (lf 15772442787)) (lf 3482023))) (node (node (node (lf 9740205143287027277830) (lf 139649520558124) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745419427) (lf 8486529180390187106332) (lf 11745419427) (lf 11745419427)) (node (lf 936859236700815496) (lf 123153356161108) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856716849) (lf 1103503967784779846) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 112159246712908) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 128654404157484) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 131957099790448) (lf 1712209) (lf 1712209)) (node (lf 3260675) (lf 6272640659568023879692) (lf 3260675) (lf 3260675))) (node (node (lf 2214797333) (lf 17047568519) (lf 2214797333) (lf 2214797333)) (node (lf 135802505322647) (lf 1144039661758087220) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691792315561036808216) (lf 87970862596116) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3309887) (lf 855785095276511268) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 1144039659879039000) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 139651399188552) (lf 1597507) (lf 1597507)) (node (lf 16040911075) (lf 134702523777060) (lf 16040911075) (lf 16040911075)) (lf 702645113813434392)))) (node (node (node (node (lf 1138823) (lf 774704906874748956) (lf 1138823) (lf 1138823)) (node (lf 123705863938193) (lf 810733700605444124) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 1035937873511891016) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307900334251) (lf 1103478677137915946) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 81000834017446539126980612) (lf 128654940471307) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450121) (lf 810742498980167724) (lf 1450121) (lf 1450121)) (node (lf 44535388921925) (lf 1080987063388209238) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 8781316786604770230280) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 131948912214027) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 900818887292551220) (lf 12953460911) (lf 12953460911)) (node (lf 132505178579145) (lf 1103463281693196296) (lf 132505178579145) (lf 132505178579145)) (node (lf 3326223) (lf 7305586274501646270484) (lf 3326223) (lf 3326223))) (node (node (lf 10537361555) (lf 774702706844860440) (lf 10537361555) (lf 10537361555)) (node (lf 12013887643) (lf 128655075246134) (lf 12013887643) (lf 12013887643)) (node (lf 1144037465621479630) (lf 1103478675795738646) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3490125) (lf 936856486981271620) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409392645) (lf 1026906486007955484) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 1144019868937879580) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 119860458618956) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177933) (lf 1103496269726875696) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370723245044590002182) (lf 128655746457664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 8265060173910305767468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 128658163056740) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105581) (lf 7674611221371986198536) (lf 2105581) (lf 2105581))) (node (node (lf 99516339626117) (lf 8053768203) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 1008905279020630068) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1103496267042521096) (lf 14698569875) (lf 14698569875)) (node (lf 3326241) (lf 7305658333195195957270) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397525) (lf 900803493995544600) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200686117023) (lf 105561170018368) (lf 140200686117023) (lf 140200686117023)) (node (lf 140752589668560) (lf 1103478676064174106) (lf 140752589668560) (lf 140752589668560)) (lf 3514795))) (node (node (node (lf 73735) (lf 94563637493771) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 139648446398492) (lf 11611185285) (lf 11611185285)) (node (lf 5436416071) (lf 131948912230484) (lf 5436416071) (lf 5436416071)) (node (lf 131407411994799) (lf 1103496270666399806) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 128656283328584) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 1026940573351444524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 139653682036832) (lf 7449862223) (lf 7449862223)) (node (lf 1148553160883421374) (lf 7453376393276635529224) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 711652314142883974) (lf 123154631426144) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098979476296319124) (lf 1026940573888315444) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5839069209) (lf 12349177868) (lf 5839069209) (lf 5839069209)) (node (lf 3178801) (lf 7453376403172240179226) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 1008889885857857560) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744825) (lf 1035933475465379904) (lf 141300197744825) (lf 141300197744825)) (node (lf 23891583012) (lf 1103486373048336416) (lf 23891583012) (lf 23891583012)) (lf 3375481))) (node (node (node (lf 13490135177) (lf 864790088797028363) (lf 13490135177) (lf 13490135177)) (node (lf 15503646887) (lf 1144039660147474460) (lf 15503646887) (lf 15503646887)) (node (lf 113813212455107) (lf 125352379449428) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317723467824) (lf 1103503968455868496) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14027071633) (lf 5772050443) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 7084369478396991160372) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 16442884116) (lf 62127843418185) (lf 62127843418185)) (node (lf 3449251) (lf 828755799320117260) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462613) (lf 17046757496) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 139653681676340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 1103478675661520916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440961) (lf 891813892429758502) (lf 3440961) (lf 3440961))) (node (node (lf 53328528777241) (lf 139648178257944) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 128656282927176) (lf 13356277955) (lf 13356277955)) (node (lf 16577781959) (lf 1103490771363348516) (lf 16577781959) (lf 16577781959)) (lf 810731504870522904)))) (node (node (node (node (lf 1204363) (lf 810733704162213916) (lf 1204363) (lf 1204363)) (node (lf 123708011454617) (lf 1053941279320604700) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342723) (lf 1144046260170129480) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407411765419) (lf 1103490771766001706) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112710479126669) (lf 98965107179572) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994466657705893576714) (lf 1144014372453400620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495239061920104516) (lf 1080989262411497558) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859795) (lf 7305586267904576503816) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 17046339591) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 900818889574252596) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579089) (lf 1103469878763061256) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293463) (lf 828759098391920660) (lf 3293463) (lf 3293463))) (node (node (lf 14698143899) (lf 8264952076524132401176) (lf 14698143899) (lf 14698143899)) (node (lf 11946770586) (lf 981894682815037504) (lf 11946770586) (lf 11946770586)) (node (lf 1144037465621381278) (lf 1103489670912180246) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342673) (lf 1071971072872398928) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 128653330571292) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 918820091528314908) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1144037464345411660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906480301) (lf 134702926594110) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433745) (lf 139650862735424) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 119858310840364) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 126458467909734) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141304358953151) (lf 8191147077034557440008) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 810731505810817156) (lf 125358956118027) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388627) (lf 1080962874132299828) (lf 12282388627) (lf 12282388627)) (node (lf 6376054855) (lf 1103464381473275916) (lf 6376054855) (lf 6376054855)) (node (lf 3211559) (lf 999900282413105174) (lf 3211559) (lf 3211559))) (node (node (lf 87971467575444) (lf 918817892505059352) (lf 87971467575444) (lf 87971467575444)) (node (lf 17114325167) (lf 105561170034752) (lf 17114325167) (lf 17114325167)) (node (lf 140752589553824) (lf 1103492969715548186) (lf 140752589553824) (lf 140752589553824)) (lf 3506533))) (node (node (node (lf 1122439) (lf 119858310512651) (lf 1122439) (lf 1122439)) (node (lf 15369281669) (lf 85769960734748) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 125358956118100) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 108864805060676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957261) (lf 112159246417996) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693858444) (lf 119858311135276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 128658162253924) (lf 16040730831) (lf 16040730831)) (node (lf 17248952545) (lf 6272559594774731063308) (lf 17248952545) (lf 17248952545))) (node (node (lf 1253401) (lf 125353654681700) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 139652607934516) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510256153) (lf 1103492968776024076) (lf 6510256153) (lf 6510256153)) (node (lf 3326257) (lf 891813892027105312) (lf 3326257) (lf 3326257))) (node (node (lf 10805829783) (lf 83570937479192) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695665) (lf 918844283200045128) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 1103492970118201376) (lf 15906676901) (lf 15906676901)) (lf 3473785))) (node (node (node (lf 221195) (lf 98965106884660) (lf 221195) (lf 221195)) (node (lf 11208532105) (lf 139653681479708) (lf 11208532105) (lf 11208532105)) (node (lf 129206375243971) (lf 15704457300) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194321) (lf 7231754255613330292744) (lf 16175194321) (lf 16175194321))) (node (node (lf 1543675923) (lf 123154362794068) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 8855256909476329340980) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192721) (lf 16443015204) (lf 62128917192721) (lf 62128917192721)) (node (lf 3227913) (lf 8781415867995595816972) (lf 3227913) (lf 3227913))) (node (node (lf 101715631349909) (lf 702645110525100056) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639157) (lf 864791189650931766) (lf 12416639157) (lf 12416639157)) (node (lf 122060489179290) (lf 1103486372243030036) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178821) (lf 7305703380186586021930) (lf 3178821) (lf 3178821))) (node (node (lf 87046200935750735069642768) (lf 774704903452196892) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 1008926176720977992) (lf 13624729795) (lf 13624729795)) (node (lf 15504023753) (lf 1103512761596231716) (lf 15504023753) (lf 15504023753)) (lf 864774695634010123))))))
set_option maxRecDepth 524288 in
private def p29534 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f602e843c8877017421d409380fa024a21cc05d0871110602e8440887f017421f414d80b205320a7c059029d052e02c814a88e7020c2394475810611d204ac07d01290a9604082a48543020415047b78fba1eea3c8c7e90f211d363f4874c8e4f1fa439346ed8faa1bb239dc7d50e751c6e3ea871a8f171f9483846e78fca1b9a3bec7e50f151dee3be877a8ed71df43b547558efa1d52397c77d0e5d1ed63db87b48f4b1edc3d247978f6e1e5a396c7b70e591ef63e787c48f2b1f3c3ca47ab8f9e1ef23d4c7eb0f851dc63b887aa8f3f1dc43cf47818f8e1ea239ac7c70e691bae3f386ea8e731f9c3c046f58fce1ce2005c6f500151bc6378800a8ddf1bbc00546ed8dda002a375c6eb00151b9e373800aa0cb038402b90648f1b016c3c6502189b640827fec0891ff93f6607b8fd88917022c24540b3810a02ca057c085015d0d663548358891b022c24644918116124213cc06304f10ade04482b6888f0194223415580c205520aec06102b901e602f8078815b021405640ab810a02aa058c0850161055e03081568bc71a9c2f143578d520d5a1adc6a906b50d5635483549f77021c7dd41a3810e068a224c0650891112e032844aa0cf05dc8334fe98d523fa27f2c3ff1fc93ede0318fb6a14b1b6c35d50a38602414a850c63b0d7541968328066a057077c0308175205501be2d5846300dd427e2e6802aa13b04140acc06102b1426e3b387518f9e1d42823c0e3208d426625a8fcaa12f0f8435d863b0712099a84ac1df02b701840ad50938c7e0b62848c2e501ce0f2c1854fdd8b623f72226c0650899423e0f1859ea11b1924845c6d90da91ebe07b852c8edf1ebc3b747218fca1c8282dc07d01ba0b0401c80928e87002c82d8742a113009c2184713a07a09b602d826c816f1c4c05b508781f2421626e80d48e0f1c1c04b5083862e0352840c31901a941fe14a83e8a0fb1e0c37d47d38fa61df43bd83d0a0f705ec1bd5077870e0dca810c06308ce41da3c6c2e920411e163f3878c891f022c2474711864e0352386c0f50449001605b870d0e221f943ea86fb0f0a001421c44938116124a037c06f209a0802002c00500d500061af8000a0f341e4249479b805e025a3a4c6ff0e91140e3cd8502a0f3007406a50778bf2112a38bc717016d41d605b870d0fca1bec035507380ae059c0a650718e1a02da814c057205141be37f875aa0db059c070906b80ae01ba814c03300cd1c7e0b380e105c600022d4c3cb061d001e2d485068003015c00087af0e8609ac00380032051000602b87030e3e0002834c1a503fd1d2e3d7874aa0cf041482847898ee21e22383c707016d1c3e38780b6a0cb41340fe50458dfe1c2a14fc081053d0b5604280f105aa4112831c21f0b7d41863ed8776a0bf41744d28b3d023e287a82ed05d023a0484528505d939a04944c2505b8f5e1bc23edc7dd0fb51c5638a80b68f431fa43d050598c0619aa82bc51b0d1d415614a83eaa06703bc81947198e321f9c37e505389be035239ec0ed0e791f3605e80c30f99414603081eb06ce05523a3c7e50e8d413e0f780d48e831f543a0504d8e661bfe3ea86fea08f016c823504b82ce07f2824c3472037406c35950478062019a384c7e70e11411602580aaa07708641f6503580b640ea383c70d0fca1c1a3c3c0dd05820c3239ec085008202aa379c0410086070a374c73d0e861ba437986fb0f0e40d2821c711016d40d681a806aa0831f543c2503f83d601841b3815aa07b1d0c3d78786a07708cc136400180ce00040a5475981260c2c38487e70eb140e6045903789b203523aec6f30eb940d6002843aa06702140de87cc8e3b1f9438e503180b200cc0708167205f019c80fc0b7203e1bea392c7c70e49409e813873ca05b1f9439e47838fca1e0a815c10502a940a60a580670e3a409e3f286faa04b1f9c38c4fe381163f8a811c743016e1bcc38a5021846609aa80fc7e50e191f3602480aa8df31be43e6501d813e130280dc7d90ec71fa43b150158d52405237bc7db0dee1ddc1e6501986060f3280bc0f70451405619983568ee70f3c1b087730edb1fac3b6501383f20f3a3b2c765079e1bdc3bb50118a3e1a3a807c7290f471f743d1500d843216fa805c39b073a0d0415b50098e52401e3ee8764a00b0cbc18d80d4a00719e435d5001813e085c0e04fff8d261aea7fec2f7056d3fee20d800b0efe1f9437347b18c62120425c45338fb61f743d845298a5203042994ff98022009c2154237846e08d41cf4ff787360e7c044823505f20ada7fac3b107353f361ff8fcc9fe7022c27083ff09253fc6354838906a93fbe27381ed0b313fb636e86ba9fd703040688224888b01942224fe9866a0d527f3c0c7019a00aa7f2c06509c211127f1c4e309253f8627580d49fbf042c29c4fdd89ba3f6e0f185988f5b1f943d6422d817603241144227845a02f41134fd98b6213742984fd7819e08a27eac0f506613f4e28087830fca1e6a7e8c6ab0c1d3f3e17a86689f9b022c270848a9f9716d435d4fc98b5e1aea7e3c1e3044608942cdc6e30d75165e2cd80d10b2d3f1634a86ba9f871acc2eb8fc18fb21ee63f487b89f7f18fc35d4fbd8a1e148c06a4fbb822a068a64bcfbb18da152c64b4fbb8aa2157462b4fb9860e19da7dbc23905ee09e27dac30705853ece27b84fd1879) (ReplayFast.packedGroup 6 0x200c09287f69053489c40d81211051489e08f811d10fd48968b887d8a01f024480752238d561b3a8f0c6ad07664782910c4130ba947b68f687670695487e0f091a0a43b10548b8521b838206fc02480aea433120425f52178baa127c3cb87bea42b1adc23d84bca42718fc05482daa01f06d4807853ca11300448445211809a02ca86ac08b01124352907c7b70f9548362eb9177a2ee1f02905c7630695401e8038346a4130214044863d04c60b72903c25505ad481612a835aa40716142d6520187461b428ffc8a3024a211a8fec4f70ce147ee04580870afd47e6122834aa3ef087c1f651ef8116022486480850046003c31891eea1cf18b487351f5882e17528f9c6350d7547c62cc86d4905b18dc41651ef897e12f428a842ea3db1eac2eb51eb8bae47a63d58766a3cf1f6435951e5823a0d223fdc085010e1fea8f1c2451f8520b604580850a3612f2402c08b010e162c2bf47fb843207023f9c7f3105a1fec0928804905b047c08e88828fe71fcc40f81211059478636e86d28bdf17bc35251dd810a02248ee51df8c720b6a873c08b0112439a8eec31d05b5476e12a82dca3b31aa435d51d78a6212f28eac01f001e1aa40a051d384220fa28e8c085010e084c0e051cf803e030c0ae51cd860619d28e5c6490d1d472602680aea38f03e429751c580b608bc37344cf8106133c3c551c385d6076c82151c18a76125c6124249845e09228dfc13506b546f602491bc8b0f16942c34f658b4a16ac7b251bd81e20b3405751bb81ea46e60f080d4895b12b435d51b781ea46d60f180d4a36713a42254fc18bb63f0435951b1a3420354043839e91cf46c4461841511cd46c620b841111a546be33986f90fbd46b63158631091546ae2638459223610fa8d4c02f093202528d3c04f027d46963f4870aa347411404950b1807a42c28d0c08905f203527f9cff31f9a467e3188624a33b038c033471988c214ec034871902510a7e119829ea337014c01551998db61b3a8cbc5c90d5e1a928cac3230c7e464e05082da85c30b8411882bb053d4646337830ea31f0794086815c88671384219518d8122129439581b28eef401c3bb518b87560cec1cc51898152071286bc3ed21ae16fa8c3c7b90bad461618e83eca30704cc1ab414384aa0d5209ec143002204f28c0c2f9078d45fe31686baa2fb03cc297443387fe111a214c429002a10ca8bdc0f3015d45e602684af07f210aa8bbc76b068d45d635085e2a2e70cd41cf51718f7217528b7c417094545b603e8081125945ae19a8358a2d30e2c1ad5167815245960cd81c2a2c71b7c35d51618dbe14842df515f855e0e7a8aec7db0d65456e2e08622a2b308641f45157890215ea8aac47d0af5454e370832b07d9454635390a0a29f1b8435d45c5881617522e1c5c50b8600aa388c69b0af50c5618a8710a29b066c2be514b8ca2193c06a91450a4e16f28a4c65101a9451e83083cea28b085c10380d4a287184c367492d860e0b12485c92d1215259609281b2925b24b42a58964a2831a54818513f87460f3a89ec2af0c4944ee1578398a27308d415b5137810601f4898513587123fa2899c31d07cd44c627c84a0a25f0c0c0f883eaa25b066c2be86cb073544ae03f807d225307e40d851278d221aea892c4dd0a4e03520d6c07f010601f40d684a10e571e543955123810a03bc06a5121809a02b288fc48f09260fe4260511d8876446e83e806aa10b078c07b9084a23306ac04951178b8e188a88ac03508aa10ec83e80689f17116c2308f8aa22701040565111810e163c2c580d50032068a887c63f097d44361e581cd20c9442e1c3815c8297075c1af814aa19318bc86451098df601aa883c03300d5427e2e7909ea20b13742cf510388061004352510187fa10aa87fc4db088d43f632786cea1f708bc814902704d543e61998354a1ef426c16150f589921e2a879c06103d60352878c79f0a0d43be0f68154a1db18c431450eb8cb21b3a874c62d21cf1924313468da1b60f1a343c68d0d0e1aea872c0d921c700bc03350e18dba1b4286fc6370d7543760e9818ea1b70cec1cf50d9875e035286bc2f303de421a7f0c1ef1fc1199e334866721ab171c31450d387e210e2868c64b01a9433e082815ca14707ac03090a2a19b0ff421750c189d643027f0c3011fc1432e273844aa1931704314471b8e361c2a863c62d0c51431623185ab20d6430e82681fea1831b3485b50bf89b642e285ec3470ec61dd41e64379a17603bc1bc50bb8d121a1435d50b987ee1112281c78b0a0542de1808668a16b009413350b3825e093c01550b18a7604a2857c6c50d751d263a4829ea15b01ac813878ca1571bfc03550a989d20fdc22350a78d520e4284cc63305b141ce0f5810502a941c61fb8465085d40c631886ba8fd71b3418083c68fd31bfc03347e781e612cc05747e587ee10ba3eec63305b51f56269853f08710ff61fe83fb0d491f3e18086c3078d1d6606e803905821d623e3c0f70a550de629890990a590dc61b8869d06f11f1681e843a80df015c037475980fa1d62383c07d0e0d1ba602e86e88f87072c81840078992001a2d4c2e50b511eee0e590728e3f072c38f479b80fa1e6a035c05700d5019e02b806680db015c036406980ae01a2135c05b04d5025e03e809685470204151418f80fe063a0c8c07f0321)) (q (ReplayFast.packedGroup 6 0x179c4954eb39d3e3aa42a085a712491a2e0a3844f019a02ec032806100be0a5468c868b1d8a3a6c69484530d0e3b0c29884b11d633f2c759468b9a32113c06680bb00ca018402f868b0a623a0e22d8f3d1c8611842a0816b1f26201c2588e7f9f96062268cc0651da2177622d84631f3112a62308e5c828f051c22d84a88bb709148f644f1869a47a42ed44a99a324a240a384f1089e0194030801d001a12a423084631f523e647a28e6b052205ac2df8f7302fe1aec14a85dd1f1a10b431f84b70fea0b0478745af85d240d2254d289028e16bc2d8806100be12a40c48f5f25151c7e93e852c8963033405d84b124da14b2254c14708c24a242d785b109521c7c0328e5d21751c7e30492288953051c23092890b5e16c42789279089e019473f8f6109520a547c544a980ca01847a081cb02ce038472e80631ef202ec066852d0e3e0d741af8fa109520f2410086bb0e6612d437f90e31e1512a603280631ef20b8c72e80bb019a14b424a80cb0192015400d87eb1f5a1aec254863f0c6212d47d382b71e1613447c0802f252139fe05d844f019a14b4944814709e23b2425886ba917f22ec2b08814917722ac1838914902b25cc18388bc8fdb038c03280631ed23bc401982c1234a1e6a2d7c4f1089e033405d80651cde11842318fab25263ec2278c06509e2116c3f688150b5e0a547c7481580ca0a542318f8c89e3116c03280630fda13c47be85af1d691fb67cd84630b5e3e62278c2e30fda038c0b5846309e2075c00044f18db61b8c06580c900ca13c41e3838710291fb603280611e8e118c2d78f4489e33e8c2d78fa4828f4a2468c844f00ca018402f8ebf1cfe3b4445f8eb51db23a7c22e8ecf05223ac411781470dc61b7c36d85b3052a3aa475d816901d2205474183cb0fda13c445d4e8380be019406580c9095b3b2c1c383c6828f017c03282911d62018474f8d311db2015400e800d0b7e05fc35d85dd052a10b475d8495095a12dc31f80eb05c63b5c74084c500720b0438387f5028e216a3f6c2e3039601541af83cb04d61fb481148bf9da2017c75f844f00c2115c2298ea11da6150c74186e30db616cc14a8eab1d7a05a440a80cb0192017c45f83cb070e0f1c7664e8380be34dc065801d001a006c35d85dd052a10b475e84b70c7e18c442d8eb71d053b46032805f1d733b1422b8ec69cff4a2475f806500c2017c2d88e7f1d8a3a6c759cea503124a1273fce7f0176113c066852d1d66496c85d4eb38176113c066852d003a003493e4eaf801a45ec753c6390d7539fe9448ebf2036496c14885b10b5e032c032806100be006c73f8e9f1d5205a414a8ebb0d7618fc31884b5056e3a0475687f5071a3b7273fc5b1089e018402f84531d3a3a9c0e582951d72039c7e4805f00c63acc1718eaf092a032c02a801b095218fc31884b51da20adc73f84cd1d5a00e4383525b80ca017c69884531a5d406e2278ec909624a247e48ebe9dbb21244348edba0360d22756c2bd05823ab276ac93311620c1c42d4ec9803a0034353842e9d7f113c06680bb00ca017c7648edb24b6115c2298edd1daa0a4494a86b70dc61b7c14a88b10a5a24cc75f84b3060e0b7c42d529580be019476d84531daa115c76e8d39089e033405d9293a1761aec258852ca5230af4383528f80320034354813ea51b066c92448df91ce237c2098904a49b1ab492644a9819a02ec34284a90a593ca686190289d6b01940318eb51ef53c5e2318f729a333464032805f1d263c5c793c4631e4d3c5e02f80651a323a4c79480611e2e4a242d8818302d64a2e403854910054a2693c89530aaa249268cc45b1a314a1e00e800d08554a160b48543100d3a5622b8e94a5070bac0005281871a050293fc4551f2d1c6e0d5871aa4ef118c93b527d8c1210b293dc4810c4549e62b3854f126949de22b8d3380be019469952758c7e02a4260527387ea11ca938c869113e09144ae4d1980be3462937c2450bb549b600e800d0c6e1774216471b812a1c6c094526b88be3b1288ec00900064472934c7390df9499e19283eca4cb23140928824a4af018402f9256a4c70cd41ab445f88b2117c7c952618c7a1aea88ac3f122293ad6032806300be115c2318eb491a323442a3855b118d234646885491249497e837830ca4bb0334064859e9013202492e89250ad2231a92ec5530aae2342404c8091002153c403525b80ca018402f8ea30a863b6a92cc1691d35495e78c92571d1e018402f81611d35495e0308f1900be3a9278ccf1902ce05b478a4f199e32058c796525581760334929d0bb0a6149460cd81bea49f1d8c1a4522787620faa414c829244d49360318061077a0cec1bd4f5f80ca018402f8f3d1d8a059c7af51758c7a098c8ba8354a497018c030833306ed1ba6374826c8ee707440e98772a4930cec1cd524787e2114c21c524594b615445335243845e4906176826ca15710ec05a826c8f3b1404855879ca47f01040768078a47b13a422350fd8db243f291dc4af24730fe424552378d5a1b4275bc2b9057a0adc75b523581de06e40555233880e1a920bac17502ad0446088815ca463088428e85bca45f139430d8407091948b628e91450b7948ae1c183e8930348ac916898102422932916c11d024a2722915c9a11436047c59c5229803a003436f85bf22c2146c21652278fde) (ReplayFast.packedGroup 6 0x23c409284171b01249678c8e9b1e3205a475248ff98f6105c62147ed805e1fb245fc22f05d609aa41bc0ed222520a6370868e901317cc91e47ef84723ff23f6c0d92346019a3f4c10d20a11eee31885cd08fe188a3acc6df1d4d198e018919c8cc3198406986628e930abc16c473b859a1c7e02680aa8deb15342a9855918dd01e6023846b00f116d62da88ff0aa223d22dac55d0a96249229cc0cd0176019402f801d001a182c30684310a5e11ba258d2250d65051e2f39240800300040a3845b00c2017c227845708a63a8474e84b1251214e47448ea28a73018402f8d1b1f9112a60d585b487c313349394379837202b2125c5770345058e1ca83ea829714e435241478002150c74240978f0a11ca000cd33028e018403280971e7a058c721800100be046422785dd030e49542d88e811f35025e0008d33028e113c06680bb00ca007400682950952052c0b884631f1a1c7c03283791e0603640188495012e1bf4033409781b201940308f3b00c63dd40188709012a025c14881a91eda3d4c15f87e91efe43ec1ca835f1f11052e22784a91d9200040a38d330062019400e800d0e76058c0a583791d6a411c37e86f505223c5c1179287096e10bc2e9824b0d760f8430488be82971cec0b180e30062113c03287491d6a411c37d86fd0e3a1c2437a82911e2e052c2318f0e829708bc00e800d02960b0424a824b0ba610b23a4c0cd01760074006871f094e12540b180e31d9200c403386fb0dfa1c7438482910fda0b8c0a5874921763f620a5c065012a025c0d4868b057a052c7a683951ed51d2603280551e223c340ec84ce8e77038c0188065089e018423181711e8a019c37e87030e121d741bc8ee50e76125404b82c105223cd239dc06100ca018c79b82e3019a02ec00e800d0a5a10b433685e1061a0b0479a43799d9203341bc4249858208bc17187590b6a0f24385873b0e820924135834506ba0e422dac2c10125052e03280611e6a3dc407f814a89530004699814700ca12a42da473385220d6238dc30707a112a614a8065089e033405d8f8b09521c6c342852d0c7e1ccc76a87490a9221523a4c54911751cce10f8219071220a2254c06509521cca38dc065089e12a406680bb1f9614c434486ba8b6b118c2308fa8853f075c9414001800201946ee400180ca018438d8001053e16d40e592771e8916d6699814702da0384018806500c6018493b8f7b1e8a3e3407f90470df6202438e85a30b6a1eea14fd277053d0ba60e59064853f1c6c03282951f31000638d8d33028e05b407080bb00ca018c030800d034a06ac0d387ef1ef63d147878f59039602ac15c800105aa0b347b98f83205208bc1748748800301840328f4500c63dec7c687e9208e000437d8fa30e8e0e5414f8f828fdf118c69947e980ca0b8c17582e91f120e547bf471b8e36072c0308065039e3d1c6d18d33028e05b402f8119089e1fa47e48e83030634640e287ee8fd301840328da30e67113c92a471b9a66051c0b680e10062113c06680bb0e6614ac29884950fd242ec08c844f00ca01843538ec91b4639746ae81c501fe06ac38d8415106d1fa606680bb089e14c42958065096612a485d47339a66051c0b680e100623a2c3f487329d17168c699814702da03840ff8e8380ca051c6998e8b035605b408c844f1d0612c42308f0a9d0701840328ee51aba017c7e48e831e213a2e0d2816d00ca017c08c80bb00c2003405684b3096a118472e8f411f923eac741c1831d0315044034e7d835639f2119c08104661baa73ec0db0129346635b80cd017612d4757852c91bf113c46f480982ce430c033468b8582025a2fec3df0d751516117826a895b12b476284611f2512b622d84531d85051e0a384ad1a323a542a2868b0b0a113c02f84570a7e17f4404892502fe3af2345c06500be16140308ed91d3e16942a089250bfb16e40bf89350ada201a2a2cd190b0a0194030845b08c63d140b58541100e05fc49a85b90ace2492256c4ad08b6051c2569289089e019403180610a8a3cdc23085410bfa3de22a2c1470d1612b42a29289089e033405d806500c2015473e8da31e76118407182e31e8212c485d82911f9614b479a8f2f094e00cc0b981cf1e86019c26786fa9cfb12b40b581470a8a1504403838d126a3b6c44245b58a9e15544a94545895a051c03280610a8a116c79e85411d9515162568065028e113c030805f1d0512b60a3844f00ca018402f84ad1d8a3a6c694853f08a63b0c2588eb11d9512b62a28147089e12b4404817f0b6a14fc76545b580ca018402f8eb2895b051c2a2868b0b0a12b436f85bb02fe4a3c85d44ad8b0a113c06680cb01760194030805f001a006c2968e891a623aec74f8541095a1aec2dd863f0c6212d442d8ed5056e39f474044ad81960324032805f0dc61b6c2da893511623aa42b683cb095a201a744c53f1d0b24d42b088f49cfb425c75645fd9d9212c435d86db127515163458147089e033405d806500c6018402f80551d1a3a4c7478d171d0a3a2c26981d90a8a0b8c2298e9109623afc4588ecb0bfa14b4499849509660c241838e7d0e0e0a4401c8e888bfb017c0318e8b00ca3a4c00e800d0a3619fc2168e970bfa3ada765c9250ace24d275fc0cd0176166c9294e9580ca3a5422d8f269d2b019402f8e951d253af62d38eaa9d6f))) (q (q (ReplayFast.packedGroup 6 0x22c153819f01aa3ad411488b7107604940fc8d6e9d6b1b744b74eb3872a1aec34886d301160a9c0cf896f01a93ac600088d69d5b06847564ea39d4616942d58f650a763c72751cea31f5e169c7b14ead81162254155802a9d5315742a38b50963f156c2ae8b1e9d4714ec79585a71e351e76072879c9d3b07b40ae4e9784b642ca749c0e5218901be072806e8953039c2544e7d8826485a711c0eb2321371602d91c28b0f13242c34db581ca46aa6b0c1e922211d2631987488d1700e4345423380b608ca6a1c2f32375223e01b9118800f03a400345a981ce16a2125c1e904951cee078873a90cf00dc73e47f98dc2499a0bac1df02e91fae0f787ea8f3703643cd4753866a0e62397c62f22b506b6397886b015d058e0d6862d02c618bc4ad87f9111e01f404180810c66219c12282c70ea61e5c2518417122d252e02582669263180c30684469217123c2468405229921ae009801510570adc069848c8fb71adc36786d50d360e542be46e98bce1ba23d9c19b0afd1e660cd87958afa1a8c1cf472f817e030415b8029091906b60b187f9111e020c03e808112d206b431a8959048a0b1c3a987970946105c488472b89d60bec06a41b1a0120d220d6c9690c7221920b1c7f9035a058c0d887950f321cbc4a0872b107a20ac3d98585111e125403f807d09f216b40f8890b0336350c90d80f31b891cae03f807d0c2706cc092891083632504435888e82c71fe4447808300fa0204319862f02c6217c49f88fd048a105c163872b0945058e3fc81ad0c2618cc0d8888f092a1adc041807d010215dc0cd8e231ac202c407780f102c51cae3aa87988363223c0d887db0e5618cc4988e9d0c5e020c03e894b094636d44b08417124536d62c58e93082e23f24a5c7990eaa3ab48b68e96926344dc3cc872f0eaa44ac8b688188e571f6c0d8888f107a25c44a0858b0e551f6e3ed890b8c6601fc03e80811282066c6da82d31a851f6e0d8888f0fb621948b687530f2e2504435d13710573a742c589708fb706c43ed916d0c26066c42f47db8c5e1d3c3db86130336217c49f82450bad184e03f80830102370430c8db48363223c45c86330c5e242c3a98797226e22cc74e858b118106b63fc81ad0c26223c35b808300fa20ac0d884a109de16da0d8c1b10c5e18cc3c987990fb61d54485916d10d5242e03e8081109a1fc445a482b836218bc319888f00fa020474e91370f261e643ed8755105506c6447883d117206c4395ce9d226e1cac89541b1911e1adc03f808300fa16dc2dd84ef03e2128439581b08c27223c24a86b70c26066c2be857f0d361a8c29a839f0c32123427286cf12e1184e447849512623a744a0894b0d6e01fc041807d0102242c27785bd1d46184c30a8efb03723d42751c6b7121613bc2de82170c6619b403e80810d9e1b5434e8699077e0cc4751839f1d523bfc3378ef49d4701fc04183950c323d743378f54921718cc35b807f010601f475186cf24461b5434e86990d5a242c1df8eb1072a18647db8eeb1e9e3d6c7ae85e722f603cc7ab800d2436136c90f4eb1921601f4040862b073e3fcc7548efd1dfe3be426c85e7235a3bbc01482789d5318ac31986b7037216f426c917b002a46b2751c63300f601fc041807d0102184c30a865b0cb23e1477d8f5122f603cc0c9800d01a924c644791370f261e643ed875500fa02044a086330c5e20ae43582c5058e0c1c12288b4835b1fe4336888f0d6e020c03e81ad1d3a13e489b87990f2e1cbc3aa87d1105624c475183b11d521b54369869d0d563fd41cc81b91bba3582498c6331222151c4984ea39d5a18bc4b8482b8d6e20ac751862f1d5a0ec436a86d30c2a3abe34e83989d5b01f404088710fe22582754c3b10d6e1b541f5864323993a8e35b807f00fa020441e897110ca06c41d8912f05893a8618183ea90571adc03f807d0c6620f44b881b1076207c418e83ea835b1fe444786b70b6e16ec27781f101ee086410f81ad10551fc612282c6835b12543fc813d035a18cc0588ea1024204943f84ea1810601f40408edf0c323b820d6c83d20ba06b274fce9f10c618bc432482b911e1adc03f808300fa020448886330c5e215c4838245058e1d4c3968797094213bc2de81f1043206c44154e9f8c7a18cc4ac4e9d911e020c03e808112a218cc3178861129a091416387530f2e128c20b89009d2f162c42f486b8d6621aa74ac2190b793a4e749894c911f223c317863b11d5223e44788e90c622562749c58b127d223e450888f0c6618fc47548a1810201f412282c7112f401c3a7488f90a218c4432481d86760dca3fcc81d0ff221ec74a889d112e224c209888e912f18bc44b488f810601f427b84a1110f1e4c3db85d48ff31fe440ece9f10f91fe63fc888f1142154444347f99d263a5444e860b11263a7444b863310960c1c43b888d0d6e01fc44084171d2e16ec10f82190ff2207408f918c9d3b3a5444e8e9f10fa13e474e888e9d3f18c444b4e9d89de223435b85b71d2f162c4524e958c5a225a749c89700fa0204319884b058a18c443e862f1126020c03e87530f2e128c20b88809d230ec43684e8da04e019a745c16d00624432744c33507353a161f8843c9d07056c867818a9d0303cc0584ddd89ca0bec30f86648dd344743744d338db61b4a68cc04f0281211e451895f108e) (ReplayFast.packedGroup 6 0x30a425884130c1a2fa27cdcf9b082e3e2c53e8fa3824a3e861a48f3b9e761da27cdcf8b18893e167c28c729f272cf45ba8b6b16563e3e20b84b09f1b0ef435686d29f173d4c2a585610dbe3e262db852117ed3e1666f8c9d8a96327279bc3ff09c2123276fc19b0afa1e5434a8537080a0aac8a786bb091a1b7c06080d11fce028c0e181c1026208aa6b7c3270f3208b243cc3f910f1253e75786d2845b0c9c1168f610116253c28d86df1e1a1aec76f869707323cdc7c2494f845a31846b7894e9dbf07740f0839c9d93152c52c4ec586760eec1cc4d6f9e5e3b124a7c327129e0e7c34b86bb0db23b224a7c22d0346009c2498f27198922561cc81e7034508b61938795033e068423c847d045a022c4878ede845b0c9c3ca88951ade3d947c4800d045a3b5c7c584af09563a8c4a74f8b86420b6a7c4c08b064e11e43ca819f034211f476f4f85862a3e14180868e9e17029c16d4edf862a0b6416d80a7049a00aa6b7c479229e0c9434b82db073212ac1d690591add225623c832701163cbc36c8f0b077e1aec1d886950afa3e140068ed7112a22de28d85b6912b2254116883b121e22dc76f894e9f0b0c548c980d49e6f139479b4f7f817a3dfa7c1c5fb0c1d3e0624984d909813d3606883c6978b2f147a68cb2930b07e44c24f7f8346030401384929efb0e0c1b84f7b8002236a7bcc027002a04fa7bac54b0aba324a7b9c11906913dc621192749edb15746594f6b8a3203527b0c01d1ec13da62a88c509ecb146c7b1c6df0b6d080e10180d49ec303342494f5f862a1a3a7aec6dd0d9d3d6e29e87a50f7d3d6635585fa9eaf152c2b08bf69eab15742b08c0c9ea715742a58c9497f3152c2b08bf89ea315246534f4f86ea3b760f2810d0345350e07b8530904b0ec46a14327904a0c9c76e8cc49e8f14542db4edd9e9e1b6c35d8edd0d220f0436784e509263d1c1fc851d014213027a7cc61196615746614f4da02629927a3c493003a46827a1c1251e8307e40da4f3b8f4a14f278bc12502422622412c3271e2e209279bc3210d1d3cd62a8856717c13cae90587d88eef04943bb4f1789ca14341908f169e4f43f436c91269e2f1a3c36c8cc492fb0494090897c904b0c84412477783f21dda788c1250eef0d243bb83d0904b0c9c78b8825059e3c4424983f9003a130428f921f1e693c461678f1109260074153808b1e563c9c06a4f3587361a5c85d4f2f87823c2a795c51f052603ea412c3270926007478b82df0956022c15380a101aa2094793cf2707823b22793cf0b1d91209636f8f0d0d76487c4124f1d836206d278dc3d11e3341843594f17864e0e547858ef19de23182788c51b223d3c3636f85bc9e171b6489386d2904b1a5c1cd4327904a0c9a781c2f9245a468277fce8303113bf619182de9a871b7476e4825815211e423e808b03360aac8b381c10afa042c351839b104a243c4b5854b125d20960158d43009e0b7a193c32710493bee18e82de9df3108c2f14eb58c1a10ba412c57d0a6e1a8c34f869507361aec75a88250db63bd66408ef19952152c678482585560a9c4128c81104a3b12777c05309813bae21284c0904b20946358ee598fe3b362a88c54904b0f0423c847d011620944a7855d12d5209601591b1014e23444128ecb8aba151c6534ec999023b16678855d19ad3ad62be86950d762ddc36d8b631d522cf2468c42704ca178a193c3270556068423c88d10db611f4045896f1d693afe36d8b769d6b3ad4015851d01423b12759ca81024a320a468c47908fa022c1ca86bb0d221b4c4b782ab03422342756c1dd01a935be192882891a33ad4015851d014216f426080f500a60b7a412cc6b14d2333409291ed047e3af2193c2ab03420c9c756847908fa022c468894f1049234615581a1064e3ab423c847d011613044a78eb51d7e00aa193cead064e3b2a43cc2590bc516960008878864f0aac0d0832708f211f404585a5121e20922d2c2ab03420c9c23c847d01163acc46885310176169260ac55b0aba3052468c32711a211e404585191d6a003476b8d6e9d67145c76a48d185560684193847908fa022c44a88259d6a1696764802a864f130423c847d0116068415583271d663b94777432785560684260847d01160c9c21184271d6200aa1efc00110490c9e260847908fa022c775832705560e540d084c108fa022c2128ed7005602ec1ef8ecd116e225441d812503f23c742d28f1a87bf181436e806100be23441ef83e324ae060440748d180c6018416f829106e21ac2193c2ab0342130423c847d0116234475983271dcb109c0158de380022312193c08b085e00340298eb505be03d4193832314a22fa463e8bb309fa07e46f14eb38116109475948d185560684260847908fa022c7728eef084e23440154eef81163bae217800d00a63af475a4ee58d6a0e5c2bc86a50556130423e84230c0a1742770c07703053b7e09281f91ad93b7636a86d30d56377276bc10702813b562ad855d0a8e2fea768c55113853b360ee82289d973ab423c847d011606841ca82ab0d761a44369896f1d6a00ac7628ec981f2095c16f4ec589823afe0298ebd863e0b7a756c47908fa022c05380a11d5a253c75ac2a7033e0352756cead1d693aee17d90589d6f16942d58de49d6b022c0d082ab1d67243c0154ead9d5a06840a08eb31adf)) (q (ReplayFast.packedGroup 6 0x32547658ee48ea32bbc6778245217a0d1c1d18767073a1d44161c29d05854a762b2929ca5431b6486f529f93d64a762a589d6a53718342a75299882612c294bd11101a935be19d8d6f10394a5605281c4a0f3022c83c5289833611f49449190a00f091480352938686326a85ac04f21694a463ba871aa51f0c1c85e528b8eaa1f02944c131014a070a942d1870f911f4e3e98676a4e70c1c7dc927307994a0e27185989ed714247b5527d8c821aea93cc1bf0382012409f52778df23ee28d6d1ad0b0149ce37c87788e671ccc1ab452b81a214aa8e3d1c701f2034c198526d89d616628f8c6dd23e1499e35586d0a4b70e348c1525583760d62929c307157d490602681c2a3030e7c8c0839aa47b03042cf5233878e402a916c4e309193d86305854e99af3d8466b52298232475a911c7df0f7a17aa90dc32907d530be2a58c2ea42f1a7436851f98aa2308a8f4c1fb07a1475e0df81c301de02ba80dc3070ded3e0621085e29e6b18ec00a80a5084e3e0258fcc710ace2fba58dcb1b163e159c58a4b1b9636158459b4ed58186406a5f2c085011602e406391d6900300044004017810e005c8d2454f97ca3b5479a854ea38746441cc50b3803608f415880d497cb2f9485991c297cb313c637855517c9473604380211935407607b901ca37746ec4dd8c6f2387303c2a48c98a3773b545f9854f98b2153c5f651ad89c6167a8d5d1ab133f267c2ac8b46a35715ac2a8899ca34b0e6c1ce80892321467604380890739464e2758fda97e715ac2a88567137126ee4dd85590ada2fca4ddc9bb0aaa275a8c8c341068600aa8c6c087010a070a8b8c20f038a03b40c14edf9dbe44628b6c3b107d1459e40a8868a2b706fc0e180ef045533be677830715dd3e067c084bea27f0c1c1e6512f85f61b4288ec0d30b31446636e83b10da5444e14785e2a22308541f54b2b8d5e2caa80dc0cf03de402a622c29d18891d963b283469ffb0e8c36a4fb186760ef41cd4f8b86760ef41cc4f7f824a0d22797c4f91e5d32566358c950a9633527b1c3070ce53d862ae8c809a9702446a54f2f81223592666c2811039209641286dd19993c9e3678cc49e3708fc8244f0d848a3f02781c1b7034539f602480aa97ef15442b38bf68b971abc2e586a49adf1fbc1cc4c9b873e0e6c17c82b6988b0e8c1ce4c3583f23c6a5e2c6a1073109ce13985cb047908ee19d83b9073108b611d822d18c12cf618186f78dee1aca485c3c707311f6e19d83a0845b18243ed86d9047630d431b822d1216221c7868f271679242e11d8cc304761f6c4858c35045a2f1428b8f54978b3d8431b8f2709260fe4622865100520adc64d80150db213040558f7f0d661f8c3bd8bc507461b4c34e83a0986b1f6c36c823b091e13642db8c349967478c56d4c35847611c43068c3492171b6411d83b112161b5411684e5091d326e31b86d90d76253c34b8f2f2362147c80e4c4589260fe431b86d91ec2022c84583bf0782035428f868f01e21302485c6d907621b544a784e50ca2242c249422d8c6e08ec7b0808b045a3cbc7938314986b32dc6598c351cfa300a443c4d9110d2cf67b0808b0926447c00a80ef0d7648d40558697073e0e6c1038f02953f014c2174a95882e45c2193c2771f6108b611683272425287e2a58c9a921700a415b48878a36123a3edc23b19891e8e54f8ad30292266231ac0ef0155128e08f89a88477221c31c863504762b147c58b3c8477221c31b86350c7211c411d87db09461e8c5388a431f1e29f23d1ca95188a337c3d18aee8947128c50f47db8f32242c27287da999b0ec44a7423b910e18dc31c823b14fe18dc31a863920352dae1dd91a0847708ec3cc48878c122dac4438d6f1ff9304e0cf83c10afa1a6c3694b6b967a221e30488868f531ea43eb4887999a1b647b28d6f110e287c5038f8914e122de0f8913e910f33344438d6f16d6304c09286d90bb62bbc45b8f629827304c66f4b6b96d62dd425884150c1a2c7280cc3a320313da67b48c68a1f70cac1f34ccd999a3202871c551166543160fc83d0a1871abc1bb50b38a9615845f950978af21a92840c0cf04453d960cd9034999b221c6668cf09ec715745724ccd8aba152c7b28c94982715842ae8c13199a145c7b15061865620a282cc51b0b7941461969080a08f152c5a34b2b84ee41da443cd6f0c12221c5958ffd958a3e2e6398f89848a4832595c609167a221e6b78f8b1656221c7c48a43140e29c420b824522ee17627c4ca1f16573c9c48548879f1635bc4438a95024a337c7fe8c448f47105c04887a2952b3d4c36c854b0ac23e22443c47109472cac54a8b6b082e024444384a2a047012c0594f3b848a0d1a435c405246520ae12284171e760d323d1c12509461e4c3d1853c847720ac43581ad0fde022c485819b0382034c06884831fce15f40e1900b04761a6c09f817502fe084481150359f8a15f2811c377078d3e2e7c58c80a0372ddc0928ce1188e105c79d91f915e1402627280d49ffb105c7d04ff386760eac1cd4fb18d5e20727c5cf8b19e120ae012802710553ebe02580ac9f5b15445244fab86420b622e8c4d90b6d101e20385d09adf18246b74fa7847e0d1a7d2c4d909ca1a3a7cdc537034215f273ec4f51cf93e4e20b8fa29f0b049476d4edf8d3a3fd26b7cd6f1dbe3e4c7c28f9b18fe) (ReplayFast.packedGroup 6 0x2f1288fc6332279221e2da89190a8e254a247c48f0c6e221c88f4743845e1d0c45f44a9806e12a2711c2e71c4545b636e916ca2971b6495c510f8152443a74ac6e31d29234631f88d08d170374345488f8c62486206dc0db111d05d608281748493036412448478d4e211a794c6d922951dce0e487728f8b038479441478bce1f140a35319a2c62bba189c323062603525c6c6db17194c5e0288ff90275197e355865f0da14c5636d85ba8f9745743e5442b80a210aa989c15d06730ce41ab53118b2216f2987c0f720a54c3636882fb225e0e7408981a2970f2e1c5cb530b8746451e8a386b2a293193c8a4530985ea46da983c3b7076a0352982c22107d52e362c585bc970f2e1c2a58b8c9eab3d545f4856718d53bf604e8efca607021404584bea603021c045858084fb0dd413e837a8d1b0da43524017810e022406180c50d1a005a076c0ed015d4bfe10c9152a5fb15942b089b8a5f715845fec54b17f94be610c81c4a5ef07140e08107234d4bd6028813ea5e700ac0cb91a4935b26b434752f18666465a961c64d25861a3a976c64d0c492e76944854b0ac22e72975c08701120e7a960c08b25814ba60f7839aa5bb065c09781c290f3066443c52c58b3e15fa961c2f105ea1892295c0bd0a55055e0f2815682ab07940868154a5830fe4015414d81fe053295fc32505bd4af6202848aa54b0c04335525d88fa12e2916c537033249749168580a4bb15ec2be848d03323f9a0cac1950af92fce357833d0d4926ee5f989ba867f04bc0154337866e0ce4015433d867a0cfa3f3c04d0fcd30460f68188935b02fc060866a867f0cfc0154751935a1d422adc55b163f304458f5255815212f22adcc21190e156c66d4c118ac2157460851cd842616e286cc6b10d4908ae084810b0d49083e06080d10455080e1078202a0f302740e048798a6e15f23cac561168517fe2e08633055e18942ff887903361e541ce83010d9a07bc346487990f218cc15780a904b20b72677c6c90d4917fe2e08633055e1894314808b0d4e313483c88790d4e313415785c10c6618a431284e513aa02a49098cef05ba3fb47e785ff0bc214c42604879855e170431986290c4a139443c848aa0ff0eb486c507993aa066c3ca839d1fda49747f04ed583260e72626c6330b35275604e832305b5271695283548ea31d445db49ad989a152c6268565135912d64e2854b0aca275223bc47715de1b8c10c85bb258616fc28584b515de2dae3718219076241fc1f544b58b42066c95f81c10d2e12d435d473389de07c42df447788ee26cc3998cc4939b4bb44e649b386762bbc0cd89b320020e7c64d839b0a16006c5b54c958ab2273a626cba90ab226aa4e2c9c50ab231324d9c19b073e326c64a82b12579155e2ab92e90ac615345fd4751977e15344d947338676473457786db1f160ef491b92bb05f64b1223bcaef0e661b7c31b851b21be16fc2db8697040e4b043a89181037212f488f84771fc51d4657786df21be1a5c9608207042e1a4428d86372572163c83c92dd037212f2399c7510e662bc492a87510e662bbc9758213198a2bbc0cd81c11daa12d425592df0f661a547e44ed595de3b542df52558ea21ccc57792550a2a3d5a556c5610ada270a4c6c98d155a15b44c8498d8aaa15644c649db8ada276a399c73325e22bba963c01f258d4bc636d92f104264ad47ab52f1a5d64bbe977854b0aca2642977cabd0ab2263a975d2ed25d5273662a855913994bae97591e316654bb62a5856513b54bae2ac91e313353f062058fc08e671ccc7ab52e7a5ce15842a58aaca5cf2af42aa8aaa9eaf3d5c5f4855518a94a265cd8555175148ce91985610a962fc2919cc4d0aaa2f8a399c33525762bbc36d85150b6e16fc2c7821725ba06dc3994ed595de066c64a91810d46453496f85b3011648cc0659288992b2bbc76a82070b711d469738b7517b232543a852dd8736326c96e839ea5cf4b9c19a925b25d5155e62c89d10aae2fb2975cc7f13e2158c60c52e9937a15244ef52e795de14549739255866a2bbc97585bf0b721adc96191810336168406984e325d2495425e52eb866a2bbc10392db23020d640cd81b925d2034c2d085b70d6e447c25e52e9878e44e43a952e795de145436d85bf042631fc653854d13e14b965648ad10a9a265a971d18f037d4b86000884ea5bf066c2c052dd8036468296dc207036e460296cc0bf017a0f1a96bc2fd05354b56576824516e14b1696286db25664b4e2db85bf0b1e4512968c4970f3911261fb8448a59f144c29391b0a58b006c15b522b8dc608641d5922aa57f066c95f92c4a59b0bcc1e352cba54e0d52964c40b09614a2619a83430d46066c2c0928924f14b1e007813f23194b1657786e30432326c0e0801322f616fa961c1931da94a2e94582c8a58318dc57786df03364b0400d8c9aa583066c7b2839b073e40042c4858d23414afe0cd839b075a0ebc95ed1cd15de066c64d90010036035423c85890f654aee1e0819307354ae61df86510da14ade2c786d4a56b14542df512f877e44bc1cc52b38a3a142c06a52b18292366a2e5c5cb00554abe0cd839aa55b0e0c87dc6e121f54aae2a8855d15794aa61de86ad1add4a9e127825b00554a967fb81b706ad4a8e2a88c5a9dcb0e3c8a94ecb8c6e1302677c6e121bd32560cd8cc295df)))) (q (q (q (ReplayFast.packedGroup 6 0x15bc3c0844d106231445998a4911ee23cc1f7812302361bbc1218fc28ae701dc44482130b46113c0af853b1a5e00c403687010f021e9c2b948898816084c35388310f4e12c462848318d5235a23d3c4b10d4e1aa49c88b4883531ad42db84690d6a16dc28a871901a601dc227815f0d2a1e9c29d8d2f1cca119c0188e5d00da134c37d87830e3a4cfc21c814d1cc20fbc6cf848b0afa463c1dc81a88f4f1ad42db82130b4601dc227815f0d4e1aa42b787a70f021e0c380846718b231445998a49024601b42588d31268234e238cc213160e082c38c88310416314c03b85b108de181427380d50046113238cc213160e082c62986930d7220c438c9123224212bc275858f0c46315453086a9024a2d32418cb070d6a1aa42db8fbd111220c409288f88e33314c1058213160e1a4c35c85b10e32035427184eb0b1e188c654471980464e4a0c2d29b06ee18340c24377843e3b9218cc6930d724bb20c2c1850d221ad41bb86d10c920c621bbccaf25f6316a18ccf57194d06a6348869704ea41da0c2c18526460e1c94d83190b464e6c0af86910d2e1ad435c869525d60ee496780d50b6e16fc26185d109c6139c27582130c064e843478a5d26e60c84142829701620ddc76e81a90e32179c6918e0b1c22383c018846125a1061694d83190a264c8c0c245138d2e4baa18cc6b5041607bc2dd4185a5364e6c08c86b50d720c642898fe1030a1a3c14a8a39852e061a0c2c5b10309144e51c929b27361a4c35a86b90b6e144c06a91a1060218947ab4319a5364e6c34886970d6a0c642db90a30d9e463c8c04319a5364e6c7f083190c06432c9d143199fc21a4c35a86b909c643cc8d083190c4a1a3c28d9258a7474a6c9cd815f27424e7c5f0853b1cc23974720933f05320a543c48d2f1c5e1c1433153a18d4e1ad435c84290a3612f42df868f009a084c19080aaa73f4e7c72e8e4108b60a64697539f88a6118472182991a6128e694d939b02321a9c35a86a923fe3dec9cf85bb0b7e3f840f785130a3644948d0842905fa180c0c290cb274214ec5a0811925c628e29d0c6b90d2618947058e5d1cce179c674539f8d52084c6b4cb51147331640928a5e830b060c14c81848e3335a47338a391b9106a66988dbd1cba357406c810103521c629ceca6b024a31ba9cdd29b0d6a149c5a54c1598ee305466753998ac24e62605cc0b182a2f9a9ccc56718d11f9635387e4a72f45147de85bea72b29540908a228fe70464354918d0fe549163539244a3ff0464354918d23fe24729c9c6a70d72003c04584bd08614e460928a5aa71f06fc0c58183070e463a9c6c56513b127ce09089f2a71703c40e24c538d6a148c5a5c21d0b7d25fe354899d12fe04944e14a5d8d5229745a5812518a54e2649c855d11f12d1e01e933c94b31aa452c8b47024a313a583c6a911ea20bc0928884945f1aa45d48b07024a28ba9c3c6af06f53b7e0f181dd1dbd4e163298624a7070ef419d8fb102ae0dea249c4050aea124a9c0c6dd076644ca9bfc3b107cd4df61de8326a4030c1c33983cd0c86480294fd29f138d4dee155839ea053038c8145309809202ca974c23f1f85425e2759308950f2a1c4fc81f9152141be24087b29e6307a497441d183a207240ea8f309d57038c07380eb1d5503b6837902880830104076424ba12e0e7a089c633055e0e741cc86a10226092c314537989564dde024917aa6eb041c085857ca1f30dfc87c53738a3612e2374c4d50dd14dc606c806aa6df07340748716a6db198433284eb0da54dae26d844aa6d31b7498386d2a6cf16dc07b85baa6cb4d946d681ab1a814d960d481a71a89051e26a83f108a6051a92cc1ed091a009c0ae4a398352114c29d8a3892131f2c33b48599106216412289089d3305cc92c416982e605a474c536389c648e2826c1cb02ce41329acc5e126b141be837830aa6730bac3c543f587ea133421d4f91817a03442964f7783da056a5e8c22f04d928de7bb835f1f21055e086815689c313841ff844c931326245e889b503ee28da4c4c98914da07d44f6498983f607e44c443638c5e4ce202cc05900b60d8a9b0c63905b14d7e2408580a6bb162c2be524f8242493a2e8c5890ba215ea92fc0e324be01aa9adc2111dc94d660298266a6af0cdc015812d06ad4d4e271848a932b4d4c4ca855d131d4d565648ae70abe265a9a9c56b0aca2b02972d2ef25c94bc635492f0a6a319c4907d20f0ba93e967d2864b0c45413e28f904ea69f0c743a4534d891215ea764cec914954d2e1c2821107c94d261be9014a68f0df487c534580a64b028bec4ab22f9402e1cd8697073a022435d86310c7e402a9a1c2b315dd40de0ee808701ee40da83ac05720e91d7e3cf875e829b07642a0814ca683134c923533f899a0fd421c471980621c6299ec3f108a614ec20d533b852a1d2299cc5c10c494cde3248624a66b182c4ae5333a66624d44a9856b100d4cce4a985510aa6204a998c0e300d54cbe3068810a65b171c88f453388de13bc35985330b594cae351839aa65316d4993c887126944b634e869b22594c9626a822f028d4c8e00088c6a643187c24649298c1624a2826c0e103fa4134034531f881613bc237531d8c0a1ac298dc38f03114716350869906ed442601991c52211254e2da8952a573046476d52198db248da89ed11f055e) (ReplayFast.packedGroup 6 0x219c0d441299aba4cfc6af41238246118c09481a78d52153c5f08b170426049451d41298d6a16fc2a7412382be0614001840b024600f437e87090df61a9c21484951cd6116c1488295025237ec71b84c70d16358a091c6a708521ae43f2804d1fca12f207fc037030a036c001815f01fe048a01ec6a700da019c231845b01b239ac72e803d1ab904a681687830d4e183c2f28db5267e10fc21e80b509a61354004826d025239e42fa8e1082531a9c21484a71fb239d2091c6a71c82183c21485e50246390c22d8db500da392437d84a70ae5048e2f287e50be617e402680531c9e38146aa8def2486036474640ff806e036c29d846117c100de06d8123006e34a4697853b1a420614353860f0bca000c35c8387050e0a546918d2700b60b8c117826d0e7e1d14384878902522f8422e8d3701fe345416f82c10d16104c56140ff89b603cc29684ab1a6a020c1f986eb01fe040468d918f1a39051e55585310a52028416f41299a5e34c49cf8e84806f048c690818501b61a9c30785e5085212546948287052a348c69382e3045e09b439f87450e121e243458d15009a00dc8388d3082470a4469440378d4e00dc22984571a5e34dc01ec4b3085100de3538e85087a34bc1f7842e80071a9c0168003006200dc01e803b1a5e3454690860f085241c48bc8281051e17942598d311a6a348c6938d37099a0b8c22b8713087d036e08c80770246062c14880db006200ec69040db80ee057c0c281230232060c0c58387239e036c1438291052a04a40a386050392069c23786a7009a113c26384310f2e07942d58e6b1a6e1c640fed07d00d9079603b815f030a048c08c818303160e1c8e780db050e0a4414a8129028e1ad42df8119271e29620d3c6b50b7e1194238844d1bb237cc73281a7039e1f120e4c6b50b7e04640c1840b0a7611bc2388c4f034f3adc0e48de0828f113c079846708d2069c01e8146834f34bc6ec8e0b1c5e397407082e30dd23a2c73390a31ca1051e686853b01e60fc40a384950956106c3f6877f00da1e0c99f8d34828f069c0368d1f1a463484693822f028e039c69d90a309be34b429781cd0796168c0fe856f0ee21cda0d3c6fb0e021e0c3c092470ade130c2d1852e825301dc08c81230316036c14a8291050e18141c38183089e06140af8129093e11a40d38ddb1bb2347c29d803d00da1bec38087830f024d042b785330ae1069e07981a5239e018422786930d2e1a540d3879d092a142425584090f7e079408690b3005600b43f6806d1a5e34d469887d1267e1e0c3bf47ed8df61bf43c187390fa2397499f8e608fa314ec99e841b07e639a23dfcdbb1a3a36f401e87a7a67a49a4036479d81e61ae474080ad05720b64016918f1b7636c46d7822f0f3a01b468e479d8df61c0c3c1875d0f3a4cfc6df8ddd028e372224fc18500ee048c08c818b070e036c3028291052a04a40c1844f02be1a9c237849f03da131c844815c8f3b38c46de9091072a394a263c797092a12bc3ce8d271a6e34d46988eab0b56131c7e9933e8f3b00c403686fb0f061e9c99f8e6b0b5613143ce47a79cd239cc2d584c70f391e5e02686a71bb6347c018806d0df61e0c99f8719024e377a24fc6b50b7e06945178a5903f23adc6f041298232060c22786b50d72119423385bf08e204a427084b888e31a547f7918f09c21602094c1a50d2a04a42bd8edd08e2069c0e48d1d1b7e370c6e38dbb0062132496844718d2a15ec6ec8ddf23823782094cf370e9233f435a85bf0d4e1aa409481c9166e31bc63491e3158107262d385ab1ced04a635a85bf034a0464354853b024a3a8c7178a8716ca0c1c5854127895e10c206dc15f089e01dc091811903160e1c094803100da1c043c086fd0e121bec3c180db038a060c1488295024e463c9b241a99bb64cfc6ef41278d720b7c018844f0d4e1aa4093853b0ae2285452691e313fd049e09381c901b206a20e4c44f1ab6357c232933f1ab906a604a905b0351049e2278df91be64cfc23281268353113c7178e3508d2119499f84991cd504a608c81c50d4e1ae468f8d1505220a540d58d2105be349c1608a05141606a44ff41279aba37dc82d8e3081b711c4091811900ee062c1c38183231e057c227803100da1bf48128709024604640e280770316061435386b526ca036c0808127025242c42df84ef039203643f68095093e1e5c3df87d124de29cc7dc8a30839311a46ad412982464d940af844f006201b437e902500ee04640c5870901b6040409381c5025214ec3d38a5d1ab6351423481c91d26358a52ec7ed048a22261488cfe8f4f1a9c9228a7481b736b46a08291052a036c6d782c11b6d04a6018806d0dfa4094094810119f51c6699f83ef07f210e42638e728ae71e0c99f8e46889b11946974123824611342b987190aba20c435a86b91eca323a38cc57303e21a4435a8ba918b21acc3f1877b079e0e8c3698c5a8ae7048c22693890d4e1ae435481e30ae62ea462c8c511666478c82492ab047e1c6411480ef01ea0b7a38ccc5911ea07c434886b50d721acc3f1877b07a20f3c62d830307460b6436882fb09d6080a2b9c123089a4e2434886970d6a15749938831195e44bc6478593040511363538c4f1932324c0d4c53b0961048e03b844f02be1a9c35485a304261c6406981a90b62222423786050ae6)) (q (ReplayFast.packedGroup 6 0x1b3a268c6dd07d20f9c84b86d087e713441f94ee5a206111259dc013004a04ea4e5c0bf2101268e1a991a68fb71f6c4e5811f024a268a4e5c9cb023a2cea768c0ef01613ade02690cc9d570e148e94ea587160d52751c6ab0da53a4e22a8e929d37070402481be9d33013c02581c29d27446c99f45cb86664bc42e54e8f8b86098c62a4e8d820e068a745c10703ba068a73cc0ef009202b273bc6df22fd39ce31482dd09ca48ea0cac58d03293996318927a9cc7173c5d44e61a516175a724c633055e0b7271bc4f90ce1381631b916284c304dc1304def826e45aa6e4c6490da1370e32690d09b7b0cdc1ac4dbba68e013c9a44db7809e01140c34db584aa43e2130c26122d5313e10e85b893d72bcc57384f915711bd637a89eb0aca15ac62742ff8116018c17f90089b5b022c27191b49b3f1adc1f349eb8dea27ac64c4d698a2a13024f5c6f50abe31624e3c9c713d627442a389de9abf07a4941416b82d63c540b88e9a82d705ac0b28e8e938f357c94e89c69abf15747684d1d8dc6456267dc32507cd324e2e385c10c1d25fe74c897e98ab18f42f14c238c860d8a5e8c1ef0b3d2f2e31982af0c512ea624090ec961718c45774b078d6e12e425f8abd81e602aa555c1dd24c6041c7814a878c7e4952530c6a10d320dca264c4c903b61e2a52ec3012371296607490f4949f198433484e50c5128ee0428a3a949312ac0584a3b814a4bca517c47b0c62445a512c4af23910b86019806b0df61d1c17040e588b2039250ec5c10bc520261fb880893af03e44eb426b86be09aa4f9c4cb05de410a4ebc2f520a501a6070817300d1270e1af88be88e707ac0ae43f387e611ca4c7c1cd05ca1e2a335c3fd23350396072806a891b0bec272861f0cd6377424686d900523a9c15b449389c6124a2f7c5f10bdd2026232880893171ab436c83bd0da219246b749838aca15ac63447a9979615745d745ed8d661ea42f6497f9d4a05ac796497b82d605c40b98f12924f038482549139a4e0f2c6964903976e28d40928b1091f326549aa48f78946274a44cc89911ee27fc09089f891ef047408f8a8a9133263c4bd81251315053e0b3814e907f20fc4898125113123ce2c790fc90e7014c218486780920502093c04d0d4e0fe409347198e320b723f2c04d0fc920c60cf8e888ffb0e7c0f383988fdb082c2dd47db9306293c0908a1c89473c5c2518a248fa30c843e2c23f0e9116762ce871301a91efe10991608f3b062c88581828f2f022c04490c68f031e042a5855d124d1e0647c855112051dfe048812503691dc60458089010e0e8435185808e8b021404491da8e33003c01087188e6f0f548ce47198642099a389c0c70186022c04392c48ccf18cc86a4663810a02248ef45f58cce189a2b9c089010e436a2b8c089010e0ef43ed456f8112021c8b94533859a0bcc1cf81e701a9131e24f82ab2385127e01581a1234911c623c85890af511362e08027055e0d0c88f90c9073e13940d0848a8883022404590c8887f0abc3a4843d85ba03c4056441b84aa0b62206c11b069109b6180862483cb41143cd4185830a2d020e4c6a916f227cc64141a988f6188a0d3c6a911521ff40908872830b105c597416f81ca038c71b40ff89c613ac311407183363fca004c313252d000e0b7807100061fcc00480ff0242277c2ae86910d6a275c97e880713c216ec2db8d330d9e081c1808fbc82df05bc038800301fe04844f0416f80061fcc038800901fe04844ef86b50d221a5c8978f310aba275c97e88070b1e4e5a0a3c4ab01e6136429640ff8d522d4435480db8aca2672038c6a91666000c4e1816f000631643538c5123c64bbc35987e30ef601c4181831d07a21d42038c6a718a231647e1823f0006478c97786b905b20abc4e6403d843216ea01bc2af2315002600186a912fe20c42b28a49023a2cca001c003071e341a001c00301b601c400487e50d4e10bc1fc829907de0614307829305120a5c2f28def1c0a38a47218e47045e0b8c266826d207a1102004c0030532036c0c2800300121a9c307829305120a5c6f785e51c8200ec35386b90d5214ec62888f7166623cc209840d048609147028e2918462af417182df015209b4524873f02361baa004c00300120a64720400981b614ec5f0400382be00dc0c280db000603fc01e8147034e01b438087810df640b43c186a70d52183c1438291052a179400481a90a762fb458a8be70ade168c8f18aab0e923d520d4c5e51cba382c6f985f303522f420d3c46108c6398a0a3c0db006e03fc01e818502be1a9c0d3814708c2183c2fc85f305220a542f28e0b1cce37cc7179243204e198a0a3c15f006e061406d800300da1c043c086fb205a069c26d80ff007a1a9c35c860f0bf217cc14882950bca07247058e030a762fac5cd856f060e168c0a341c98d4e06a4136822f1be614ec5f68fc317cd06a617682e31c79069e06d803701fe00f40c2800302be1a9c9cf806d0df61e0c816860f050e0a4414a85e5001238346fb8e31025308bc091c2e304d90026742843f087a382c05a800904d900f60c2800302be102c091812902f63f6485f803d034e1bec22d871d1b46053473741298d4e10a425984950816057c094845b217e00f46ed8d5d0dfa1c2443341298d4e10a425984a7092a057c03686fb0dfa1e0c38490bf0252) (ReplayFast.packedGroup 6 0x1d8c396877512ee060c4558845019a032c06480bb03e208a40da81af079e1b6c046818d074648b41cd8665242d22a636d92668f4318144b14521871a0b4696882d1100614842da87a105a223d23d0c05f00c20624109852113a2248416880cb017621fc45e88a90f42239c978893a8f4307c43d0492185a224824e8c521257249ea49dc06500c23cf429f8f3e8f434c2c455452192320b4696888c51156018402f89d11276227c40982d1146e49ec0c4811903e20f3c032805f0eea1de43d086f90a7a102c23784ef0a4214544b988ef1f72105c434917512b928de4a9893b0a8e24d2168c6a9074625dc9318fe91d121d4c099893505a2151c4a942d1819602ec36d90a51ac20b4436a8615227124ee96892ed0aba254c2a588c524f628dc09986a900be01840c480c924960e8c97d893b0db634cc36a8ea31d121d4c7a3869b1d1a12342bd52fb8746032c05d893b25e33584744524ba49622aa4e8c34525a227442ae8953146e4bb62a58806946f018402f8a3693a34b441a2806100be24d4409818913a2084c4434a37946e0622968d2c5126a4b142a68918a58b15942ac88f4918b23147bd524b83e2451a51bc21313a1239e03280630a8628da462c8c50ac2155447a48c5918e152c46248df91ce237c46248bd8d5a492a458c63923b122ae45e88b10a9622aa961ce650d3e455a95fc21520f14a763518405252f0ad41cf524180a24902945c633055e457c1ce86970d420cec0f786bb0f9e447a941c3b1233a3dba79bc38f1e6d49ee02f8061030d3e0e1408f82a4d70ef46e44e97a5562b3c2a58ac097f7009c00c8bfb1d2e43e2756c0871d593e1e35a85b69e033e1c78480eb1e013e1e06e80df1f0d3d2e35a83ec8aeb15d427192bc938f152c64245a18dea271a1c0c5a10b31074604581d1070135a635284058a6e14d401541d1880a4bc20e5c63f1ad105160a281cb03a207647a545a18b421b6c368526987160f92930c4cb0cde141a92cc0f507b20cc292ac5bf03c616da923c6db1a6616ec85185b6a48b2f2c272911ea477087407d4cab8a4e1a3a64bcc9719b232ac2a38c82a4631c840c8522d855e1f7264ac54b1929489e2729320822f068429b81168e5702243955203817a034429851f387620e6213cc36d04f147866108549195d2d4e5a9854b1685477e2e684890c55476e03b860e8abf321c2af8cda8d1b46448c0433d867a1a328e9c0c7090e15fc2c08fe10d3e18aa8e7c1df02b9434e20f925c80cf00c4070816d00cd07f622a81fc937b26ec6078553137907f6869803503f9134636e922686fb47841d9837d09a14726157836297f70dfc80a45699376277c5fd85691931470625e871f8e3e12e25c6c4ef171946e6356858b1a6546d627c8676a35f194c88b4e8796aa157459a4a6d94da157452b48f78846287216bc08505ad128e25188f714ae04745a1497b83ea25ec7435071804e00540a049d1801a006402f89d0987f014c2f0907093a305040c3424d849a095c0154987a6ce088c2dd411f930e4e5408f811d1681261e4e88987024a269a5e6cc3f0aba30b250dcb61143607e458649e985363edc16b4985930a2f3453481f513d1466e2e89080a2fb48bc2bd410f821e11ca851c0f7214545ce8188aee84d70bac135414f8396053a8acc3b12339249e0e589269f4b18b47d24fa9804a3ea201ec6e30079313e2918c4ea24318fc8ec4dc98db23722885c63726e543f61c19380864b0c949b050f5805e4dc20b2c4d922f905360b2814ca1e714fc9a050db8c5a4cda00bc023002d42fe31c92be8cbb1b6c32e4e79837a39e2745c1b71d153f8e1df930c908f1aa44234fa9802248b24e2c335138901be0b9806e802f003c00b4ed98c5a4b0a2abc9b70aad304e2ca8c129da71b8c9184ecf9fca42fc25e437981de0de26afc5771abd10b602683f9095e10b21edc3db0d752dd62bb8fe296c72d8c22d845708a63b4a5b1cb6308c2117476c4b639f52118c76749afa4d63e624c2c98503ee07ec5194985930a26ba5a6cb75169a1f2c2a88b62a1af20942bd50d187063d9a785c63f072e3c2c8c850c78d4e47ca859c59321f9347637190d71a3942c613a82770cc93afe3568fb106760ef47a74b59877e0e723e5cb590f952dce3218b1da35e1aca3e5cebf0f952c3e10985bc8f971f2c5bb49a58d4e49823e5c5bb0f962c3c10f89a5169a15645ba47cb8b6e13bc58e87cb16ea3c645b950a389be29725b9c8b70b751f2e5b986d516ea190c3e54b1d96ea183458e85551699416636f9058a12f0f0c91b4b5996b22dda807c417023e403a5acc58b16b133ee3708cfaa1034d9c29685b6a0fb09e47db839887030e049ab81352029414e2ca857f0af6079c34d86d6a09703542c98659207b15fc2bd869b0d3e1b5c1ca862aa04f066c8eb4be198b615944f04aad8c52188c4dcc2fb0cd126de4db8555155926de4db85590aca2f824dbc9b70a9626e2812c051085d402615a823c9fdf066c64d4fd3853609e617e8278878f079c1e34f6f87623d9e26891189e6f086c3414a1d8c5e2872796cf2d0aba151c5684f338dba4dfa78bc6430cde3c5a796d2ab15913c5e90186d68f971f2c3384f1597521a7c9af4f13a13e431a781cf671ede0d7c799468386520fb2174c16705d119ee341867b0d7528b608e812114591976355858f0cba))) (q (q (ReplayFast.packedGroup 6 0x60e36d800100ca2e7c60188cf0d661f8c3bd80bb0c861b3c36881ef074603541e68303060e2abc31982af245a447c31380a102d317349a940bb8d661f7c37c8065173e300c58e8f6306062abc31982af0e92106c11f90491631019600086dd0762467403280bb0b1616442c78c03180e05a43688dc90c86196c60280d5163a088475041698002019405d858b1806163c2c883b1233a1b7434e91f305660354110921a817702ec032859302d2060c00083b1233a4a0c799916d0d3a46dc15991f283070e3c4de856882d70a74611406587621b7436a8065017605843248169981a2fdc60c4161a2321a6c86b40bb97fe2fc42a88c0680cb018c9198c0680c74464348869b0dba0ec475186d5129e15ec85288250c6e1232030c38f07c9017e329860e80ab162c98a401d8c661aea00dc0010f3245341558404803306f409e400d800204dc19f400182d20a3c006800105a2006400d9135027d006e0b588c5003a003400d860b0861006e02f8055003605ac000818302d2071425b85fc80bf017c02a816b081600040b4831d05a2495c40987f50fee1f14786880a80bf00040b4838910010156168800100aa060a00dc18300020b4400d805584324cca00dc6a902d2000418e86a705a2006c1e9925710261fd440591e30fed006e05d816900020c740b58183038a289435386a908160b44031806100be3df402a801b00ca058440987f510163c343fb40659ada375c1af81a680370034354816900020c7400d86a704ce060c0d283c900c6017c032416b82d20a540b540659b9a348c6f4803305d10156032806300c2017c02a8da51b1a35ac6d18d1b1b3a020c26680e1006205b40e6902f05d6364a0b5c16b02d219de1478fe882d700341688019027e23140b48001063a0cac181806500c2017c237816b09de182c40887f510161fdc33b824525091f2e371900c83071f2c16881828f97003400c82d10f9604e40b4829505a2204c030805f02d51f2e0b4800107121f2c400c28f06b51f2e1688019001a04ea2dac3f126490b4616893288b4b18ec2cd41698b4a16d40b447a184c60b7a2dac2d1030516962da81698b4a1f144ae87a1047e05a493847c58c1623123d0c5a5241a227a2d2c00107123ccc4bb45398dc640ea1efc6330c4905860b381611a2d0b46000806100be087c98d42c981220b220c1d2c5100e152c4014141866a47ca066d02d0df64cc2065c29122d503260a48d8e8003032c00080c90282200446a80cd0ab2231a0a0c0c90196181440689630ab224aa066c60511b5032606680c901960b44455806500c2017c0c1881312ba183414a897307be21a48b3814087bf03241688291052a05a63a4896a828305040b487d30eea13bc3dc85c508dd060e0648f7a819b03243058f7a8193032406588010aca378a064c0c901960334305880a819b182c06480cc828322ac030805f060e05a438d40cd8aca2412064c141030603240668565122903362e980010c1a237436c84b111be18dc8ec40c98d661f643dc85d3019212548fa85d5122a183446f40c9a59222ac0658001019202ec030805f0032003406688d9118616948f1884f0a7249d411183df027204744bd45398196146c99940cd80ca017c237860d11da1454066418381964cbc400414191560b4435987d90f72032c2eb823f0a720e440a08303060e060c3d087f50e92203a3d0c56b12a6156436d885b125e18cc8ec41418cda174c2f281410c1d14e633685d30bca183c45586b30fb21ee42eb823f02820c0c183924d030721bc3a4896e819b4ccc065c0010196236c16880cb0306033406586090002234c8f1884f06423ac4290c7c52091033600080cb019a02ec00e800d0a42169429c88d3085e478c3598edb109e1f6408c92650f721e8493a9189042614c23d0c8d311be175229cc2d10002032c29085a51156236414a82910d663b6c3ef92650df2232c46b8c93143a4a1c40b8e6525c2190c7b14183871a1692065c2d10522032c29c82d100c2017c00c800d0f41032e0f8860d0196246445586b30fc61dec1e883030306205229cc7cb0a72032c290887f0d6622ac3ec87e30ec61dec1a483d1023207c492888fa8a73032c29c860d102b22ec42a47cb8196246229cc3030196060e3a4890e8197032c29c85210d661f643b1806100be15742a589530426060c08c8349110914e63e5830301960b44306881b042620544348291102e14e240dc7cb0c1a148418180cb05a2018402f8815113e21a4305829112ba060c08c83490ece1eac8fa88ef102f02a431f82de8f971834168838d0f96032c443821300be01840c18119102e4ad436d854b12ed205e40b854b113d205e1a487690f4a152c29e88ef082e4cd23e5c935126624a40a0c06500be12c498f890881970504065882f11560b443e5838d1e2222123e5c2d100c2017c00c800d03e21e8694081828197152c065414185a20e34065860d001a00640a080c90176018402f818304521e8435987d90ec60d242a588848f430c0c45587a1103621041839049102e08fc3a4883a8f430c0c45582d1024a226c18388490f960a443a440cb8c1a1e8416888ab108a032c45e81f1071a3c4444f48bd85a222f41c6889e917b018402f8019001a0d140a08182819721142f282d100c2017c00c800d06062054434838d0282227c09283490ed2) (ReplayFast.packedGroup 6 0x2d2a7afc3ab07d13d762df85bb0b1a233a7a3c5590a9627225fac6db17e93cfe36d88850b7616444674f3d8db622143f688ce971b0ef494643b387662e32794c157270d0c9e1d58383064d369635683bd1b4a3afa789c53522a91a0e11086829e230cd47f8838904b63fdc9318f0d820e04ea785c48917953c2611f934e9e0f0e3c7504be786922d32030c21f00c120be4178be69e0b1b7c28d85be9d6312243114ead81520702752c6e304320faa750c6e323ed2e7e10c87fb173e00f232bc6550cae035243fc87f222d3a3e76e837a9bc7055c74440bb8c9218b405d432f865e40423f6c5910fd905a636c81689b870e3c8994b8d8d5a0e145c64dbd8e922d32610d36d0da130166028c209b6f1aac5fb4b4b969603526d6c3030e91261e36d8c130b16261a5facbf50d9d36960c18d6e9b4707d438d4da186220c7c06a4d69817e3f5a24dc0c101a2088a24cc1930625125e24d8d690932125c7824d699f2a1274783449b9e123e7424d8f969abf1b4c8c986d09a3b1b742c88bf1260a24ca5f8c32f0dba2fc2611c3b1233a1b741f591111846081489689330da1308e1d8919d0dba0fac888820512660bc48f886991f4a2bba5f8c8d312664ada178c3b10dba446493686d085970e3c5fb41418762467419a837d02823a241c58ea5231e3ccc8b69263059636dc11a82f10412086c0968e8b00560adc2448bf098430ec41c48c031e6645b44188329044930368ce896f865225ba602cc0300c7162c0314c0387623a241c48aab22d9300607880b08003000494e472b80021caa5ffc0011d592ff60008d68880b00042024bf780024a0a5fac001248d074600081d0849b00041264bf38002474a19ec00106791a36000868c97e300048254be38002428a5cfc0011a392e360008f66970300047b74b3d80023c2a58bc00120a12c560008f1294bb00046de4a3b80023a3a51bc0011b59172e00085ca944b00046e149d7800228ea4e8c001207119ae000866a937b00049a2497b8002275a4bbc00114b914ce00085328013000400444c78002131a4b9c00117e5127e000849e8b8700042e1459d800216724b7c001210525ae000936892c700048e1431380020c4a4aec001260d254e000930e9277000481b493580024d5a499c001229124be00092f284070004101492b80024b02494c00120fd0cde000833692430004959491980024b3a48ac0011ed5243e00092a6920b00048c848fb8002469247ac001243d23be00091b691db00048d048e7800246c218ac0010629237e000912291bb00048a248db80023ca246cc0012109235e0008fe091ab000484348d38002401206ac00101a9233e0008fbc8057000401541698c920abc0b448cb8c921b6488f82af0d421a64874839f1abe1b3a464c6a91c09231e147868e82d305a436748c5847e2032461c1f90e3515a62c58568917b15bc2c5878e91770cd41c681429157123488f489f871a498a44dc71b1f7207c45c648878b16455a442c0010db64b4a43fcfe50bf521be00086d90c9218b4873917f0d221a4c8598dc91eba188c9838577065e08540df92bf03824de434748698d5245fa42dc0010152462493a910f206e070a424c6ad109121562c5843121021a6c2e8466380021b647df83210cc6484c34986910c6e19246e48fa505521a3c82786ce909f18c49c2484980020ecc86848458c7e02a416e484180021b6447991251ebd20ee07881c082d343a40b490da905f152c5fa437d80021ab41be481b8b821a9c732867d20612056000935f0342455c240862d072a3c4c3138fe10a3e204e04d84bc90230abc5e28bca901f18841cf40b3816648440258a1c901b0e347f4480b90160e549af480b8c6212045d486270b8e4302403d1570d3e1fda032c06517de01945fe8c20900713ac2cf478f8002066c3c7914d026e4a72400d2851ec51fde2408ba9072a15fa032c0651eae30623fac6db1a661b5434d869d0af61cc66ee839880cb019439887170a9d1cc603287310a9d1f160008405269a00aa3c7d16b066a066c8378e9922be475a398c6db0b1610c434d91572335186e2c5869f0d3215ec30d82d08e2f192431682d10bfb1a4485245698f663d9430c8798896f102c912448d8002427a218c0010b16201492382d087a71bfc3c7433f962e152c58a42eb86ae04b40ff42e98ca64cb2168c58b2331006e130801a83ff000496541838002093c95385cd1ad101965f1806517fe157460340bb9b92423434e86990736357c31140659806301c03286430c9202ec602406583061a746018065077e0acc1cc40658002300c0c18699223e2abc0328b9f180e1ab45c086ab18022fc436d85a3119a232446782d105d21b542c880d501ae0bac3368307203602ec359890905de0e9c32287d90fc61c5c3c5874d0ef61e7c39883d10a0207fc317860e83ff125431186252472122c14e8027058a0574048849d1b4205240ff42eb80020b4446786db05d21b542c880d518063014316832d19550ba600082d11806060c34c911f155e01945cf8c070db6233c1d183c12036035460285270c5a2cf434742d19806060c34c911f155e01945cf8c070d221b6c2c786d50746406c73b8c0483071b6c60181a70306163c87541a7877e196c3684183980e000436d8065173e300c4678183180a19243168dc907460f0406a8b3d1955)) (q (ReplayFast.packedGroup 6 0xee01d8b86907f14547b84723847e0b1a01dc723139a20345a688c500761acc3f1877b0fbe1be43ec87631db6227c41f87232222182447d812518c2226c63e48fb94ca226c53d403b969a00ec76d889f140e049456248c59466227e4d5883f8e46182c7aa4723939a1c8c57788c5196e338435987d9107e227a462c9cd0e461acc3ec88c5230d1c8e35987d90ec600ec4e68b4d15de23ec39186b30fb21d8c8f18a071efe2b1247dcedb0232084c9288cb3196d1c8e5388f7f18e50a8e8f18ae50aba2b1201dcb3305462f9c5a6803b1db61c8c47d9085024a320247dd08514fd1c8e85186b30fc61dec3ec8727169a412411f8edb054600ec31f8723024a31ac8098c3507460c0c16f808d014e44a40c6839b11f61a842108c548e472f9c534403b97ce0a8c01d8723169a3b6c09286b30fb21d8c824823f0c7e3af48888c61214a1b6c1c9858b18261a543488d3308e244bc473472394e2294435987d90f722d348cd8eda80772d3451986b30fae1db402c87e30ef61f6439390491db600ec11f863f14d2046c092891118e631ac1219013186a0e8c1d3830305be02340539129031a23ec1f786ed0e460642534ca510aba29a2151cb33054520fe41f8c9d18e520fe8c3823f1fd205fc02a42a3939a2f9c76682a30c7a1a9c35987d90ec6429488842a38d661f643b18b4d215e0d2441f904900761f5c3b680590f720ae40af91a1081a3dfc4888c73048617548888c61081e104c36d858b18261b9c3788be90df61d2c03b806d054616dc69282a7119d46865388a51233714ec2ea50af94863dfc6144ecd97ce1acc3ec8763169a14e47bf8ecca1472f9c519ca33169a3b6c0928bb297cf3d4c4d5c6b30fb227343b18be713563d5a840c60b00c92f9e08c813317cd3d4e7a98ecd9d9a31aa1acc089010a0b72131c2630c7e0d6484086a11f014206131920906b2297435088d08e3318e404480850e320b6a569cacb0a962b4a7bdcc790a96328a406c25d10192cce45d89cc867f0cfc2b085551665315e8fc8c2697d7315c2aa8bea905f42044174ee1962e1a3a516c0290642093431c8f7a9357084c9718ee085873fa43a9823f05850f161e2819b24f125f64be8a2d1355427634d8d329ffb49d44958a8691631b64458401b866a1aa400d90af255d3f8e7db829a9397272c46f4fad84aa45aa7d4c6430b163ff2175c33505d53b263b890a2865f18dc19747ed8db61fb2602c14118091e3e8fd878e803747ec00d4cab8dbe32aa075c0eb24c10e4e34e83929d270bcc92c43c5804e3ea21b5c6db0789043e1b5810e800b01740024e739ce618923a1c05b0e85092601782488b971aa42e54533810a14ca52cc0cf1fc5211e8ea8846931f00d474946e981ce263a0e7c1cf14b1127e3b8849e887f18cc21f40ed81c603b2176c2ed0dd128ee9048a3a898f46742634963a33a258a27bc4f71f7114e6764855d1f590ce6147853882b3427419c815893b7276c45d91989d7b18fc0508ebca33318142ab490b8ffa242a1c9c6a307264d728c9c8dd037d46461fe842a93b7276c8b4c60518b701942aa856118b5278603285550ada2782751d16917712e061c4856f1701276e35586050d5215bc19a854f0db63a8c4ed838d05d6496c7f48029002a17247fb86a517fa3eea4edc60500ca15544ed517d8fc61dec3ef86f9240145d62b3856d253d45a652b8da31595459e1e083bf11cd4536640854b19513a8e1e08f311d4524d61c68337126a00940ff51498d6e0b62891c189224611ca175c38d05d5451612d813522d1418e3719062992b1b8c10f92b493bb325462b856513b944ce355843096c32d242a88b60a1c7438c823d047166d438e2ae90e2a08f15748235125863a3c1a64fcc750a96327a5b2cb650aba2cfa891c18b020a062288ec2e324bd445e358822a8f9f079c3e750059d121d4c0c9934301a9287e802855d143d160e0cf8582a22332045bb8f7f14fd43ae0cf90d70afe1a8c79850d7833e16027bacf3123013da67ba8f689a3b1b3468e50d198f215944f7508d98f2157466849c983424a4a08bc343022d260e4c189c886b70d6c12d824f2119428e48292ae86b70d541ad8137066d427e0068358a11b003419b83568b1b08342c643c7866a3fa484383c71fed421e19a8fe922720e627f0cfe105b1414634c90508727162c1c98d32a10b1a9c31d90a4a10704f469e50818aaa1584628507f819e447213ec15704f9414634f858b22fa0b42827c3632192412e32c848aa07708ac09d50398096013c0e25037840607125a5cb4b0b1e2fd21e1c3c30ca24862817c3ab07c9405e202857aa023097c128802a8f4318f43d0500d817e034c297458d8b1a16f2617c55d185d054e0a983bb06e140169518c709fe314ac80b4fe19f5e0b6a7ebc8d307d53efe28f850d01a93ef606080d104510f1635683c50b221b4a7a3cf47271a31427d2c3210e9122de45b928c93cf14948e049c993ce15744e44583880a160a7cec3ab25593e5e34f857a8a4b02f491e45118a22149406a4f95878603527bdc2ab05b10ee61dc83bb01a93dbe2cf81e90b013ade25e857b013610124cdc4b91d6e12f206dc0db1336156459940db8a96036a5f0cbe10a9615644e94f6b83de035245bc8b724a13d3e19d83ab1e9e3fca7b3c21d12ed0dee1bd815724912d2e36d87ed119e) (ReplayFast.packedGroup 6 0x374c6c782c10f45227e53b889f17a929964fb8a8315ea2f740fa8cb2886710cc8548622883718cc20d49e7821e2baa4e8c0a700551ebe0ce86b1871a155a200c5cf080117de6088efe8bdf44144f34401891a10040448be8833b06742fb85ef0d5239dc3ac86df138a42ec2df4661a3f610142be45ef833a498c19a8fe90bde043c8c185f7007627dc0aa92db052625fa2f7c3350d5206742b7835b0bee27443d786b107fa21ac881810f1fd2498c96d825b02861f342f7839b0732064c15988cf18f917be96c85ef015e19824e8cfe904ba1ebc30747cd883e18c423f851509711ebe0ce8335230646623c0c19b0a6a12242c0466197be18761ca81c08c23034c7a645f7833a0cd48c185a081f70cd42b7839b200a06ec0db80fa8bdf42dc1808f4c8b071a6c34c840889eb1a8c27a452b84ba2872201c0bf018219a2200c661091a187430880c518e506762fb819c878f3cc42cf438998164e6460a419d880610042b7819d05d6009c7f48335021e14ac1e3838902ba14d42bd85830bde1eec3c08515083e31f23c0cc1b1902152465445ef8fd61cac1cc458380e608740c443c7821e067419a856f05d6100c29584011192498c45d86a9019e03443e683c70c621eec2e684bf155a0fec2f7452b880610042b7819d05d600a47f488bb066a2e04087852b1e62160c3c0452b804e0cd41c485350af6167c06984eb0f760f1a201c4010ade0674175802711760cd45c0810f071611f41e380cf071110062b7819d05d60cd4354840308020674295840300ee3fa4406856f05d622ec19a86a90f5e183435883fd08de27447fb8641231e39fa4e8c19d17023fa420187af0d6201dc2b782eb004e0cd408786a9030632d23d7c6050807100c2fbc3350d5215bc0ce82eb220617dc3584403833a100c40684291fd21aa414990bb17b1100e7f48293033a2034214852b170215bc175802700520cd408786a90c1e01945328f9107123bfc29a821d1fb21ebc2bd80d313a1100620084028a573104306856f033a0bac19a8c410c0620340878fe90d520a4c29586b1220514ae032842916c63fc42958efe98833104087819d17023fa42b782eb004e0cd435482931a4a1ac40c18aea9a4b009c19a8cb58ea20e22620c6050ade0674175880d1702009c0148fe9066a1aa4214852914ca0192602c53523be0acc86b80d494cb0a4c5328b628f030a4c3a8c78103c2448a21ec43d05b110463a8841118ed300e30280649703096c8df44118822105462047518826105461541339f6604ca0cec10f0aae067419a8fe924c6096c7868b8107363cc43068fe904b6498c09d8f9b199607841d183350286043c2dc84ef25ca1d4493989dc8abf145431884c0833b3fa412d810f05260cd49318b8102aa04ec0ce839b0746300c4da8989228e157a601c22712fd2e0619a92631e1a4602575c03b19e10dbe1b780648cef033c05e83308713068c8c0415582aa41cc1cd43398cb21b52087c10f06720e248968c028713301408743399702043a0bac6a1181e0cda087c3890672043c33b8ea0821f05d40878cf082eb335c087c3891fd2498c08783ab02e92aae5558edd0311043e2b7833905d617340149145021e2bac6658cb50aba319a575d31d14e11e0619a839b231e2aac0c446178f0224744ab854712710ce61c492630712168489a833915d644d41c485a10672185a659cc4b19ce321c8078a828c2f44d412a8f1104b604ec0838351021e0e7c35486050c2e1aa42cd85a08c2f185c88b4c9da3be43043e24c7d852611ba639c5cd17d23f9c3344c0f88fe43b20bac17505020dc20bac175051e0f92604c4e30c4d2f7e2e6862a973f46b42be455f8abe27da5c3d35f1995110e20b8c828807110c20190d8966717e414d452d89ba14b253dc2b317fd265e4c68ac90ac6265a0a0c027085d043e1c48b87021e1b8c2a74133983a2f7c27c8c0e821f0e240a0810f173e46ea087c2110266043a534cff30756055c1b8475f9fca46cc39745058ebe1412434cb63181105061c48fe9052605021c5c08b08fe24d20e8c6e122fd05062ab913502820744370886883a3093c12e914507120504147860f03a20e2c10d820914d22ccc2b789350cae1eec2148bd883a30e241478ea104ba183c12a824f228a050429492030c62074486a821b126a195c3dd438b871640bc53d4c19949e18925fed03f1bc52fa63128627011612325f3c6c90d6105060a0855697b32d8c0324bbd859e0e7a087c38b021e0fa20a0c14106ee153a534d01514d12e1e1498fe894673d5c519414187123fa41e4834504ba0502534d313030d0506534814096671aa41a8812d14c92bae9a48dbb1e1a3fca572c027002a04ea562c5f71dc929fe05f80cf044929ee1c5912324d129c6354856f066a2ff2534c9db0c1d0dbe2228b6283a31aa40c581891dfe0fb4934835106de07448668b0694cb17dc8818fe71dc9043e1ab810f030126be7e983e68d071b8c341437d935e0df493f8ec68bbb177475c49df8a522d8a27ac6a10811117e4ef8c9903ee297a228c4f518910df622f84511d8505065a6814117b1056607b852e82830e244b6814106fa33c20a0c141194e27c45cb8159256105060a08cf0946730647a88c7e935726ac5d74a079776152c5d549ab8a962ef247dc8dd1d3523161de91b8913f2bac6728da313dd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3435482630c1649f2131c6db10aa330a09ac1e10da503ee34c86bd0c450036148837f02aa1aa400680cb069e15bc07d8def025e12343c740fb871a16841bf8155001a0e340878986801b0a44039833522d604641318def001a04d4166400d80e60a448b58119066a098c1bf8155052a0a642b782871bde04bc2469009001a0b342b78def22d604bc24686a90a5618bc305860907f24294222872f0a5203ea131c29122d60e340398ae504c60cde08c82cd986e32ec3d78c6484c714ac305842a82eb189431385cd091504d6354852b0c164402039c073021e36d401d863302aa04d42e386ab0ca618140ba828510fd05d60398255021e36d401d8633026a18043a281550c06181403286c706aa481432991af0b8e1aac16f8147085a012419b83ff0bf60a241be413580e6043c6da803b0c661d1412a826306721e5c3638355240a1fdc09a8935071605d420d82cd0c1e107c27a84670975106e3fb86c70f2e098c8ed841a8fef01cc354810f1b6a00ec3198155214a16823cbc073021e36d401d863302aa1aa432486d9064242ec34746c780e6043c6da803b04aa4cea20dc10f00e636d401d82551fc6106a19cc10f00e636d401d825506720cd48b5915f03763922222c4850cb2188a19cc073021e36d401d8255067210f621f80491c911026319843d0c52189400a904a84c701cc0878db5007618cc3a2815504aa1aa429585c1088a098c2108427126a0cdc0a182950f42205c257840920751116039825506723fa408780731b6a00ec295860b02aa1aa414a834f0f4246448bc84098e5e1af44d243399f5a01ce039825d21f201cc12e810f0d52055401d84410a5618bc2e083390842109c19b8fe922d60a1c804802b020e08ac1cd86bf0d750ce6039825d021e00ec30485c10c1618bc29581550d520cd47f4880d22d60a54143829900a240247fc9317220224ac852872f0a52196407dc6c901f5052e1fe814a85871b1c9a986228207122c9b1833880e70b0c301807305861aa4081863726310cce2f7857a820701cc08183330fee3fa412782c3131610247f78cc488131fdc08182c300e60ccc7f4824f03ea498c7fb81070ade096c01586a91e1a0f3c81184050c1a10a42a790bb1fee1b7c2db90cb0aee16242048b170d3235bc149923b077101ce22280730aad111630682c280e701cc16188c9253501ce222810304b6093c55582c30fee1aa45c1812d0f2e15bc17580730cfa45fa039c48d02a618b45698be90c460acc4de8fcd090a0354039860d217621a2418c3b907350eee1dd883097071fdc9314797850211121fdc3fb0f2d2c56015848916292b4e5f48089091a3ac40154aab8586040c3fb898a93cf18342ab49db872a3272222c7f71fd10b0e08182c313b61aa419991690b8e09dc35786531eb2181488184450cba153a161c2c313ce4532503cbf917d5279e16181030fee4aa2161c1030fee3fa44f382c317c1271e2b7878106b50b0e3fb81031fd2279c161875598ce152c64842c38ade1fdc7f4825b049e043c11f810313ce0bac1618fc313550b0e931812d1fd208fc7bd8ad30bae1f043aa82c3138e32b2161cfe9047e15bc1838fb505860a7464e49e78d5a0ef4666427d8d5a3ec41de827c910f13ac55647739fd215bc19986a91b491d4620584ef0f610fee34f930082071fdc19a8fe9047e040c92d83fa82071fdc7f4823f02060fee7e18f4682070554087803b0ade1fdc7f4824f07f6096c4f688872046043c0af92631aae281c4f3923300ee34ac3a88aab21ca433c6dc86fb1b361dcc081923093cf2e0c2a58b88917b45d46014887821e00ec0aa86a913120fea3fbc10f06fe22f401d461b8b16186c44387f7213922f61c6815507f6279c45e84b493db162c7cd87c493cf05541fd838d021e261c1c684b4931318c4852451182aa02ec1e0856f077e192431686d91fd2231c288854e8f471734355865322060a047ac478fa25a066c00086a48abf0cd492d85a087f70fec7f4823f1f863da20cec60d00c905564f386a902aa18b48b1819d07f70e342d043cf993607d4746426f873e1ff474641f5819e0adc3fe4155821e2bac0fa8cf303ea0554305819d071a307c2b689f483eb0554295825d22d6014408785c1066a09bc2af84410c1606741c681f5079e24ac01583fb15ca4b7c66543cf8216041c5c38ff883eb014422086b30fbe1f8c37c877b079e07d4495802b0e5e10843218f63156247f455d41f5866a04bc083839b074607d21e7cba10ada26d20aac10f02aa2baa0fac3cd079e0c1c4cc81f514190556087855f02aa1e3c3d18cca8f5f105c7ad91f48f1f0cd40cd8f750f1d1e8e3d1916b047e3f0c65e47a38abe055419a856f0f5e043c0ce838d0d520d4c09b812f091a09bc0068cbd0d661f643dc89890f9a1e8a4c4c6b30fb21ee4372903113061e8e3d18c66913f274c2ae89ec8abf0cd40878255055e1d24188890a84df402415a826f121505563d7819d071a043c14a829122d60cd435481550abe4c2444f8a8315ea33cc5ee8c4b060e02446a9489f8d661f643f187b90ef6227c3d189d31d4632123d1d1f50aca27022afc5150abe3c348c0839b073e02f40688f3111ea16e22afc0510092157a0aac155044e26243d18af519e62f741838dd28f47262437282270d661f643f1877b113e40c498491871a8e) (ReplayFast.packedGroup 6 0x108c16984f509ef01942b08c8089eb1b8c42a80650ac2318225dcb550ace2c62245c6a71fd9108e305854f05a60ffe31783cf8d4e166a1ddc209043609f21c6c3b106ff1b7482a916c85a700ec1bf82d30b820e341dac48117950e3601d85c1143a18bc169838b855e39ca0f2c1e521c90dfe01d8a1d05a60dd621f804d1c910b4e300860905a50d6e0c591cf030d0cde3058c5a85a700ec3178a1d0b820cdc169842306660d5e1aa8c6685a70cdc30586b30fbe1be416983558ac2019219bc03b143a0cdc211854f0db62e7450386b30fbe1f8c37c877b25ce1c6c3998fb8866f182c2a786db10aa48ca199c4811cca2ab420184df23810bae747839a85a72ee46428acb185a13dc5f7414b8c5e17040a542cd922a130213ec44103fd09be7688e810b7d097626f84dd0da9096e2e3887e84ab0c1c484416988f6035209bc2af026e05a2127c2b301a9089e74c91d683ff196c32c80d483eb18b4324882883071b741da865e82ab233c2df40cb819630f20a1c48126be15fc34f86c11cc904ee34f8622822f2b440488c308217333c53a81f917a5032e2a38c3080e729ac52a854714bd0036039800d0ade0cd4065837f04ee430c80a90f926fa0414127825b0b96122c66540cb82aa042c065410f98de105c61e410b801a1aac19a856f0d520e3445d82eb24b62e047f49263005217243d18a71079d032e0068155066a15bc06580fb0d56197436d912f11ba3cfc2ab40fb8c0a153a065c15501961684899800c8197032c00681550d560cd403986a915ca3f7c35285c71985006e49084bc801b006c1bf9015066a15bc00686a901f6232431b810b21be0d6c57787bb08fe192c34084bd0376027c418410b80360dfc6da80fb1316003431b88c921f2096c1279015066a15bc08583cf1fee07d4202810703fe11f4199410b80360dfc6da80fb1316003446490f904b6093c2b7810b05d61eec325810f077610142cf9156821f03ec00d837f1b6a262c12e410b80360dfc07d800d1b6a43e480a80731316096c08540fb803643e412d837f202a0cd42b7800d00e6043c35480fb24b62fec1ad827d19e218c4818848d0f7611fc3728aad09d6137c90a81bd0b7103ee039801b01f633c400d80fb00e636d487c825b06fe40542b7800d0c62042c175838b0b9a1eec556840309be02ac25e410b82763c340858b8681f743e412d837f1b6a0cd435683bd1f621dcc08683748037003435481552542006a065c0cb24c50326157826e80370554006807301f6032408b863f0036330a08bc0c9059a01cc07d800d08ee337a064c10f00e603ec08b88bb0d520554006863f214a0cd40a18bfd0191045e07d8073022e31fc653854719a9045e07d8155066a15bc0068117071a0bac1ab8029079e162c789411782aa043c07d8335022e261c169411780e603ec0aa800d24c62ff4661916b04b6093c2b78117080a162c8aa40c9844e27c46538b97130a032207dc6a9001a05544c4855f066a003407d8255117639248af916b014e3c3207dc00d0c62055419a856f0d520cdc1c682eb17020e2c1aa802707fe40c407d818287ff00342b7833705d61eec3218335071a0d5411f8073059a043c6638bc915be200465d43378d5200340aa89890b410b36406800d02aa421430591ba84bb01cc665423d8c6e1b6432490e71f7e3b8210ec86b097d06be1968caa8297052c2f1412d9696183a006c00d043a01cc19a81431fd204b412781af1fde332a10ec00d066a050c7f4825d025a496c35481af138a2bbc852864122c2155a0d7c12d001a3fa4931807304ba04644e382cc825b06bc0398cf1066e00347f4825b04ba093c93183350ade1aa410e862d047a0bac096848903062b4c325860d0852112c2c1423d843a1aa473b85a0843b06bc10e8073195e321c2a38cda843b00340d78fe904b615bc1278337080a097419a814324c601cc08786a914ca0bac09685cd0912060c3e285810b12276c55687530d6e18541598c05043a3d7421490cb0b0506be19b800d066a050c7f4825b04ba093c11f926300e61aa411e92a91fee07d478681af25361b6419a858b0b6e12ec1df8918835f063408c8641214a153c03b8eff03e229f40d787290f6e175c66f423d866e00347f4825b049e0cd40a1856f13da08f44c58510847b0cdc0068fe904b6093c2b789ed066a050c93186a90b420bac09685cd09121dcc0c1823d053a043c039800d066a050c7f4823f04ba0ffc64b84f50a573cb4573423d873e08f41cc44f59f6a1d3c3db85d7085512ee84386510da90cde0068fe924c609740398336891715bc202444398b231ec21a8bec885b1044032437d9f9a0df2215cca118ee151c667441f8886312220dc4e50d9d0ffe5df8bcf0a8e2eda1a7cca518f6151c6694339a09e0fe486442d396760f3a131cac91856024452a423d872a2f9c31541378d32436a08bd16b022e243a006c37f02aa098c458837f01960ce409b838d04c60d3c00682870522055403986a907fe06ec2d090a505a6330c828858b047a19821ffc38d0b42032c1318295240e0ffc307834f06fe0ce40aa808925760a9c467888487ff0dfc0658339025e04dc131834f052a0554354860b0f4228ec0dd9101134a1afc1cd4339871a1684039838d021e00341bf8155130e330a131c2630c1a1ac2131c38d0b420dfc0aa86db00e6)) (q (ReplayFast.packedGroup 6 0x1d4c550431180c21acc3f1877b00762c1459b8a1503f20f44181874916ca1c6c3c7400b80c208e4258841300ca3f0c207841708322dfc1888edb001610e43028551171510e63028b908017090c35987d90fbe1f8c39387bd0ef62e14513811b2256404c3a185ed0bd6017426a800b0f12154421c4311801a0c4457e40ad847202b4006840923c60674030803b1f4a159c55b44099652154459243118aa22be211cc239001a102418884b10c0a1982188c311001a1026030803b0d6612c43ec8763081201943a28edb0a7630b451f8c250d821b6c8f290510b160e4c3cb9245137e313c8b34745801a2c8c2a58b248813003420a8c2d11c62c8c61286db23c641446098ab3248a36843a44311801a018401d86b309621f8c20b841300ca1dec360863310823b6c3a282af0e920c0c18883cd0746204489e8399245e293c1c984088e8b2ee44578bab12fa1b6c828858b1826313c3a24841801a2d0c59a88831b7a1b6c8288c13063e1d160ff911e8d833f0c030803b00021b048f18edb1192216455f88990db6162c6098c4f0b6e07fc46783bf0da91b063ef86f9160a2d0c59f8a8b166a1b6c80d8fa91ec508e6030803b1f4a02b4030803b001a08e4360871723c62ad211cc03b16621c5c59340ad8c1a4a6403240618a5a1d141c785f7000202b403087450a5a08e41c7887f10d2210243fc001015a01840068b609083299c61c8ae301223ccc6008d568e8b000403080ad130508e61c7831d1e6502b629680ad0d560b2c11c4325932a478c8d54239815a018445e40ad80c214b4192823900021b7487e80ad0b410c962968841071e17dc19288410a5a1d14434c56700ca01dc1c78bf70d3a3fd48c792b9030d0c9600688410a5a1d142a88325164a00342a8838f0dba0ec4799919d22da3cdc18b8c01041203545468b4f142e0974797474580c214b44208869071e17dc030887f00c20ec47998bf718021a747fa91f3231e3edc74b82451e061d145154869871e00345a685f7001a22441c786dd07623ccc5fb916d1e6e1a741048ff5163621a40ff918f00ee1b540c385931d1921060008061001a2104495899e864b22c40308324908315ac2a8800d108124ae8f188f8815b0c741c7860f00ee26bc00980ac921f164c243903c91630e3c3fc852c910b45dc93747f986563cca056c31d071e0a6c4f48fb7015a0b6435b8f368e8b09146a5423980c208e41c783258c1a26ea11cd0bf106e0c9419587f919f61d1414d8e790c0608e413c818690ff478c55b4773a3c627f2296c52d00c20004846452d80c221fc2968a6d179a0c747c9877290ff232429647738e923202296c00d00c20e165b4855d1685018603086e30a5a087c1c2452d80c20e0c2fb852d00024342296c061070614b42fbc6ad17ed14b603093470a5a0c74442852d919222a227ac21f071e17da030c0010a5a087c1c7877300c245b467040618ee60004030887f0a5a22c489288c9084613d23b9c00110fe14b43b9890e916300344588b4c921f449445888c918f23e1453b48c9a3c622ee76d8acb024a2832458c00d11622ce45b7856108460192458c77316863e3c598452d9162003429648b1801a000445889811db62ce42b289a0916321fc3b988b1269e1ac2458c00d10fe1dcc454c9a90aca2d0a3b9c3b10ee51ac68f186b090ff21fc892800d115214b62968b4c91534d3c43f48858e92453243fc87f001a0184000860f0846215243fc87f00c200045f0821f0c1e17de03b85f7043e1b8c2dd487f871e0034000885490d30ca418b915901a921569778f47109f478c06d4377a3c62d7a030c061224a279a030c60d06ee0cac006800100ca15b42aa8061108326744c891e313b101861d8806090631b6c9884815804228b2406c5c7109d11162e684448b1b1b8c2c6432f8dc20cba405c5cd181d201e31c884090031f042ec47f7a31a40da3f6c0b91d6d1f1640a880b100d1ede0608bf28f47021c59e42e181c60b82299c0f10a650dde1bb87a18c1a2c7a1bbc3770c1a2782342c6970d0a3f2a3cbc2af0226253a3c7ca910aba2a2a3b9c65311511d4e6d691b48e8b1fe467d8feb01de23d21c2c3851ebd04be013812f14b912661578811073a44f427284988e6718cc157911f0ffa195c60c46c78746190c89e46c1a3c62aea35fd1e30d7b2ba42ae8aca8d6326642b28aca8d1b478c5a146618826019232fcac315263dfc50246519256405a2fdc6ad24d50dee19d837a84e309c480445758aaa2b3a296d05d1db500063058a330c1600020a5c6230aea1b5a000c54f0c16052c00083bd18b5052e000833b143a3fe43538c5b0d5a46e40a5433784220fb207cc60b066d00f63e580f900790cde19b8f5682f30e140bc40f981f214b20bcc29b070a0f940bc8f7c866f0ffc7b0400180023d82169c60b0ab5000635380010c7a0cdc2fd400185a60cdc01d8b6b000118562c887cb09ba08642e5c3b1181a1342000c3370002331219bc6a70c5e429419b400185a600042e5803a8bf7166c01d45d79ee64942000c62f05a61a9c50e84410001065623485b68003166c0cd8781214a490400081950d19172e57782190336070474d917b0f951726482937a8b072b1c7bf8a088adf0ec405d455f84422892288c63d09150f3e31e83ce85a7182430582d288470e3c10f80770fda3bfa169c4231eaa) (ReplayFast.packedGroup 6 0x4948f18abe896f1f7c37c84b68a4308e40b0803b065e0e94824823f0bda1acc3ec876323c60c642c145018d66478c82487d90fbe08fc3dc86f90bda282450085c5049d0e96290816106321acc1978239007615d42d68b5b0d661f8c3bd87df0df212547e1823f0bda2c24446888b151e406c7b18fb90e360e9426580e903f24dbc3cf85010aaa2d1230dc343049916b63ef86f90c362d9425bc4b7049f120431887b1111e4c0c27780f30ce2190c96190530c4e164c127457582c20c6435987df0df208e401d8a111432207c510843913f23ee43a884b08a43058429091e3065e00ec11c8575209208fc2d68a9d0bdb18c41578e49014e02844058085120a258c3fe916703fe11ec31345ad82c200ec11c91e30c623b6c258812508164c0c21c8a9a8aeb058411c803b13f6208421c8a288a430c640b0832f007608e457b887515fe1484542843915f514861838afb141e186c61a8afc865f0c640b0803b04720cbc8f19049047e22ec238c2af0e9239244058085014e24144b186110a650cbe5bd88a7162611c41978a9888e31acc3ef86f90fb21ee431883771f72120427785c509710d5e11f8190863308e40b0803b06ae0c6436c82af0f2e43a41e083bf08f608f218cc35706322d7c0b0847089f70c0c290447180761f44824431982c20c641ab823908e200ea18cc16100760d5c36f82af1d4e0c6434b890a89770abc485435789f60d5c30680650ace15d21abc161007608e41ab84fb0b1a18348f184ba8b1b439c3248e650d3e1a643e28dc889f70d5c0b0803b09f6183497344fb8e2e06748f184b1082a2cd21abc161007608e41ab851709f64b243d8453d856a258a1abc3570d661f6435e868d243a01921abc60d06ad13ee35987d90ec60ddc5658a0d1efe2a621abc161007608e41ab851b0c6212043d884bd009a18d47824161801a058220cc3b1233a1b8c702869122323474368416182c2106427d853d19ae0ec436e8edb1b86417229ec53d1db513ee784904888e31c4c21c441982c22d3420c86dd07621e5a20cc239114e0cbe21c8b5e83eb478c5784161865e05848f18e9682c30cbc0fa8b4d04720e14258840b1d0e0ec48ce86dd182605843d8888f2062164c07986970d2244bc06a432f8472174c19791e30dc608e40fa8b4d23de40c400d84191531006e37190310d221a5c31883b11fea47cc89791190da207a46b0861f1242088400d84b90e760faa20cc693047218c434684b1082a2d7c032860506650cbe42a8c9525cd0a8e7c28a0c83eb07d419782a30ade1afa197cb4d0ade0e1218dc415033907d611c831b03ea146c83189cc83eb08e441681f523c62b2c2b08565156232544cc431b847220b45a681f516be381434a882d0a361b8427d858d08e21f1420c8fd683eb146c18d81f5041a0f645f8431ba0b2146c32481f51062163c197831b01a9157e1c78077063a0b643028fe28a7b449482e44fb8a3616344168637065e20a48e0847911a510e62408bcb10221a7c3e24419841a157a0d1c0270345103e78d800a84734ba4005c00d0002002c11c8f6887271b6418842398002002c11c8393081e152c7bd88c518bd103e27d8b48872729dc4628a628473106421c8001001614f42a58c5f081e000400585ad1ef63c641c980010016018435987df0df21f643b1803b193e08e444d865e8b5b106421c853d0a960004030800b00763dec38b8c5e8a7b000400584fb9db610fe0928c5088730004030800b081e00ec5b7843916da000400586b31e321f7c5ab86f9072608e444d8a9288731c5c5ab4419881e002c0008061007629dc00580010d663c643ef8a630df21c5c1c98a730472226c502440f8002018400589aa88131b6c1b586ad03fe1b3c91b858f1f290c4631691ca811f105c29e400b801a023c20c800b1852157461d400b8832023c0058bcd06760ef489d8311081e102220cc419011e2d345218edb024a30a220cc08f00160cec11c83110e8a103e8f18edb024a2aca188c773142508e6724843f22be44ec3a485330022079c0d192450b12121c7cb40598dbe1ab41b5864921ce01620c8d13b20321d22047c00d011d046e27c8908811f023c00590490486091c8f18311077a0cec76d84b1082e104c2078661047244ec528811d02362434488819120b908e676d89ff10a6215c44c811d0471023e005831100c212c420b8b05169a28541de86ad1b922cfc20c808f166e231459a441986060c1c3a48a8a8623002c5a990491db612c412382430946105c209840f0cc2057c491891f14ae08e608d81918dd60e1c03b86fd00da34aa056c5c712e5023e0fc84f90fa501661e188070d9d002e0058239015a003402c806123c600ec0478edb03220c442ae8c3506061d245594311948a27f43a48303163a1b1c37b419194820494613408f80c22e942ae8ba280b3018401d8b0316522cb450981f90d661f8c3bd83d10e360c0c3a48a888017018411c80ad001a00ec2588fc30832105c207800b0d661f7c3eb86f90eda016418891e3048610e427d85ed0d661f8c3bd87e10f6a1f7c37c87d90ec61c9c2068c3503f244ac80986f10dde1bb41d383a50eba1c940c89129011e1e1c24e90431c6e135c2d645ed93fe1d4c52944fba3c61acc3ec876318da292c4808ac1081a1d243768303163a242437b84fb074e27ca21ccbad176a))) (q (q (ReplayFast.packedGroup 6 0x3df23c3c21501a919f635386dd2141181e0f788ec871742141de8fb11f162e340cb855b07160ad4577455b884e287479a438b8c76170c7c0892e86eb18f42e085ff055e28741c58ba906e90d961b283908a730994129802a80e714e40394545920a0e82065c0cb185512b60778fae8933017404184cd2085111e1718544846b19f4801422788d600ea103c085011612f205dc6370a2e181c11a842500961302022c60d0c1201141ca8772808b011457780bb0ab5011602286370a36157c24c40458c1208d4027804b038a08d402782270112085c103804505f6289489c4227872a089a022c235008a014c00a84ad0b621e1c35c862d00ca3a6489c8b63072e034c56284468f0f1b7c46344ad846a011402980150dbe1e1c31686030522231c87f84ad00c91e1e84582350096013c8b28cc48ee73a6411a44998c1208d611a800d04cd0ed636e83b109321e5a199c631076a0cca2e2d15f0d422f2a2b4c6db0ad1148631884810a4241bc87586950d3e3f242e247118e2210c23a9c63b1df112ee35384390b82472415788d11016258c482830122be1ff425d8fbb19dd1d4637191508d7b17041da446582e24392224c465089105060088140841f083c6a141df83be1af2334c4df0cd11d1618e8259102d1cee1c18a690b420eac142873a8bef0e0c2fb4743804a0044133473b8dc60e0c1f346bf8d7e0fa2392c4df15591c360388cca8de30a4c2f146c788fa1b1a0a5c64302961bbe2e08e648dd73efc76546c78a6a4974882857a8193173478580c88d8331ec0928a788d7f1c341f346bd82ae2e7a23fc47f221d1ac619d913a8d1b012c55e46879fca3b3c25f466196ce3aa45a045019896105c64344518d5a1402099c13319b2114460e465f86760ef489d4635902a00aa2c1c63122ae12042c14621985e315a30ac04f04cd16b676e931b1d16061a138c33b04e10cc61988fd52715155634384bc8a17029c21281ca882710542098ba28047003c011842f26050c4636c86490622372436781ef1f7d14061de881c85af022416b4199842616fa095c011033204ac8eb425582c2142c12a85010a2e146c58f82550a02147c286851b08d600ec36c90df01761a5c8b34501801a140412a860d0aa91406280825508d600ec0b085d30dbe2c3c10987bf105a18c48b1837f06ee185434b869307b6027c2d64325801a0c9230fc42f204a4a522d6cf311449157e0528eee88db02a48c4846d03810956235803b02c2157c12a455580ca15b42aa898d23c6267225bc0a51dd5095612a800d0ba6215212ac501096e1454277846b173a281c12a92e6896f058428082130b7e1b6c00684b702c2140410985bf06ee11ac01d87cd23a21b6c8e6837f091a18c4302858308f616b2156c2ad1089185631884bd0982071423f90248b8b18c425e862321da027c39545ad891a0f6c85b832e8b07221c3114501801a14022bac47f005515ae920842e89d3050c274450188d600ec0b085010abf02a429ed22d051e3922285c0a908d600ec7e1823f1c91140635987d90ec6438c79d8e9689d3148434f850a828718c40a18fc50a41050e0cd814288d7003401e441b89f2102c9a8437f832e04ac0df41e783ce07bc0e084af0afd0cde318847b09be12e218cca37083501d618e8336807b05841bf8211258e085410280750dba00f4893846b03fe3a4201ec03d06322c2a273c4e709d21b52236c10725e90dfe03a83b106fe01d62e98161007a0c6403a846d0a0218fc054831d1df6484c11f86b30fb22d34905811926863f0442d450184224b1c10a82050c7e02a418e8efb24260aa406a847b221e2a1c28489530f762a7a236c161007a01d405481c108da0e5418e921288db058401e8075015218fc2364499893248b2236c31d1df60f941c792f680eb01d4235c31915dd0f6e3dd919f056a00aa1ebc65702d10dde098929480eb0c640b0807504220c9203ac501007a18c40b085d306ee1a843498fff0b9e171c83e853d07ae0f6c03a846b2072099a235c29b00ee324a03ac6310d2614f41ed8fff07ae1a8497585cf0abe0a6c649846b00ea11b423d89288abf252c97b453d8d424bac2e785cd13ae24bc29e8051038911b625f84b908da48fa29ec5cf0b9a1a84318839913ae188425f452189024b7a1bbc31902c200f4285837715c105a6318919f0c464d0c0b44377863200f40b083770a171204732906f21d6200a280c7a10633058401e85010632058423b86e320621a4430a87fb1d2a3b4c285896a8a03058401e8501015218fc10c912525ee3bea280c03d02c21f2c28a84b780ca15841f6cb4323c62b2a1e2c9d5125100f601e83c502c21b7418e833716d616821e2c3c502c200f48f18b6b1d2d0f1601e816116d6438a19bc38f066d0e160ff913c86330c741c2403d807a0c640b0855b0d661f641e2889f0ad6159463843c5863a0e3c10883ed0d6e14042af432f8a7a24ba18cc319007b058401e831d1d4a449410c832f075a12dc1e28cc48a0308fc8c344b78ff618cc62682af0d2e1a4c4ea8732874b419c3f481be807b00f427a83a4807b0584197803d1e0e0e9635888a8865f058419783a50656308a1d2c16106560cbc1c2c21909a10cbe306816126b6278218cc6bf070906a631881ff03510586006823902c200ec18c832f074a14043599049047e17b429084b71db6) (ReplayFast.packedGroup 6 0x1224015463d8d4e18ec2cd8ff30756067c31e84c708421b1a31ec63b04ca029c77d45d78c761a9c00d82970b3626cc01d45c3967e152c5a741bb8a52359209cc049020e06ec09c45b994be10d451e459780420224007808b04ce18cc314458d80520054133414b847e483207cc00d166e31bc07c8ac118d6052c6348f1b06e9052e0a58c6f08d616320a5cc6b01f22b0432f8c7081f3052c5d68c6b006e31bc0a58bad08d603e4634414b98de003459b859718da0c1c5b9814b23c631a20a5c14b18de0f2401d8363053a31743778001047e43dc1a34597801a2cdc1e4858d0b2d052e637833b18d631c435683bd001a372459b8c6d23c60c1c63486a70b8218bc3528c5d02962c722cbc60918d116366358c5d18e23e24560865f18de0ab40b0458591ba160e2c582d1060234ca2b4c4eb0d9a4a9204bc083012d155e02b846101c2407c23f45398b521ba43ab4097812e1c3a296cf6f0b2d13c630190ca815700441a1915f015505f6301936a8087010c0be800d027111fe01a806887c7438c330438189d603521a8c3511a31056e39d815a86e345042c1434f9f7e12f2156c19b055e14b214bc4e915dd083e6418bdb16f22a043bb8cd8836723b43958380808b3acc5bc401b80360a5c02291891d5a041c04386a7036614e4210910f072e21aa0d9c04523123ab408381b3010e0ab479a85c3041d0ab6022819b1d590a5e00d80451d5a021c8c481070d32234412c820f98aa10840e5c2ab005506ce0d985c111a2110429c82ad005506ce210847e808b01141098f60808b011441f8556808b18240228f71237501163a2860b041d00260048bd7008a29e414b8c7b03660dc466941b3852e06cc31e86a7214a33b20d9c04514f231ec14b800919ba0d3c0068b710d8206c47d0840b082a23fc60b8515039602340da81b303e206342dc928b19d10dc60068b710d8233a47bf87770ed20c0c396922d011a3d0214bc00d16e22bb40228c7b0d8200245eb804514f233b465f81b1069233a43b18775052e07c40fc805519a50a5e0228a7900122f5c3bf871b18861634675428f852a355a022c29709e215a45778cbf0f02066c1f18aed06e233740228ceb048a0a3c1d18ec911fe3a649208df487c713c41f14569801233a41578cbf033614b6945879886e333a4278852d06e2310a296c00d16e2011467585ff15da00245eb84f119a613e493b87670ef21c6c0f885d7197d04be1308335032e4b745de812e808b33b436c8045218e3372022c6d919d218b435d800d19d2192434990db223e011496a8cfe89e332fc676856919d10a3e1a2800917ae2bb496a928e803709644224009851e002400d8cfb05223e9467444b7854e0b6a089d13b055e44f4408811310161a741ce919509ca25ac7e787a2894b18cc157913d1022044c41284e508063f3c7f0400980120a3c00d8ced19d21b743cb4009851e006c00482a7073a066c65f43ff8c7e245425b8ffc80130a3c00d800901a2064c1cd839d0d3a0abc33290e119d90026147801b001233a4319913b055e1a8460c4009851e006c4b386dd001203041c28ce8851f0ec467641f783422c52047c11d03ee3c7200dc34f19d2023c4b3828f1886006c676428f801a0ffc66e92d516e2023c24a86c111fe13c2047c2970a5a023c1478ce8811f2bb42c28cdd200e161466e8aed188614b43c98c7b11fe1f2c27784a51e7602343b492f90f4a046404745858a5a0ffe1ff8ce88a5b33a42968cdd0d4e18bc7f68cec8a5b2bb40068b7107c64b5447f888487c733a41b8c4e9197d0ca61c19184852f00345b8428f8a4232fa142c71b1525077e26e8f6a82a7488c359403d973200f45ca4037806e01c419d92eb10923e740a983830756077c1f483e50d6e0c0c14786b30fbe1be41428a610c46190c3398cc8851f0cec97588490e1a00da0efc03704221cea01bc33b25d621247ce815307060c9c8c582b3056a00dc1d5828f1b3e0f940ef82970a5a0ca4311828114c10ca6296823f07060f94768800d0cd21acc3ec876306520d1c5984329a6b2125a14bc3ab07060a3c1f280371b3e077c768833b25d6212414b41df82a60e0c19d92eb10920c9c7ce918b056600dc194862303be236425e80ef09090ca6334840309090a3e1c185851c9a00dc147832906764bac42481530706462c1598f3111aa12141f1428f8652054c19d92eb1092462c159803706e23cc446a8485051e14b2242c63123810dc61c18ff307560a3c142800b06e2121476e4585851e16147f983ab0f1e002c3c4848582a60e0c19d92eb10920c9c7ce84848f1f0cec2c2815307064bac42483271f3a00dc66583e3090b077c19943e398020a5e6ab8a8315ea024462541df8d3e1a642bd8f4e82a7077c14281df052e0e0c19d92eb1fe60eac0a941df852e077c7f9833b25d621241c1918b05660eac1f2873b04362ffc23d84870a5a332a14bc3ab0f423fcc0c9819706764bac3c7918b07060ad41f1896f090a00ac142829714d204c40c541df851e077c1d587a1a6961cea0efc38307561e841f281df05023df20efc78f0dc6462c19d92eb10920acc7f98edd0af2121c0ef821b17fd1e861c1833b25d63fcc1d5827b02a729a41b881531dba121c4b7478f8f1e0e0c1d583e71d560a14534478f87560e0c1f48ff307ce0cec97581dd12de121c3c4cedd050a)) (q (ReplayFast.packedGroup 6 0xa5c2eb401f803e04ba06fc0df235109c62e78270856703cc52442b188c211fa084c10906a10a5e29084e88527170c5bc42898caa28ba139d3030599040e0818490846b1a6416142238b8e1002107c44f132d033601980cd088d06de08c90268227044c252418b87721ac20bcd04716cd05ae7da816b1ec5050632987ba814f45cc349816880c30c7416b87491fe6462c7ce83ab21fa0e0c1538d9f07ce0f9477d86e3037203bc0ee822502f2050403080a7031624540db90d3098d06de7b68c8083170e0c1938ff30c1e18f414485ac82831d24678411784a60dd206dc00d041d010e899804280ab045c52f404380860152031c6a70c1d010e402858b0db6018c0218217036e4d742bf869b0b060c642c2404380c600342c5937500861b6c60984310d3615ec9ae813d0b6e4d9c0bf893b077e1b540a082ff1a320a6a031c58b0db63e3406d818b0446018c06d418b801a1c5c2c5818b05a1018e0f0800d00c61c5c01d88050b16193c46d8f670722047c116cd7b0469088e00680db0e2e162c699818b8d3608b42bd40db8b16036c3fa412d823e05844c040db8b161b6c9b381e101b6018c402858b031625dc180812c831707841df82d10d36201436d818a825b1b2427287b3025a088a0a0c0f50b161b6c69986d50d360bd42bd84e50281036e2c580db0e21062e2e880d481b7162c36d80db0daa0b4434d935d03160efc49d41f78372272a0c5c58b0db616da06dc4e501b6050436d858b26cd0506402858b17fe25dc84e935c81b718246ee858306023aba06bc1ff1155030624a800a8177036c4d3409b806e11aa033c929077200ea026c33b05d500a61d783ea80230044006809b009a02ec009833b193600a42bb822c8053019c01486370d1212e204dc01100ce1b7c14b86d90c6e120404d90eb0bdd02ee03386d90dc22baa026c00d0052004403386df052e02ec58340298022019c36f82970db200a4240809b01ae1f9c29284848053019c31b818b009a062c03386df0db21c4c00881410c120a5c31b86890c1a470421780c1005214d42968650809b013434484bc8317003400880670db21b8423e80bb045a004c5ba82731935035e03386df0db21c4c31b848101ae43ac25e82b31f7d050601289c88177019c36f86d9045a1c4c240847908fa2dd45e889050735026e03386df0db21c4c31b848101ae4b0c87582b50d021fb45124067802218dc033809b052e066c29081f68137019c31b91d90022050424080d7103602ec2c6809a8283019c31b91d9002218242c6814103162dd40fb427386762baa0fbc6bb0d2e3fda0c5c0110c12019c31b91d90b1a183404dc63701362a7c25c41418c6e47641168fc50af5026e31b8517153e1a3425f40678c12019c06b809a81cb1aec34b839881af18dc24083fb1e2a398c31381f7033e19345128fbf1025026e301809b002218dc06b84bd01ca05048e086bb0d2a4b7a0a0c0f11359039631b809b01ae12f425c804d040e18342178141005219442c5854e81af183405fc51b0a9d026e033863723b2022c23c847d045a15dc05f809b00260d0413985450ad207bc58b868f0a363efc1df9104817f08b404586370d3a0e840f786cb162e180c2b4868f0a36441204dc63700ce47641168577017e180c04d40bf8d2e0e7a04dc4070c6e47641168493229e1a9419d803b2536162c678406780ce120431b809b206a11e404480110d761a5c64d839b1e620ac47df80bf0d9a3b8205fc63700ce1204008809b0d7640d423c869719360ac40448f311f7e18dc75d8ee0813715dc35d86a90459019e31b86bb011218dc34a86970d22435c2bd8067013612f2033c6950af6435c34886970112019c04dc51b1f7e44bc88240678d2a4b7c35485810342219c008873d072a022431b866d092a470425c80bf01ae03c4077809b0d1e20240c582b500560fbc072829305b2015c0338d771b0a35fc6c38d8308b20b9404184c5039a140a16ccd371a4e34b469a8d310106131402e853885271bec381877d0eba11d471a85a91ca903966b68d1f1bbe37846ed803101ca0f4c23a418b856e00a475a40118c6e155400890eb0316431c890871906420a4c16f82d901420a9c3958fbf0d1d0a4e008863703161aec86391210e3210e4875855505260a9c167834e85270c8434b87190c6e0b6c1cc80a111ae1a3c28683b91252459c575418b8642062a0e5cbdd19b607e4541418b8dc21b6436f87130d6a004425b80a7039602a424f9093001a028414981a121d608a4126860d052241c40c591ba893f004436c86df0e261ad425b80a703960684875863705560a9c0158fbf21a6153a0e5c5810d464dec20240118aaa18dc2bb84790022127c0e586ba893f1a5c1908f3107360e7c47680a10a3e19920e5c321002211f40458637049a0b7c8a480a7039500462aa847d08f215dc0458637004a00441a1849f1e620e7c4768315054e028416f86eb0c221b6436f8bd08c23431c3068a9e8aab47ec3088f9b23f615ec34a8535096e029c31a44b7a1d618dc25e8555096e3efa332c63705b60b7c76582ab1379184621c800d0459079e21384210c761a9c35d82970336241476482130db640041cf861103ce23b2330c221041a060c32e80d48caf195c996463f823e420a2bcc5791f75113612c837484cb23dc00042538b822f2c1298265089a) (ReplayFast.packedGroup 6 0xb1e2fb846b058b3e2456f42bf801a2d740068b450a962cd215ec7551995094e12982bf0582385a129cdeb057a37b2128c6b507d6429a0f4c5f30c1d079e4d18353216906de2c988ee835b1b544bd85bc819f0f4c0b085a320d100a606783af032600a40df81c1201646f41ce416387621b741da82af129e44f404e839d03d207fa097c5270c72028416c408393ca27dc02185a081032cbc5118091152d01fe53f88d880fb1e54590401b87ca006c8f3407b8bda11c2038c22b0385019e318847b066e188a00dc45900f6019c038801b11c210e447e801b80ce01c4393845900fe01f4040801b010600344468965055e20cc0549213052a3bda00dc07f0e4e116400d83c900fa2394006887d12ca0ab4413408388b201ec21c407180e2020c097816300fe01f400d874d010224b411f800d0ec61c9c12f81ad10fa23944b2834d036e209a0d6c25104be01fc22c872700f601f43048943113a1204202896525be210a097c0710e9a006c03e808110ae24b420340718e9a01f40408071025e01c43a6801b07ca01f404081630fe224b4006887d111a00442e1416390a2111c03f885f0e4e116403e8965052e2062041c72707ca01fc03e8001001a11bc3a6801b00fa0204496840708b20f94132835480e31d3400d807d0102218c474892d127e00444ad40678f221d3422c83e50036020c03e8081092a019c03881630002218c49682c512b6128418184ef072625820b1c7630e9a08fc163800d068e212a038c49502c608fc038416388b2006c1e483e50002002c156893e80e312543b1800d068e116403d889304a62232033c79107ca058c038806707a504be42b87f1086101c63c8816308b20f94218892323c6197c42b40679246010c47e401b87ca1acc0f387d9003604bc1b88375001a1c9c038806682c7020c03e916e80e30f94235807f00fa01c404d883d0c262d32033c6e107ca01ec03f808300fa020444989070022259441c819b02c6453c6a08f6505e61a5c6df8db309c61e0495781ad00ce0b3c77e437587ca24fc7ce846a86e30f944ad809b12d104be00687d90ec61c9c30483e500fe01f444e834712d208fc0008751122e25944a184e91085006e0f383e507f611ac097801b0a221b7415c8e9f12b20ec415780e480370f942358961001a229435383e508d604bc15c87d91d3e1e44041807d06e2006c2cd85ff12a244c447543718fb21c9c03f807d06e2184c41e43718fb21d8c7d38374858f01f404082c6825f0f9423587d90e9a01f4040837112b2219400682c7047e0004488807f12821c9c1f2807d169a2594097883c86e30f942358371084e218a237c84b10ae259440c812f10bd109e42f87d90f22109c428913710c2010c43844278d4e40c436e887086e3109c0068370884f0f9423587d90e9a01f404082c7047e11bc213874d010201f4163823f07ca11ac3c88763001600044748349033644dc08c81bf04322532213c7d90e9a020403e82c7047e0f94235872700fe109c14b883912ca241a213c4810c620f943ef86f900fe020c2e085e304ca1bbc21386430ce213bc25e83551246370491a838c88df0f9449f826511fa1584466437187ca11ac3ec874d00fa020444987230b8219b43ef86f907ca0004300826510f6223437786430ce213f40bc86e300860dc21fdc1e700f600dc424897083cf0fec0f3884d07ca01fc03e808123c622d423787d90e4e1d34163823f000222b44b288b3025e208a0f3c8b903ce197c460446f8d660f920f3c3fb07ca00ec03d807f00fa0204237884d114222d48ae87290e9e0b1c11f8001143a3b6c456812112ca1ffc41181e7116511be1f2803b00f611bc45a85ff0976045c459446f87ca00ec0b082ad1165116616d83e4888f00344254431801a2202217c663026d101e30489168803457c1578343073a0f0406b43fb801a21da111c22317950f1631982af07890f964bc83e50086251a179c19b00f601fc041807d01021b848a78f650d2e36cc6df8d4109c60bcc91380f101e620a21f2c955126e151c48d43d388d60f4c1f283a107f6152c55043fb844e0584235854b055a2eaa1f7c00d16090f9623583d3044e05841d08aa3055a2eea1efc3a115a90f4e113816108d60e841e984b11f863c6420b823f01f24aac15683ab18cd0f4e12a8620875b089c0b08f1b07570abc31987491c9206441ac830301e2028c1a186f701ae0e8c76a43a1a3c60e821a7c63109721304052834e87430034871432b8022093c149422d9b0e35dc3378d8a816318340af91bb21f60ebc1d6915301621a1448c40b182be3e7434192ff0c12168c19586e1079219b4306822d0c6e18e433c80b11e0204f409684291e3e3c8c7928d3d1e42388c265849d0a0908b6304868f027a04b411643918c6e415a1c0c0890116031406385f486df291c5d381f91879068e1df82a712c6068c1ce43518b9200aa1a7c08b0ae90c9e10283ea863335ec35d42ff83c60e0217ac46f06dd0bce494839a811f0244047405b80b64ce2175c64307bd0b6e1758f531952010c16d42eb9ea6152c640804318c10b6e645854b18c10b6624784bc826b1b6c2c8813510610b5e49980d50da20bcc34742d19e72179c7a242cd832e202c818848d0c62258c3e7862483bb07740dc849a858700341c841f78ade2bba08bc441022d07760ee81f6825f)))) (q (q (q (ReplayFast.packedGroup 6 0xe4c077821504420e3c0c18737022601540c1800d01061534131863e80ab297c02a811c80f3060c36e800d00f2040c04180b10c1e113c0d6820907623b7c5fb912d0d7d08260c1810300f2003404180b1043a183a0d6c043016d040e03c81030c1a060c10d8209043e06b413e86430cb2196c0ff88df011625d4478895f12ae106c24b42358dba08d213ec0790206113c36e83b107ce1b548ce8317036e02da0d6c60d043e1b740ac83b104b9040e10f86dd0c1e19243169061076209743e340798306182401b860b001201e410f83bb0a5204cc1b1872f1f3e3edc2708e070bce3e6203cc60b00f208848dd40798c1600dc36e80792376010c106827d06c606b43978fb70bc20fe414d83d9020506b62e081ad1e6501e62e0807903ed06a636a8a370c55060e19b818281a303440d441f78c5e1bc20d6c62f2225060e36e8183035a08141db83e9052a0c9a0d6c2f1035a0d4c05b81f7089e3f42178c1ad06a60bc211ac6d10daa47c42228234835b060c10c86dd0052060c1d882190ff61b7475283710b1e06b20c1c3530306087622780b683230ff410e418383060dec3558353074e0a540c843a79b6e0dea0c1c37b0306002c1488db6830745641bd865d0cc2060c41885ca830719740c186ab0a3a24842c8896a86f7183c1bd83830522002c2358353083215bc65b437b8ff2183a1bac6dd0c66477489381ff12ba1b421b8cc0d07d50d4e16d83b10ee22124235833700861b741a986d50b260d344c1435387621dc44248337008619641a9834d871e0d3476f916c86a711ac4c1434d871e25bc7994337891618ec2ef8000866307849664309976e0c245d7860b25110c265dc800d160a0c245db91e31542197c5d94309976e00461848011175d0c2619b8b9b0d661f643dc825508261752008c011089a00ea008c3ef177200ec1a68255175e00445da85c106122c743218e6517550c2601d834d04aa2ebc008833717362ed41988bb1209208fc50e8aa10d661f7c37c82c106a613f418480f886a7170431884330ce2190c397836322f2129c7db8ef30bce3c3a1a6c33717361acc3ec87b9174648845d7800d00023c6c58243318c020cc219bc60b06632ee45db8baf07a60c260218baa802318245d78bab176e1acc3ec87b90c1a2e6c9108011174507d65bb81f519c109de13b8b2b1e510bce78d800084e3159c07c40e9839a132c07481af87521dbc138405b85b6192431690e7035e102200dc01b00b50bae00d8556839f006c0e740058036001216cc01b09910b3e00d9074858f006c88442bf80363712155c01b0dcd0aa600d878a854b006c821427180361c52134c01b0dd9090e00d87c2833b13ac3668bd0830324940c08082823b020c08e81a508be3c72060c307217a311406740b7857a02dc060819d198d09060488f42818306740604163805e4472060c0c1048211ac65c867d02c509064a28848838b317c7c28a6283572afc1d08c5e826f0f7c65840c1a10206ac09b800d00ca18345ad8cb904aa197c0604137826e06ae032860b0355058e000823f001a058a0d5c00d0c1a068e5ad8add23c632e209bc065034600340d5803b026e2d6c65c8bc71e320eb20d5c65f0c1a33020d1c1c5000208fc006803b026e058e8248b5a816f420405b411b8db6269205bc2bd016e058c0d582bf00ca046c1208f1b0346090c25a42478db61ab41de865f1f1a0dec91b858f2161068e36d800b02c2142c1b58fb11f1a068c75e8d6084871acc3ef86f90db647440cc8f3d09de242433883030c86425c01d82a9213109065e18cb720923c6411f85ed0756002a08dc2bf048232c41218c33196e13ec08d4243996e3c6c2f6424187a6071632f82da81833e2c15382ab1f620cec1de919d001a030475f8edb070e417a0d5c66d0762467408982da83230ec436e8d5f09a1058e05b82bd0322330c4a4866d02270ec40b182e90225064615e8c07016e0afc6618bc9035608fc3058cbb055e1d2418181c50f821ee43bd87c9032219cc35082ea838b17b461b91f518c906ae1a3860b23d632ea060d2bb032e0ffa05bc0b7180e182c06040cf912e3ed2060cadf057e3e2465d40b7857a0b1c15f80b723c6019406086430c162f0c1838b1c818303041de8f8b246e182c36d91e30cda2f0c65883071e323b6c38d91e9023207e44f18a63070e4d0c1988e2a8183478c3058bc3171e006c18391e3127a412437b8edb0d662c74484824105de0e9c08c87d90fc6132c3a6877b0e3607c407487150e960a94496808d0356071453140b7955e02dc3058ad6816f0af41638aa5016e030412a82cf1569030635987df0f7a1ab419d83bd01821b6c91b8643019e41dc9c140cf84d209dc2f58ad88183006c1de833b0d5a2abc35987e10f6a1f7c37c830506120afc8248243048e08fc56a860515b212c42058adb04e203041cd8197019e191478b83cb03e607ec83a899300ee0e1c76040cf9c6e19c455a84ef069d030600d8ad50d661f843da87df0f7a1f643b1885d057e280406081f9081a157478b8ffb07e217a205bcf1907a20f3400d81cd10ba2c7448482ef099603a438a80b70ede1cd41d4835d019e159455f42cf9f1e2afa163c2bf00ca182c15e82c719760af416782d90596278a16cc55919110b3e15e86ad0d661f6416c8423059d0b66644855119610b3e4f1924f18bd) (ReplayFast.packedGroup 6 0x9c22284211a860d3a028c021002a08dc0338011009a029c0068e9904ce45440b585c10d4e18c45f28183016224bc808890507821b0c11586a5022205a48b8915a808f1704353863117ca07040df809f04560344298802b08420d3a010c04700a21784033816b00a21704008804d0c5e0084305844503ee1804032844b13bd0086058806702d6003405380470042005402886a70b82097c808822b23ad014600a8047046e019c053800d129618548b2812e808f019c00883d300023da200ac0d7002a011c12f8000808f066c097401581ae066c0338011009a029c0b581830162014c2ad811d084a019402f801526860efc0434015802a109430f8051008e02947ea860f05121fdc6a182c31666177202fc05f02d504760cd816b00a6156c0528631032604dc08e865b0ca604d209bc631072a0efc406813584e6183a08ec16b0c6212fc23d81930336166436b4087978a467a029c0a50c62064c04380530abe40e425f901d127607fc9a183bf178a05a206bc193032e066c0438067009a060c0b580b1091a035c1ed865303fe027c08e821d00c5035e06b806702d6021c0cb848d0336013400880b1025e1a9c30590110a52019409a81f7052204dc1cb837d219104de02680110162440c4ef41358d4e0ff41cb833881af066c033818302d6035c097c06700220f4c05b856118bd04763188197010e0b3415a8397032200aa06bc087032e1234353862f0002178c1668421056a0e5449740a782d602761578633013a0b74916831f04ae029c2e2808b0801029e1578633013a0b7412b922d063e021c053409d810a02740518401014f065c0c980d6809b02c436c806702d619243678dc903de439c8a5804d033642cc06a80a70726236407981c0814f06dc41d404d8306019c0b5812f0162452c36c86490d9e37240f790e70022013486f8311014e027c34980f50c3a436a026c0110c120474026412f855a10ba033c067171a0b6c32f801103560b6c32f8b8d00ce004408ec55d026d019e16d8f8b00224d0c033800105020a4422840678c5e17043538f8b056a3ec40cb833b257615c41de80b1001a0e2c335806701aa027c80e819125ee0ddc197405b80ca01662b082708023010c05b80590022016c08e80590022091a08ec387089e1b6c4d2937d0c1d044e8e892c680b7010c05b844f0db601644d2801102d60ba4307404d8d6601343ec40598086016402d8011016e318c2a48c8c80b702c436d86b30086060c8be8309016e15245dd4059816e2afc2a48acc80230044058805b11e61b6c021816b0c923724873862d00b21b3c0ba8591072a06cc10b883b195501363dc8c5f016e48846124011809a016c008404d81621b6c0088183009a0ef436886430d661f7c37c804302260c2455f8f6318c5044e089811b8c160d52089c00d0086044c0e28b568227013400886b30db6010c0898643077a48da089c183001a1f7c37c9225016e068c20a867324a60c22008c043043a00440b0882e80b318c436d86490a360e4409a832d05ad00463058609140e010c05b86b30ac2010c02686db030602c4008917d157d0086010800f0882099a026c1130cbe0132011c0230a2a081a026c04d02261b6c02180b1077a0cec7d88a590da209dc9b6404d822615c408983c3016223cc02c836b00860354097800b05020ef4026411382360584006804316ae058402181c48163047408980b10086158405b411d816204740a4862f0bf904760a480b10db61a6408e86490c5a188c0d4851b08f63b6492a823c8353047430686ab0292047431686990c92188c27081a9001201942168429086a397a08ec11d1fa106a60588043191d0526356814902d7060c01d41498162010c66141138162010c0898c6480ab01541c641138292044c304800d0d5a060c01d80110352000411f816a835302c4842811282d71acc3ec87df0e9a1be48248a8b02d60a4a0a4c0b10236044e058804318ca1ab40c1803b01621b6c348800d0226007408e92e723c60cfa08ec0b100860872089c0b10086317a081c05509a1032e34c869d0195034e02a916c819744ec364911e816302c4065852b1ec210ac00683e30c2e483411f8aef0d321a743a482af0ffa49146d040cb81623d84215800d1f120f8a058c00d07c6153c35682db07a63da478d826480f31884065405580f20b2c1d8919d00f21b7410883b300aa003434e91f31fea0e3c1a68dc3231e3ccc06982b700263b5c51c407980f2010c02a8183198501e60c186f50105015602a86ab0dba194c748405583061b7403c873707aa0154081820503fe1b44058912d191d02c603c838303060e3c0418103043202c42a98b928163060c0818219016230f42a38c2a816301e408183d50dba015439b820503fe1b44896807903060e3c041814907060024081821907aa1b7402a8737040a07fc36886d5022602c434c90951fb608d483f8fdd09ce18bc31981a91f6e04744f58cc709f23e24667411d85a23d22058c183001a02c2089c62d10de08d2081c05500f20e3c1c190950306020c1ee83d50e6e1b740068103008608340ff86d10daa1a442c785b11f8e07441ba826f0c5e044c5a88293160202040a48ee91dce19bc771411383060b1465d410380aa01e41c78edf0449015603c838f0306020c006822100aa02c65a8855302f1015603c83dd01ee)) (q (ReplayFast.packedGroup 6 0x3443f740e783b6135c16740d99a5e34c469085b51a45035e054806b0df61bfc3c1804701ae39bc70684d7057d035e02b84d505da0aa40ed8e128153017c07180d91aa1027e7388e671cf60fc43ea407f8d4e142430740479ca2394c8798e5880471ae405c80c70702002c298852f08d24c0a005c6a70d721aa4005401b814a1a9c34986910d6a1ae435484dd0036022404580b9018603143148c210b3a002e0118113001625b200dc0a501ae00fc353860f089e119c023801b00fe145404a80e300d61bec37e87010e061df438487350eba33fc24a805f0d6a0fac34580a9013e376c6a284ab07c2377a054c4951ca6356425583e11ca9027e0b980e30d4e1aa40e683cb212244341008309034a15740858097848a2c4204ac6a70c1e125423380a51a5e347c6968d311a42039c17281cd01fe01741f88d15095634d4266809680ff029401f86a70c1e113c233801b00be025403f809f1a5e347c6968d311a42244c02e83f11a520a1c691822f01521d6c3a08269117e270c07e835d1a3605dc87740a985ca424400a82b926ee345204fccff0d4e183c22780e300d61bec816805f0d6a0fac04f8dd71baa0a1c6e680cd13860d746c68177214d027e353860f089e038c03587010e6a119c34b809f1ca638fc1438e09019a0bb4171835d1cb6429c0bb8d9d048613343988e54813f05cc07186a7039a0f2c8868201061206942d1855d02161ebc1b7409580be1ad41f5803f013e02546978d1f0a76244c184409f80be1ad41f58df31be2372c29d83cb06110256071800300be1ad41f5809f1bb2376c2a183f11baa363414381ed012a373204fc0e300d61c0c3ae86fd0e1205c425480a90a76027c18483cb1ca502a67288d5b221a42440d282b91d01027e001854301c60fc429d83090796367471f81ed050e382404ac0cd058e0d7407e815c80ff00fc6b88d811b0635fc6b68d1705ca07341e5817305d603b483284cd05720b040d28d85056634f200dc05f0d6a0fac233844f014a38bc7188d271ba238b46f683f101c20ac40e686fb0f0640b471482871c0608bc45f89c32156006c1ae8d97086e429c00181771aed011e353860f08ce113c05280d7007e017c35a88d90b62403424a80471c5e38c4693809f1aee02546a880d921ea411403f409f82e21e9a023c6a70c1e119c05280d7007e027c0238df6813f029406b803f0d4e183c227809f01c601ac37e870911b216c4806849508ce1ad434580a902223572054c0a501ae00fc023409f8d4e183c23380a501ae00fc0238d30807f027c697803f1a41011e46c85b1201a1254353860f089e035c05286b5008e34846f980e300d61bf43848739168e35c403f8d49012b02a4819407f8b62236402f879b012a094c0d282f700fe05fc14d404791b216c4806849501ae1ad407f804702230444054c5b111b202a403f8dc31ad104462d884dd20660444008908e82231a9c0888c77199e151c0018cf682231aa40884047892a1a9c307844f014a017c35c86a905be356c68a83f101c601ac37e8739083a011c088c52b048a0f8a023c04707a60e1c6aa40ff8d4e183c227868b0e161bfc87a8cf481af1a9c234860e81a31a4c35c87250c45029e35a830103de05540ce40a5852202947208d2908d230fc032845b1c85029669480a50502381c053846708c20192053c05f1c52038c72786a70d261a447c18e43089e0bb2052c05f0502029434886971c5234a47038e4301c600d4171845507e2019499886050df61bf43c190f31c9643041b98e3f014e377470c90ad04660d7c07e8e9d1b31029e6948455006a017c71480e30d2a391c266898f059e071c2a18d991d06463c2c08fdc814b1a9c23381e8813f00d40198df2810f39ec70982ed1cdd01c67b4842a80cf1a4434b907b06e5017e14a8d0680b7073c37d40598d261ae407f4051853e35fa026c0f50451011e3538325130500866918d310bce34ea00ac0dd05820c2a008c2db0022003402886b30cbe1f643ef86f9008e0e8400a8a8b152a48742588a89016e102c1954015809a004402383a100a21acc3ef86f90bf6197c00a80590aba2b1c2588fc30042102c11f824f0015013600880470742014432f801513fe1574501404780a21acc3f1877b0fbe1be432f85fb06ba060c00a804d008e0044006806700b629bc5338a31106a29cc502805f1ec644fc38d84ff09e6191c0e681ae80cf019c149405b80b215741848c7511862b0a02ccf8501f1014600a804d00220034028804d0306004400a8161001a016402d855d0f5231d45268b39186a4124183823f0bda2b0a033ca1b050a2c3202fca311f72281202dc04d0022016a02cc00d009a005402c405b8c1a0e2202cc161081e157459c405182c205e407c8f8514cd008601080b6809b00447b040478022181402d40218022016200ac06702d600840a18015016d009e74c8266802b0084033816b0c62005402680110162113c5f2802700a218040234051889e008400a804d00ce05ac0088051028215ac0a082890b8e18c45f2805300be0f5c29883c113ae130202fc09f203a0702029c341252d0146227802700ce05ac058804d002a0084318801117ca011e0a186311926183c35385e322a2156c210832f0d861cbc1ed84af00e1009e010806702d618c400a8011009a029c058800d046e3a64133804700a2) (ReplayFast.packedGroup 6 0xc67a816f0042006c0118039000e0b8c0af906b0e061d74036830c805b1aa414982e320d61c0c3ae830d0d4e00d401983470ece1eac9378c9f19c5001e02f816f1c22373403f8007006a00bc0168e0b1a9a057c093906b1c1e1c142d584c521e1001e03586fb0e061c1438e875d0f3e16a40038e091c26021c1c387eb1c2a0b9c26580eb1c4607cc1674087a14e0d741b38d9302ce053c041854b139d01fe6e6805f0d6a0f241c783eb0a2600b403587030e0a1d743cf830f1c46001c05a8e151c26141c46b86cd0b461492016c6a70d5200b40188035005e00cc6b98e0b1a9a37a409f813d0272079c756908880cf1aa409e902b037a34fc1358d5880331aa46a680191ae500e601c8cf50046008400d806700fe017488e8d0080bb1aa4018802f006635c402e8d4880ff011c354829300db1a9c00891e319c9019e148803880c700bc8d190f4808f1a9c67186a91f120a4a01cc6a90526017c0018cf502de008c010801b0d4e0a6c11f8e0705c600e40af906b0e061d74186803fa0923e2467140398d520a4c35a86b9007e0c640e48011007100fe35386a9009e04fc09e8743037a0ae40b18d54807327d40908c84804733d400184631a1d008602f8d0480370a1c683400b8d4e1aa404b8bd2800b017c1298d511a920aec6a740038006137434886950d2613642bd86b909be188c35a8f268007008400d844f00060294005802308d200fc031800500da011c02f8783205a019c01c812900d30b8470040679bd216bc6f54005889e017c03486fb0f0640b40028ded1bee37a403380e305da0c046ff4005889e017c00280399c62380c71783f1007100162278129000a382c1f883f521e610ec7078e1309aa022c0538e1480c7029400d80030042002c0118469007e113c0318089050e01b403486fb0f06375407081731c86390488a90f309aa392c0538e4e80d3017c03493311ba101b607b88f480c7018c023c6fb089e4cc4023406385fa11a4227878300ce018c70e8e1f21e60fc41fa8e25087638840f784d50116233c0ce8e2680cf113c6fb8df307e20fd4879843b1bf237f426a808b11b2029c6ff40638f06015c227805f0462018c7188e2f07e23a14155854301fa365c1b6847280c7113c170402388ce006a005c01b08ce1794010801b0006029402f86a70d261ae43548469007e008c00585a10c2e01c41f1806305360e1c1e98f890a560b7c0b2862315dd018e17e828700c6062407b81e101a9018e0f5827906da0094867835a80170294001801b004211a401f80230d261ae4291806303de23b4312800b03be1ae4349862505b60efc35c86930c4a33c2031c01b0a46000c34986910d6a1ae436785bb11ea189477a40238bca113c34886a9216e430400880230a2a2fd408988471239008e2f290c10c8613bc37a8c9700da1bec3c18d0d0d4e01c49a890f31a21008600d80030d22119c69880670046179401090b72182004469c853f12722f8c5fa8d1f0b4e3262010c01b08ce019c01180630041019e69886930d721a5426c84df09ba143c3118d390af63d4c29f8c8e8047006c2338469014a000c22786050012004485b8d3b00c6036200dccf5014a006c26d90b900ca1184685401b80ca008c00d4063850e34a2002c05f1c6204a4706400380061814002405d82fe0062023c44f00be1aa4035806900da02a46e8815f02e200646bb4039845e42aa002c005014a019400d8065014a017c35380231a4e34b469882e500ba114c6978429094e12cc24a8d351a2a133401c80dd05821c1c0e681db1a3e3f6469c402380ca017c35386b908c2116c72e8e31085212cc24a82df1aba0b040f2815f041d006e690845b1bed001605284db08ce01940028d2108c242e46f9400580061a9c23380650bf217cc00284290035001603280030bca017c35380051a4e38f47018461248638bc81684b307ee409437d8d5108ca35da002c49500061ae400286868037342c2308cf4800b01940a387e5000a382c2308d22800b1ae434986230bca08bc091873f205a1e1437d80051a5e34ec1f98d34800b40a42b6856318fd000e05286910d6a006c369802300c61ad4052805f0d4e183c233844f0a2a06542dd803f00fe011c0018dfd1c7639bc1728005038e075c0e988cf1b52371c8c7815704ea019a002c05f1c76038c03586ff059e126426a8e751cf637741708e248007017c0ed80031c5e397407182e509a614fc002404780be38b402380e32235000e0ed805700be000c03586fb0f0643cc7188df705ca039c2678e711cd237741708e1e8007017c07180a91c6239e429f80031aed01fe02f8d271a5e34b46988d3905ca14fc02e84d321e6076c0019041054a345c06e8e791a29018e35a869100361b4c35380630a5211a403f8d2f00e2287c280407f814a14a4234803f08ce1ad434886d3201a19a4227807f02ca02a403586fb0f06011c04f82ef01ae039c1438e4a80ff1a5434886b50da615ec0688ef080c71ad4348801b0da6029402f86b900c60b7c0b280d10d6a1a4400d86d31de9018e24a86b50d22006c36980a500be1a5c35c807f01ca0e6c4dc8063089e14642348467007e021c693809514f63bd2043c05f010e38bc7188e3b1c7a135429f86f503f9021e35a86910da6038c03586fb0dfa1e0c3848047013e0b940738dfd01c61a2c6b3808702ca))) (q (q (ReplayFast.packedGroup 6 0x14c0158131116e2aa2038c011001a2d4a032c3cf063a086426882190dc60ca4038806508d631e44f7854d194501960328cf080e31b8c03a406f83620902034c06919cd01b674d802a80d7066c15782ad073a4afc3db892880d3001c0218070803b2efc0088bc08007000c00e4067800602b2032c0031899018e001899a80bf000c3ac405d80060cf202dc0031ced0166001867a80af000c85240518006092a023c003232d00fe0018fec807b000c35d403980061a9201ac0030dca1aea019c6330ae61ac4157818b11ae3022017c02f004a2bbc001803b0b4a0002017c025000200bc018c297000d00be0128001005e00c42e08011000e1804199403182d613da017c609004900b6001859a804b00344db882f004a046400886b30fb21d8c1a4807c804b0f4c0b082130047494400340218086001a00dc4410872045a003c0b7000e323c2a48c6480330a2c6bc40158c8619d2005c0b117ed001e00882bc800b173c01282b50682014c5d488948007341c14c80070032153c032800508b6118c001800b0a3639aa002c01b00ca001400186a70d221ae400a8d2f08a634c433f90cb1fca153c810825b22160b6c20840158036000c353801480370194001805f0d6a1ae43478d3708ae117469888091a5d006600184f10009002e03286a708524e7a002c0030d4e0014003806500164e7c00ac0bf0851002e002800702fa000a003c60d0005001635a85b72536000e02f8003004633d40b78d07000a057c83586fb0e3a1eb400a817f02f6001c67c8d11029a361c0ec85410b0d001e001801b19ea0014683838f002a05fc0bd8021000e002c1838019070e057c018802d005e47fc0f1803300b2166402f852b0e9202749168439095900ce00c8aee805f00bc678403187a61a9c7b4402f83c601642cf402d80be05bc6b9822d1ad61fac02840198006001401180650042001c67a815f002a002c687866f1f0e082c6298305060e017c0b7906b0df61d1c1508d130e56340a005c0030046341c0028387071e00540bf8cf500be05bc0af906b0e061d74010801b0d6a222400c8199001500663548019120633da00cc6a7002205845ea401580060014683838f070e005401680188017002c18582e31a01002e353800b074226aa016c0031a1e0084003866f0006008c032800519ea017c0b7815f20d6015c37d8605060a33f41e581cf1a2634248608d1080330c2400c8bcf0a8e2efa00cc6a700220f4c5ea40158d6a16fa002cd0719ea001400a829119fa1a9c0b6808300221acc3ec87b913de020c00886a90176017c8f184a313a626648fa8817138100566838291000a341c003800319ea008c032802100361814680801500be05bc02b86a905c6006409e822d1ada35c488380cd0df60d740e782512182362200cc2e3002a19bc02f816f0032372c6ff802d1be207341e5806e805b372c02b83a5218236446fe805b20d900660d282e300ae017c3549107019a092437d87010e060d7439a875d058609441e483a506160aec00c89271bce35146e78ddd2182377c6f284cf1ada04e40a240199b1a36ac0e790c11b51005602f86a91c2237846c38dfb027a00cc06681a506ba0b0c12883c9074a41346d340059a0e33d401180210036000c35480051c2200646c3813d002a06940de8dfb0492358a00cc0210006006c0028e111a0e017c67a816f00461a9c354803100d61bec148902d1bf603341ae82c3025a0f541028e571386056c6d3401580be05bc35386a9027a079c0d281bd0572018c6b14005804601943028021000e19bc683805f000633d40b780570046006c148805d00d61bec81680051c2a37fc17180cd06ba0b0c1ea8e5b05b2270c73d8dab03c6056a002c05f02de01ac37e87090df61c8435480051bd2005400c8d7320b6069409e40159bd21fcc00a81a520b6353407781b91b62040403482fb05fe384c0ea818e802b1aa408f81530fb5001602f816f00d61c0c3ae86fb00ae1a9c35482e3005a001400a8d491ae200bc0778085205a1c840d281b91b5e040401a8deb05f6377417f8df91bfa075426740358f1a43741ae8df107aa0b0a00ac2e3205a017c0b78057019a0d74161851307920f5418582b90576005410a8205006a386c16c89c31c4a3ddc6ca403585f61cac06a84c30552342416c81d31ace06e46e340158d4e1ae4354812d1a7a35d40778ed11bba1c7a002c2e300d61c0c3ae86fd0e120014066801506ba0f2416140058d4e1aa46b88005034a00be4c08fc3023d0016046809301be00bc002402d80d61bf438486fb205a017c354813d034a00b4124809304a6037c017cddd1bf100b6354813d037a352411780cd06ba0b0c1ea8066800f017c0018cf502de008c010801b0d4e1aa41498039000e0a6c11f8e07005e057c016803f223900be02f8f4b1baa011c354807f0525001e01c86a90526017c0018cf502de008c010801b0d4e1ad400382e3005e0f241c1838f07d60c3c01e83a30eb61bfc883806b006200d41a587610eda0d848368dcb1ada37647bc813d03ce11b4439402f8042000c00d802319ea00e400386a9052600bc853835d019a01b4023807f97b60c244d886b302423caa036c2911b95011e4ee808303f63364663804319e500be02f800319ea05bc010801b004600e400382e302be41ac381875d061a011c354829300be) (ReplayFast.packedGroup 6 0x49c01380cb01161864015839d1d361bcc10c821311ba3a4c00f40238006008c01080b680771adc0018631007500b658580168047000c05b800300ae2c2c0768aef0c5e01a400680890d6e02d406880b1082e069c7d088f90232008c32c807f0d9d008e1018022804b09141a3876700d6005c01887ab018218c431681130bb1005e0358057004a022c05c80c3018a031c00b812d005a1672012c03d00ae009401680650062014c03380410d4601841cd839f00560be447d4041813a019c0298003000e049c2d98087038206fc74d8041015e24bc01592d9020a0dfc02e897f0105027634f86a1101e049a032c0cb025a04840184025807a015c5778065004a0484096812709d604ea032d343073e0e74350826c804b2bbc033805300ca3a6c497890500560e7c01285250c0d019603286e5013a423c096409d95de019c029809d01ee028c482802b078e0092051d2410de618344988bd8813b035451b81e12656001a032c2050f0d015e095805715de02740358053007a019c051808702421384045806524823a6c379815905e903c69a18b58814701ac09681270d8a4caa033c0670022049a04ec05701f50196197802b0d8a0092001c003013a00c2001c06b0005007e1b292d68007000c0328017003e028c0e081c3042603c401291a71c9200c2051c00300ca005c05180f1004a001c033835081e3000c032928b0061007e19a8e8904c2007c1cf8351054e019c093800701e207bc46e907911cd000e018806b055e1714001839d0116048402f83c50dc904fe3058528825b01ac096413d8bb602da09cc02f024a024a09bd09b059104d62a9838f0105036e1818321063a036a099c021005d00d601a8e391d02354a097c0870259001e2be8006825b15fc00341278b02001a080c19f000d03c624180068197162400340858b2a001a03fc593000d01e60d0800680d7066c00340678a6a001a030c537000d00a6102802880a3199c32b404387b20cc200dc031020200bc0958293000e010c21c801a809b13e40754035825619dc00680850102035c0fc8c01009a471c776401b8c660abc01a87491c920d64078801b00a20e140ff83bf121e0352028c3c100cd006e01a8e490c660d64035874906060034157801b248a01fc049802f0136025c3bb80a8803701e4181801b00d20abc31986a1227614cc24386270c8619cc3e48a95012d00d6028866d0c660e04035803480a3006c00680cb00a2165c5e580610912186a028c2af0d4217349758126806b04b4319866d07020abc88f8bcb091200d47f087dd0132100c48285f100a104b6319866d07020abc35085cd024f0e7c0d0824c806b18cc1c082af248a01fc01a411b82f2046c90791b481cf03ac0738127014a0d2409587632522039203cc07900860292095c6d900422bbc316803c8243121c003405f825a18e47d5805f0242232c0184121801a017c1d18031025608fc15e802f01521d941568120825b0abc018412b8c721b8401e400180024e72034c00100d102060008080825300040c040838002020a093c00106dd036e00080da824700042dc41218002072a022c001008900260008008823f0004221411d8002140208dc0010309043e000810e822f000409941138002107a088c00123c1042e00089028203000445140ff80022f3a07ec00117b503be0008c2a81db000455c40eb80022cba074c0011861039e0008ba681cb000462440e3800230f2070c001148d037e0008a6a81bb000454040d98002282a06bc001162103460008ac8819b000457940bf80022b9a05dc001154d02de0008af4816b000443640ad80023362054c00117b9029e0008cf2814b0004625409f800232ba04dc00119b5025e0008c86812b000451a409380022a0a044c001152d02160008a2280e3000452a406d8002320a01dc00108ee45440344031800233c4003804315dd00be0008b7c804b21e400340118912001a000c0250c160d54017803104b200040088c810d7a001a018c031007500be012801105a6009408d807100222b2c0128609190a247c036863b005a0c240428f1b005d02161ae86b30fbe1f8c37c877b1ec63ee438d913f05de03a2036c07105e60092017c60b005d009601880250077004463c402581260224012803b09ea004401890d080770034049808502260224008803100763d1c109837f00da32f2044c071010a024c044812102321acc3f1877b002248ac04a8213136a22dc0034095810a025404440938aba024a04ac1190045024e018801119a1021603880310a960214044cedb00e1021621f8a5a80ff0c8c189892900cf067c1ce4039807249145e592bd00c32f2c1578050808f011c033403180c20584018822707a6017c00886330702024a030c08500c21acc3f1877b00fe0cec01883571f8502160088089010a3e3c623406180c200c2044c089012a00446404095806215cc049c06b000d02260428238810f1204003408584aa00c4003857308720b6a03bc077070e05440c34061a5d2018203fc01d0a960c2203ec80b049901d62bd8006806301d401885d3001a060c0fa4075813600c601892ef0062003442740318062003400883ec806300c4008807123c60a8a018c2db0062084c1bf8011002e001c036c19b0f02014c03640318022005c1e983a115de1acc3f1877b0062001c0cd812b0f02)) (q (ReplayFast.packedGroup 5 0x10f418180db00020a546be40018002042c01391b509f21f243e987b903f247d403840118c6600fa002c01f15dd000e018800500be467400182af227a44ec1a1802b002202f403e863906423f82008d13d0c9646745128315002248b2015c2af00b24262002c0031dea00f419d915f000a39240198107009e00aa019cef5000a48b4724828b1dea001491682af007a08ec724828d067618cc1c08033025203d4399827b238900ce77a80051c9200f419d915f0006043412b802a800b3bd401e833b055e08ec35886330702001404c83b900661ccc090869f00e900160018ef5007a0014021833b22be0abc11d86b10c660e0401d802b022a04340238c190d32471401c80a1077211ec31384df008a04a40ee807700c50116141827f0e9100e641b8379025100ae19d915f055e08ec7628633070212341118c190af2011a002c33b22be0abc11d86330702041c0648049005612340028c190d5e00e2021cef5007a0cec8af8633070201e415780030086001440589d08087000c19d82af0d620da43198039091a026414a8fe0807b010c01e92d900063bd41578633070201143a48fe1009600144058905005601e48af40458086000c01d8ef500d2003416a801b00f6024c04b8f930149010e01e80031dea0abc724922d00864b343fe81eb051a0a2c0848128807b000c77a853d055e0e74319838100220404157913d1022139431980511f9e021c7f04011855e0e6440880990022241201dc44d1de900b61a280bb021620ac1844029810e12e2013c0ef024a0382012c139012d008e01080a6800f008c0138007019a039406e80ad004a03f2013c027003e0372013c0e5019a069404880b30c16045c0dd4025834a0d14036804500dd008e00f80dd015a0394066808f01060e3c06980a6803f001c3178016802700f40bc400f8c12001e00b800d000e2bbc012800f002601ac74d80f10162007c03f82030b41007e35b91430259004e00180250026007c011806900d6009c920802f048a04746fa4025800e2bbc0168029001a01a4011803b01fa0094149403b800600a4003801f00d2008c01d80d701d60c1c08d403b848a01ac91491ec8053007c0038aef00761b741d88103005246744b7865904ba139c03f812109d900ee01d8041813e151c04b403b80d2008c01d8245068e001c0348023048a1dac0878800807b0134149403b800e00341f1402d8c5a005a00fc02d000f008400380a700b63bd2003c0170076000c3368641000601ac00b806700a6001c975839b073e0be430c8773025a049c84f80cb00c2464c46e802b026249e2003c06b00a6019c00b805b00061a8c19a8343000e) (q (ReplayFast.packedGroup 4 0x2344b281b5031a07c42e2812f01561cf473e80850f39004600680310022004c11f8097000217b4068824500d217043a986010ebe047c71982951c89004e008800d001e01c404b83470ec600843ba90c501f10046006803106060c1c0688749089a0042006c00d02660f8a008c14b00d1003e00f8030801304ac006802f001e002409580971f46024a004c0090256025a004c609063601a2003c0870b82178c01484bf002e1a32002c0210b41000602a8021000a0004095800d000e022414980d7010205e400983070069001e00d8021000a00c40008007001203fc06f80bf060e024400a824500d202cc1478010802b04dc1a340098002001c00d8021000a04ac27c802701b202540048f8900d100261838031001208fc1a380cf0ece0a7437c801506c500260188a1d0c16180422485290012048c736402780023cb4000800700360084002802700d20914016802a800f00c4010812b000d00b604883071cc100ae0168068804f006c0488021000a0004018812b0166009c07e84f9027e3592013c0310042001400080b30036024409581f9000e355c6a384f9060e0a547de81591c71006e01080050002003407680eb01c6006c01380e6803703a409a80d28023354c0598030800300c422680210c66005c0068011003601a4906823f0e92) (ReplayFast.packedGroup 3 0x3000216841c7800b0082026a001c0010042000c01b8ef48007000404b809f0a9a020c27a8110800300040048023192d0006000830901520074010854701fd00060008003002600341a2800f000a1d0c68c8001004a02dc18380191af90016002800100220034018800f0c5e024c05b8fa3060e102c00a80070149004e0008011001e00341a280310026003c0068001068a01a4012813c800b00040068005002e01a412280b6802f003c018800d0022000411f83450027287420581391f4100160018001801e00040108072800300c400680050022003c0928fa30362102c09280010c62021c01484bf01e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29534 : (runProg 6 (evenMask 217) (s29534,get4 s29534 0) p29534).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5887 := (m.poolC false [10] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h84 h93 h94 h106 h107 h110 h116 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s29534 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R Z4929 u45 45),Z783,Z783⟩,⟨(R u65 Z1700 65),(R Z5682 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6402,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4275 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5054 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1905,(R (R (R Z5785 u53 53) u63 63) u106 106),Z1905,Z1905⟩,⟨Z2912,Z6724,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z392 1),(R Z4563 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5325 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R u61 Z5903 61),Z2052,Z2052⟩,⟨Z3355,(R Z6982 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z593,Z4745,Z593,Z593⟩,⟨Z1423,(R Z5446 u45 45),Z1423,Z1423⟩,⟨(R (R Z2346 u110 110) u125 125),Z6138,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3633,Z7660,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z804,Z4949,Z804,Z804⟩,⟨Z1744,(R (R Z5707 u63 63) u124 124),Z1744,Z1744⟩,⟨Z2764,Z6470,Z2764,Z2764⟩⟩,⟨⟨Z289,(R Z4307 u124 124),Z289,Z289⟩,⟨(R (R Z1047 u29 29) u53 53),(R Z5237 u106 106),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5805 u107 107) u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6759,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z456,(R (R Z4586 u63 63) u106 106),Z456,Z456⟩,⟨(R u84 Z1221 84),(R Z5362 u63 63),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2073,Z5974,Z2073,Z2073⟩,⟨Z3441,(R Z7129 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u93 Z644 93),Z4793,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5597 u63 63),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2453 u107 107),(R u61 Z6203 61),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3708,Z7769,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4110,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z869,Z5005,Z869,Z869⟩,⟨Z1791,(R Z5741 u124 124),Z1791,Z1791⟩,⟨Z2821,(R Z6538 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z322 71),(R Z4467 u63 63),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R Z5270 u106 106),Z1088,Z1088⟩,⟨(R Z1976 u110 110),(R (R Z5832 u45 45) u53 53),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3245,(R Z6839 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4635 u45 45) u53 53),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5380 u106 106) u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u44 Z2196 44),Z6038,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3501,Z7265,Z3501,Z3501⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4858 u63 63),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u93 Z1595 93),(R (R Z5624 u63 63) u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2538 121),(R u61 Z6271 61),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4227,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,(R (R Z5028 u63 63) u107 107),Z907,Z907⟩,⟨(R u44 Z1833 44),(R (R (R Z5764 u45 45) u53 53) u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2872,Z6606,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z339 7),(R Z4515 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z5291 u45 45) u63 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R (R Z5859 u53 53) u63 63),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3305 126),Z6895,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z547,(R Z4691 u63 63),Z547,Z547⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5397,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u44 Z2256 44),(R u61 Z6079 61),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3563,Z7461,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4875 u63 63) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1651,(R (R Z5663 u106 106) u107 107),Z1651,Z1651⟩,⟨(R u116 Z2602 116),Z6330,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4022,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z790,Z4934,Z790,Z790⟩,⟨Z1706,(R (R Z5686 u45 45) u63 63),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6414,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4280 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5197,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1914,(R (R Z5790 u45 45) u107 107),Z1914,Z1914⟩,⟨(R u116 Z2921 116),Z6734,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4568 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1202,(R Z5344 u45 45),Z1202,Z1202⟩,⟨Z2057,(R u61 Z5919 61),Z2057,Z2057⟩,⟨Z3373,(R Z6996 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z597 u108 108),(R Z4750 u63 63),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1431 84),(R (R Z5473 u45 45) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2429,Z6158,Z2429,Z2429⟩,⟨Z3651,Z7698,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4082 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z808,(R Z4958 u45 45),Z808,Z808⟩,⟨(R Z1759 u106 106),(R (R Z5713 u53 53) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2770 u125 125),(R Z6494 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z293,(R Z4330 u106 106),Z293,Z293⟩,⟨Z1053,(R Z5246 u63 63),Z1053,Z1053⟩,⟨Z1953,(R (R (R Z5813 u53 53) u63 63) u107 107),Z1953,Z1953⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6786,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z462,(R Z4598 u107 107),Z462,Z462⟩,⟨(R u84 Z1225 84),Z5366,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2077,(R Z5990 u28 28),Z2077,Z2077⟩,⟨Z3454,Z7155,Z3454,Z3454⟩⟩,⟨⟨Z657,(R Z4798 u63 63),Z657,Z657⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5608 u106 106) u107 107),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2463,Z6222,Z2463,Z2463⟩,⟨Z3729,Z7798,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4190,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R (R Z5012 u106 106) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1815 u107 107),(R Z5750 u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2853,(R Z6550 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z327 71),(R Z4481 u45 45),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5275 u106 106) u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R Z5836 u45 45) u63 63),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3255,(R Z6845 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z503,(R (R Z4644 u45 45) u124 124),Z503,Z503⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5384 u107 107),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2244 44),Z6046,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3521,Z7286,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R Z4862 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R (R Z5630 u45 45) u124 124),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6290,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3827⟩⟩,⟨⟨⟨Z163,(R Z4246 u124 124),Z163,Z163⟩,⟨Z917,(R Z5038 u53 53),Z917,Z917⟩,⟨(R u116 Z1856 116),(R Z5768 u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2876,Z6630,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z343 7),Z4531,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R Z5297 u63 63),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R (R Z5864 u53 53) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,Z6916,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z553 44),(R Z4711 u53 53),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1374,(R Z5402 u63 63),Z1374,Z1374⟩,⟨(R u44 Z2260 44),Z6098,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3569,Z7494,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z746 71),(R Z4885 u53 53),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u94 94),(R (R Z5668 u53 53) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6350,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z796,Z4939,Z796,Z796⟩,⟨Z1723,(R Z5692 u63 63),Z1723,Z1723⟩,⟨Z2746,Z6430,Z2746,Z2746⟩⟩,⟨⟨Z267,Z4288,Z267,Z267⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5201,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1922,(R (R (R Z5795 u45 45) u63 63) u107 107),Z1922,Z1922⟩,⟨(R u121 Z2949 121),Z6740,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4575 u53 53) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R Z5350 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2062,(R u61 Z5943 61),Z2062,Z2062⟩,⟨Z3385,Z7019,Z3385,Z3385⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4775 u107 107),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R Z1443 u124 124),Z5489,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2437,Z6178,Z2437,Z2437⟩,⟨Z3672,(R Z7734 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4088 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),(R (R Z5723 u107 107) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2806 126),Z6506,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z297,(R Z4434 u107 107),Z297,Z297⟩,⟨(R u93 Z1060 93),(R Z5257 u63 63),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1962,(R Z5817 u45 45),Z1962,Z1962⟩,⟨(R (R Z3069 u107 107) u124 124),Z6799,(R (R Z3069 u107 107) u124 124),(R (R Z3069 u107 107) u124 124)⟩⟩,⟨⟨Z477,(R (R Z4607 u53 53) u107 107),Z477,Z477⟩,⟨Z1232,(R Z5372 u63 63),Z1232,Z1232⟩,⟨Z2081,Z6002,Z2081,Z2081⟩,⟨Z3469,Z7199,Z3469,Z3469⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4835,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1583 93),(R Z5612 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2489,Z6242,Z2489,Z2489⟩,⟨Z3760,Z7824,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4211,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),(R (R Z5017 u53 53) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1819,(R (R Z5755 u106 106) u107 107),Z1819,Z1819⟩,⟨Z2860,Z6570,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z331 71),Z4486,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1109,(R (R Z5283 u107 107) u124 124),Z1109,Z1109⟩,⟨(R u7 Z1993 7),(R Z5842 u63 63),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3259 u125 125),Z6857,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z522,(R Z4659 u53 53),Z522,Z522⟩,⟨Z1322,(R (R Z5388 u107 107) u124 124),Z1322,Z1322⟩,⟨(R u44 Z2248 44),Z6058,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3531,Z7337,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4866 u106 106) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5637 u63 63),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2556,Z6306,Z2556,Z2556⟩,Z3831⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4251 u63 63),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z945 84),(R Z5043 u53 53),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R (R Z5773 u63 63) u106 106),Z1871,Z1871⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6650,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4548 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R (R Z5309 u53 53) u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2036,(R (R (R Z5871 u53 53) u63 63) u124 124),Z2036,Z2036⟩,⟨Z3325,Z6964,Z3325,Z3325⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4719 u53 53) u63 63),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1388,(R Z5410 u124 124),Z1388,Z1388⟩,⟨(R u44 Z2266 44),Z6114,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3613,Z7532,Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z4899 u53 53) u124 124),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5672 u45 45) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),Z6366,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z800,(R Z4944 u45 45),Z800,Z800⟩,⟨Z1731,(R (R Z5703 u53 53) u124 124),Z1731,Z1731⟩,⟨Z2755,(R Z6454 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z285,(R Z4300 u53 53),Z285,Z285⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5207 u63 63),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1928,(R (R Z5800 u107 107) u124 124),Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z6753,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R (R Z4582 u106 106) u124 124),Z440,Z440⟩,⟨(R u84 Z1215 84),(R Z5355 u45 45),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2069,(R u61 Z5959 61),Z2069,Z2069⟩,⟨Z3413,(R Z7072 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z632,(R Z4783 u63 63),Z632,Z632⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5506 u124 124),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),(R Z6194 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3679,(R Z7749 u28 28),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4099,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R Z4992 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5732,Z1787,Z1787⟩,⟨(R u126 Z2813 126),(R u61 Z6515 61),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4455 u53 53),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,(R Z5266 u124 124),Z1076,Z1076⟩,⟨(R Z1971 u110 110),(R Z5825 u45 45),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3204 126),Z6831,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z487,(R (R Z4616 u107 107) u124 124),Z487,Z487⟩,⟨(R u121 Z1271 121),(R Z5376 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6018,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3489,Z7222,Z3489,Z3489⟩⟩,⟨⟨Z680,(R Z4840 u107 107),Z680,Z680⟩,⟨(R u93 Z1590 93),(R (R Z5616 u63 63) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2502 u108 108) u110 110),(R u61 (R Z6255 u28 28) 61),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4216 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),(R Z5022 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1825,(R (R (R Z5759 u106 106) u107 107) u124 124),Z1825,Z1825⟩,⟨Z2865,Z6590,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z335 7),Z4502,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),(R Z5287 u45 45),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5850 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3292 126),Z6864,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4679 u53 53),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1339 u94 94),(R (R Z5393 u45 45) u53 53),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u44 Z2252 44),Z6066,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3546,Z7378,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R Z4870 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,(R (R Z5648 u53 53) u124 124),Z1640,Z1640⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6318,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z3859⟩⟩,⟨⟨⟨Z189,Z4266,Z189,Z189⟩,⟨Z969,(R Z5049 u124 124),Z969,Z969⟩,⟨Z1899,(R (R Z5778 u63 63) u106 106),Z1899,Z1899⟩,⟨(R u116 Z2905 116),Z6686,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4556 u106 106) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z5318 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R u61 Z5887 61),Z2044,Z2044⟩,⟨Z3335,Z6975,Z3335,Z3335⟩⟩,⟨⟨Z577,(R (R Z4731 u63 63) u124 124),Z577,Z577⟩,⟨Z1392,(R Z5415 u124 124),Z1392,Z1392⟩,⟨Z2339,(R u61 Z6127 61),Z2339,Z2339⟩,⟨Z3617,Z7605,Z3617,Z3617⟩⟩,⟨⟨Z774,Z4921,Z774,Z774⟩,⟨(R u65 Z1692 65),(R Z5677 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2649 116),Z6378,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4010 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z785,Z4930,Z785,Z785⟩,⟨(R u65 Z1701 65),(R (R Z5683 u45 45) u53 53),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6406,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4276 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5056 u63 63) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,(R (R Z5786 u106 106) u124 124),Z1908,Z1908⟩,⟨Z2913,Z6726,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z398 1),(R Z4564 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z5341,Z1182,Z1182⟩,⟨Z2053,(R u61 Z5907 61),Z2053,Z2053⟩,⟨Z3357,Z6985,Z3357,Z3357⟩⟩,⟨⟨(R Z594 u108 108),Z4746,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1425 84),(R (R Z5465 u45 45) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2347 u125 125),Z6142,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3642,Z7668,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4071,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z805,(R Z4950 u124 124),Z805,Z805⟩,⟨Z1750,(R (R Z5708 u106 106) u107 107),Z1750,Z1750⟩,⟨(R Z2766 u125 125),(R u61 Z6471 61),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z290,(R Z4308 u124 124),Z290,Z290⟩,⟨(R (R Z1048 u29 29) u53 53),(R Z5238 u107 107),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5806 u63 63) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6761,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z457,(R (R Z4587 u63 63) u106 106),Z457,Z457⟩,⟨Z1222,(R Z5363 u106 106),Z1222,Z1222⟩,⟨Z2074,Z5978,Z2074,Z2074⟩,⟨Z3445,(R Z7132 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z647,Z4794,Z647,Z647⟩,⟨Z1553,(R Z5598 u106 106),Z1553,Z1553⟩,⟨Z2454,Z6206,Z2454,Z2454⟩,⟨Z3710,Z7777,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4111,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z873,(R Z5008 u53 53),Z873,Z873⟩,⟨Z1794,(R Z5745 u124 124),Z1794,Z1794⟩,⟨Z2825,(R Z6542 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),Z4470,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5271 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,(R (R (R Z5833 u45 45) u53 53) u124 124),Z1977,Z1977⟩,⟨Z3246,(R Z6840 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R Z492 u106 106),(R Z4639 u45 45),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5381 u63 63) u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u44 Z2198 44),(R u61 Z6039 61),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3505,Z7272,Z3505,Z3505⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4859 u106 106) u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1597,(R Z5626 u45 45),Z1597,Z1597⟩,⟨(R u121 Z2541 121),Z6274,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,(R Z5030 u45 45),Z908,Z908⟩,⟨(R u44 Z1836 44),(R (R Z5765 u45 45) u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2873,Z6610,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z340 7),(R Z4516 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5292,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z5860 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3306 126),Z6906,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z548,(R Z4702 u124 124),Z548,Z548⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5399 u53 53),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u44 Z2257 44),Z6082,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3564,Z7463,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),(R Z4877 u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1652,(R (R Z5664 u45 45) u106 106),Z1652,Z1652⟩,⟨Z2611,(R u61 Z6331 61),Z2611,Z2611⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4026,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z791,(R Z4935 u124 124),Z791,Z791⟩,⟨Z1712,Z5687,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6418,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4281 u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5198 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,(R (R (R Z5792 u45 45) u53 53) u107 107),Z1919,Z1919⟩,⟨(R u116 Z2923 116),Z6735,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4571 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z5345,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2058,(R u61 Z5923 61),Z2058,Z2058⟩,⟨Z3375,Z7009,Z3375,Z3375⟩⟩,⟨⟨(R Z598 u108 108),Z4768,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1432,(R Z5476 u107 107),Z1432,Z1432⟩,⟨Z2430,Z6166,Z2430,Z2430⟩,⟨Z3661,Z7705,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4083 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z809,Z4959,Z809,Z809⟩,⟨(R Z1760 u106 106),(R (R Z5715 u106 106) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2771 u125 125),(R u61 (R Z6495 u28 28) 61),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z294,(R Z4430 u106 106),Z294,Z294⟩,⟨(R u93 Z1054 93),(R Z5248 u106 106),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1954,(R (R Z5814 u107 107) u124 124),Z1954,Z1954⟩,⟨(R u121 Z3055 121),Z6788,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z467,(R Z4602 u107 107),Z467,Z467⟩,⟨(R u84 Z1226 84),(R Z5369 u53 53),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2078,(R u61 (R Z5991 u28 28) 61),Z2078,Z2078⟩,⟨Z3455,Z7164,Z3455,Z3455⟩⟩,⟨⟨Z663,(R Z4828 u106 106),Z663,Z663⟩,⟨(R u93 Z1580 93),(R (R Z5609 u45 45) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u44 Z2472 44),Z6230,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3732,Z7800,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4191,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R Z5014 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1816 u107 107),(R (R Z5752 u63 63) u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2854,(R Z6558 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),(R Z4482 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z5276 u63 63) u106 106),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R (R (R Z5837 u45 45) u63 63) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3256,Z6849,Z3256,Z3256⟩⟩,⟨⟨Z514,(R (R Z4647 u45 45) u63 63),Z514,Z514⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5385 u107 107),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u44 Z2245 44),(R u61 Z6047 61),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3524,Z7304,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),(R Z4863 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5632,Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z6294,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3828⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4247 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R Z5040 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 Z1860 116),(R (R Z5770 u53 53) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2877,Z6634,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z344 7),(R Z4539 u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5302 u63 63),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5866 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,Z6926,Z3319,Z3319⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4714 u53 53) u124 124),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1379,(R Z5404 u53 53),Z1379,Z1379⟩,⟨(R u44 Z2261 44),Z6102,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3570,Z7505,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R Z4887 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u94 94),(R Z5669 u106 106),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6354,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4042 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z797,Z4941,Z797,Z797⟩,⟨Z1724,(R Z5694 u53 53),Z1724,Z1724⟩,⟨Z2748,Z6438,Z2748,Z2748⟩⟩,⟨⟨Z268,Z4291,Z268,Z268⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5202,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1923,(R Z5796 u107 107),Z1923,Z1923⟩,⟨(R u121 Z2951 121),Z6741,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4576 u53 53) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R Z5351 u63 63),Z1210,Z1210⟩,⟨Z2064,(R u61 Z5951 61),Z2064,Z2064⟩,⟨Z3386,Z7038,Z3386,Z3386⟩⟩,⟨⟨(R u93 Z628 93),(R Z4776 u45 45),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1485 93),(R Z5492 u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2441,Z6182,Z2441,Z2441⟩,⟨Z3674,(R Z7741 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4091 u45 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R Z4987 u53 53),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u106 106),(R Z5726 u45 45),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u126 Z2807 126),(R u61 Z6507 61),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z298,(R Z4439 u45 45),Z298,Z298⟩,⟨(R u93 Z1064 93),(R Z5258 u106 106),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1963,(R (R Z5819 u45 45) u53 53),Z1963,Z1963⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6810,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z478,(R Z4610 u107 107),Z478,Z478⟩,⟨(R u121 Z1265 121),(R (R Z5373 u106 106) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2082,(R u61 Z6003 61),Z2082,Z2082⟩,⟨Z3471,(R Z7205 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4836 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1586,(R (R Z5613 u53 53) u106 106),Z1586,Z1586⟩,⟨Z2490,Z6246,Z2490,Z2490⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4213 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,(R Z5018 u106 106),Z897,Z897⟩,⟨(R u44 Z1820 44),(R (R Z5756 u106 106) u107 107),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2862,Z6574,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z332 71),Z4490,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1112,(R (R Z5284 u63 63) u107 107),Z1112,Z1112⟩,⟨(R u7 Z1995 7),(R Z5845 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3260 u125 125),Z6858,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z525,(R Z4666 u124 124),Z525,Z525⟩,⟨Z1328,(R (R Z5389 u63 63) u107 107),Z1328,Z1328⟩,⟨(R u44 Z2249 44),(R u61 Z6059 61),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3533,Z7346,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4867 u63 63) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z5641 u124 124),Z1637,Z1637⟩,⟨Z2560,(R u61 Z6307 61),Z2560,Z2560⟩,Z3832⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4254,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z947 84),Z5044,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1893 u45 45),(R (R Z5775 u53 53) u106 106),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6654,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4553 u106 106) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R Z5310 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R (R Z5872 u63 63) u124 124),Z2038,Z2038⟩,⟨Z3326,Z6966,Z3326,Z3326⟩⟩,⟨⟨(R u44 Z564 44),(R Z4722 u124 124),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1389,(R Z5412 u53 53),Z1389,Z1389⟩,⟨(R u44 Z2267 44),Z6118,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3614,Z7547,Z3614,Z3614⟩⟩,⟨⟨Z768,(R Z4901 u124 124),Z768,Z768⟩,⟨(R u1 Z1666 1),(R Z5673 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),Z6370,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z801,Z4946,Z801,Z801⟩,⟨Z1734,(R (R Z5704 u53 53) u63 63),Z1734,Z1734⟩,⟨Z2757,Z6458,Z2757,Z2757⟩⟩,⟨⟨Z286,Z4302,Z286,Z286⟩,⟨(R u84 Z1017 84),(R Z5212 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,(R (R Z5801 u63 63) u107 107),Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z6754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z446,(R (R Z4583 u106 106) u124 124),Z446,Z446⟩,⟨Z1217,Z5356,Z1217,Z1217⟩,⟨Z2070,Z5962,Z2070,Z2070⟩,⟨Z3415,Z7077,Z3415,Z3415⟩⟩,⟨⟨(R u93 Z635 93),(R Z4789 u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5588 u106 106),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2450 u107 107),(R u61 (R Z6195 u28 28) 61),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3689,(R Z7751 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4106 u53 53),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z4993 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5734 u53 53),Z1788,Z1788⟩,⟨(R u126 Z2815 126),Z6522,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4458,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z5267 u63 63),Z1077,Z1077⟩,⟨(R Z1972 u110 110),(R (R Z5826 u45 45) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z6832,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4618 u63 63) u107 107),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5377 u106 106),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u44 Z2151 44),Z6026,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3491,Z7241,Z3491,Z3491⟩⟩,⟨⟨Z683,Z4842,Z683,Z683⟩,⟨(R u93 Z1591 93),(R (R Z5617 u45 45) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6262,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4218 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R Z5023 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u44 Z1827 44),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2866,Z6598,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z336 7),(R Z4506 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),(R (R Z5288 u45 45) u53 53),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),(R (R Z5852 u63 63) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3293 126),Z6866,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z544 u107 107),Z4683,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1340 u94 94),(R Z5394 u45 45),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u44 Z2253 44),Z6070,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3547,Z7383,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4872 u53 53) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,(R Z5650 u124 124),Z1641,Z1641⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6322,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3860⟩⟩,⟨⟨⟨Z194,Z4267,Z194,Z194⟩,⟨(R u84 Z997 84),(R Z5051 u53 53),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1900,(R (R Z5781 u106 106) u124 124),Z1900,Z1900⟩,⟨Z2908,Z6706,Z2908,Z2908⟩⟩,⟨⟨Z386,(R (R Z4558 u45 45) u106 106),Z386,Z386⟩,⟨(R u71 Z1171 71),(R Z5319 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2046,(R u61 Z5891 61),Z2046,Z2046⟩,⟨Z3351,Z6976,Z3351,Z3351⟩⟩,⟨⟨Z578,Z4734,Z578,Z578⟩,⟨Z1393,(R Z5416 u63 63),Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6130 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3619,Z7613,Z3619,Z3619⟩⟩,⟨⟨Z777,Z4922,Z777,Z777⟩,⟨(R u65 Z1694 65),(R (R Z5678 u107 107) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6382,Z2665,Z2665⟩,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4012 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,Z4931,Z787,Z787⟩,⟨(R u65 Z1703 65),(R Z5684 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6410 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4278 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5193,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1909,(R (R Z5787 u63 63) u106 106),Z1909,Z1909⟩,⟨(R u116 Z2916 116),Z6731,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4566 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,(R Z5342 u106 106),Z1191,Z1191⟩,⟨Z2054,(R u61 Z5911 61),Z2054,Z2054⟩,⟨Z3359,(R Z6993 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z595 u108 108),(R Z4747 u53 53),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1426,(R Z5466 u106 106),Z1426,Z1426⟩,⟨Z2401,Z6146,Z2401,Z2401⟩,⟨Z3645,Z7673,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z806,(R Z4951 u63 63),Z806,Z806⟩,⟨Z1751,(R (R Z5709 u45 45) u106 106),Z1751,Z1751⟩,⟨(R Z2767 u125 125),Z6482,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z291,(R Z4311 u63 63),Z291,Z291⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5239 u45 45),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5809 u107 107) u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6783 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z459,(R Z4594 u107 107),Z459,Z459⟩,⟨Z1223,(R Z5364 u107 107),Z1223,Z1223⟩,⟨Z2075,(R u61 Z5983 61),Z2075,Z2075⟩,⟨Z3446,(R Z7136 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4795 u53 53),Z652,Z652⟩,⟨Z1558,Z5601,Z1558,Z1558⟩,⟨(R u44 Z2459 44),Z6210,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3713,Z7779,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4114 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,Z5009,Z882,Z882⟩,⟨(R Z1813 u107 107),(R (R Z5748 u53 53) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2831,(R u61 (R Z6543 u28 28) 61),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z325 71),(R Z4474 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5273 u53 53) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R (R Z5834 u45 45) u53 53) u63 63),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3247,(R Z6841 u28 28),Z3247,Z3247⟩⟩,⟨⟨Z493,(R Z4640 u45 45),Z493,Z493⟩,⟨Z1288,(R (R Z5382 u45 45) u107 107),Z1288,Z1288⟩,⟨Z2207,Z6042,Z2207,Z2207⟩,⟨Z3506,Z7273,Z3506,Z3506⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4860 u45 45) u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1598,(R (R Z5628 u45 45) u53 53),Z1598,Z1598⟩,⟨(R u121 Z2542 121),(R u61 Z6275 61),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4239 u53 53),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,(R (R Z5032 u45 45) u53 53),Z909,Z909⟩,⟨(R u116 Z1847 116),(R (R (R Z5766 u45 45) u106 106) u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2874,Z6618,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z341 7),(R Z4523 u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5294 u53 53),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z5861 u63 63),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3315 u124 124),Z6910,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4703 u124 124),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1368,Z5400,Z1368,Z1368⟩,⟨(R u44 Z2258 44),(R u61 Z6083 61),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3566,Z7465,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4881 u45 45) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1653 u94 94),(R Z5665 u106 106),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2613,Z6338,Z2613,Z2613⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,(R Z4936 u63 63),Z794,Z794⟩,⟨Z1715,(R Z5689 u53 53),Z1715,Z1715⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6422,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z247,(R Z4283 u45 45),Z247,Z247⟩,⟨(R u84 Z1008 84),(R Z5199 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1920,(R (R Z5793 u45 45) u107 107),Z1920,Z1920⟩,⟨Z2924,Z6737,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4573 u53 53) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5346,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2059,(R u61 Z5927 61),Z2059,Z2059⟩,⟨Z3382,Z7016,Z3382,Z3382⟩⟩,⟨⟨Z599,Z4772,Z599,Z599⟩,⟨(R u84 Z1434 84),(R (R Z5477 u53 53) u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2431,Z6174,Z2431,Z2431⟩,⟨Z3663,Z7713,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4084 u106 106),Z35,Z35⟩,⟨Z810,(R Z4981 u106 106),Z810,Z810⟩,⟨Z1761,(R (R Z5716 u63 63) u106 106),Z1761,Z1761⟩,⟨(R u126 Z2800 126),Z6498,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z295,(R Z4431 u106 106),Z295,Z295⟩,⟨Z1056,(R Z5249 u107 107),Z1056,Z1056⟩,⟨Z1956,(R (R Z5815 u63 63) u107 107),Z1956,Z1956⟩,⟨(R u121 Z3057 121),Z6794,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z469,(R Z4603 u107 107),Z469,Z469⟩,⟨(R u84 Z1227 84),Z5370,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2079,Z5994,Z2079,Z2079⟩,⟨Z3456,(R Z7192 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z674 u46 46),(R Z4829 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1581 93),(R Z5610 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6234,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3750,Z7802,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R Z5015 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1817 u107 107),(R (R (R Z5753 u45 45) u106 106) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2855,(R u61 (R Z6559 u28 28) 61),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),(R Z4483 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R (R Z5277 u45 45) u107 107),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z5839 u53 53),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3257,Z6851,Z3257,Z3257⟩⟩,⟨⟨Z515,Z4651,Z515,Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5386 u53 53) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2246 44),Z6050,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3528,Z7313,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4864 u53 53) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5634 u53 53),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6298,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3829⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4248 u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),(R Z5041 u63 63),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1863 116),(R Z5771 u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2878,(R u61 Z6635 61),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),Z4542,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5305 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R (R Z5868 u63 63) u124 124),Z2024,Z2024⟩,⟨Z3321,Z6941,Z3321,Z3321⟩⟩,⟨⟨Z557,(R (R Z4716 u53 53) u124 124),Z557,Z557⟩,⟨Z1384,Z5405,Z1384,Z1384⟩,⟨(R u44 Z2262 44),Z6110,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3572,Z7515,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),(R Z4888 u63 63),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1658 u94 94),(R (R Z5670 u106 106) u124 124),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6358,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4046 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z798,(R Z4942 u106 106),Z798,Z798⟩,⟨Z1726,(R Z5696 u124 124),Z1726,Z1726⟩,⟨Z2749,Z6446,Z2749,Z2749⟩⟩,⟨⟨Z269,(R Z4298 u53 53),Z269,Z269⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5204 u53 53),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1924,(R (R Z5798 u53 53) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2952 121),Z6743,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4578 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,(R Z5353 u106 106),Z1212,Z1212⟩,⟨Z2067,Z5954,Z2067,Z2067⟩,⟨Z3388,(R Z7043 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z629,Z4777,Z629,Z629⟩,⟨(R u93 Z1487 93),Z5496,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2443,Z6186,Z2443,Z2443⟩,⟨Z3675,(R Z7742 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4097,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z4989 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R (R Z5728 u45 45) u53 53),Z1773,Z1773⟩,⟨(R u126 Z2809 126),Z6510,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4447,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1067 93),(R Z5260 u45 45),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1966,(R (R Z5822 u45 45) u63 63),Z1966,Z1966⟩,⟨(R u126 Z3200 126),Z6811,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z480,(R (R Z4614 u107 107) u124 124),Z480,Z480⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5374 u45 45) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2126 121),Z6006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3472,Z7208,Z3472,Z3472⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4837 u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1588,(R Z5614 u106 106),Z1588,Z1588⟩,⟨Z2500,(R u61 Z6247 61),Z2500,Z2500⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R Z4214 u106 106),Z88,Z88⟩,⟨(R u84 Z901 84),(R (R Z5019 u106 106) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,(R (R (R Z5757 u53 53) u106 106) u107 107),Z1822,Z1822⟩,⟨Z2863,Z6578,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z333 71),Z4494,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R Z5285 u45 45),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R (R Z5848 u53 53) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3261 u125 125),Z6860,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z540,(R Z4667 u124 124),Z540,Z540⟩,⟨(R Z1336 u94 94),(R Z5390 u45 45),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u44 Z2250 44),(R Z6062 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3534,Z7347,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4868 u45 45) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,(R Z5642 u63 63),Z1638,Z1638⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z6310 u28 28),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4256,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z948 84),(R Z5045 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1896 u45 45) u53 53),(R Z5776 u106 106),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6662,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4554 u106 106) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R (R Z5312 u63 63) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R u61 Z5875 61),Z2041,Z2041⟩,⟨Z3327,Z6971,Z3327,Z3327⟩⟩,⟨⟨Z573,(R Z4724 u124 124),Z573,Z573⟩,⟨Z1390,(R (R Z5413 u53 53) u124 124),Z1390,Z1390⟩,⟨Z2332,Z6122,Z2332,Z2332⟩,⟨Z3615,Z7581,Z3615,Z3615⟩⟩,⟨⟨Z770,(R Z4902 u63 63),Z770,Z770⟩,⟨(R u1 Z1672 1),(R Z5674 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2646 116),(R u61 Z6371 61),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4059,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z802,Z4947,Z802,Z802⟩,⟨Z1735,(R Z5705 u124 124),Z1735,Z1735⟩,⟨Z2758,Z6462,Z2758,Z2758⟩⟩,⟨⟨Z287,Z4303,Z287,Z287⟩,⟨Z1023,(R Z5214 u45 45),Z1023,Z1023⟩,⟨Z1937,(R (R Z5803 u53 53) u107 107),Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z6756,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z452,(R (R Z4584 u106 106) u124 124),Z452,Z452⟩,⟨(R u84 Z1219 84),(R Z5359 u53 53),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2071,Z5966,Z2071,Z2071⟩,⟨Z3422,Z7079,Z3422,Z3422⟩⟩,⟨⟨(R u93 Z637 93),(R Z4790 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5589 u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2451,Z6198,Z2451,Z2451⟩,⟨Z3691,(R Z7754 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4107 u53 53),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z859,(R Z5000 u124 124),Z859,Z859⟩,⟨Z1789,(R Z5736 u124 124),Z1789,Z1789⟩,⟨(R u126 Z2816 126),Z6530,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4462 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R (R Z5268 u106 106) u107 107),Z1079,Z1079⟩,⟨(R Z1974 u110 110),(R (R Z5827 u45 45) u63 63),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3242,Z6834,Z3242,Z3242⟩⟩,⟨⟨(R Z489 u106 106),(R Z4625 u45 45),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u121 Z1276 121),(R (R Z5378 u53 53) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R u61 Z6031 61),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3498,(R Z7250 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z689,(R Z4847 u124 124),Z689,Z689⟩,⟨(R u93 Z1592 93),(R Z5619 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2504 u110 110),Z6266,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4221 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),(R Z5024 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u44 Z1829 44),(R (R Z5761 u45 45) u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2868,Z6602,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z337 7),(R Z4510 u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),(R Z5289 u45 45),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5855 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3294 126),Z6875,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4686 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1341,(R (R Z5395 u45 45) u124 124),Z1341,Z1341⟩,⟨(R u44 Z2254 44),Z6074,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3550,Z7387,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R Z4873 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,(R (R Z5652 u63 63) u124 124),Z1649,Z1649⟩,⟨(R u116 Z2598 116),(R u61 Z6323 61),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4271,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5052 u53 53) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R (R Z5783 u53 53) u106 106),Z1902,Z1902⟩,⟨(R u116 Z2909 116),Z6713,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z387,(R (R Z4559 u45 45) u106 106),Z387,Z387⟩,⟨(R u71 Z1172 71),Z5320,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,(R u61 Z5895 61),Z2047,Z2047⟩,⟨Z3352,Z6977,Z3352,Z3352⟩⟩,⟨⟨Z583,Z4738,Z583,Z583⟩,⟨Z1421,(R (R Z5417 u63 63) u124 124),Z1421,Z1421⟩,⟨(R (R Z2344 u110 110) u125 125),(R u61 (R Z6131 u28 28) 61),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3620,Z7615,Z3620,Z3620⟩⟩,⟨⟨Z779,Z4926,Z779,Z779⟩,⟨(R u65 Z1695 65),(R (R Z5679 u63 63) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2693 116),Z6390,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4014 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,(R Z4933 u53 53),Z788,Z788⟩,⟨(R u65 Z1704 65),(R (R Z5685 u45 45) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2704 116),(R u61 (R Z6411 u28 28) 61),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4279 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5195,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1911,(R (R (R Z5788 u63 63) u106 106) u124 124),Z1911,Z1911⟩,⟨Z2920,Z6733,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z418 65),(R Z4567 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R Z5343 u107 107),Z1197,Z1197⟩,⟨Z2055,(R u61 (R Z5915 u28 28) 61),Z2055,Z2055⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z596 u108 108),(R Z4749 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1428 84),(R (R Z5469 u53 53) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2426 u63 63),Z6150,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3649,(R Z7692 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z807,(R Z4956 u106 106),Z807,Z807⟩,⟨Z1757,(R Z5710 u106 106),Z1757,Z1757⟩,⟨(R Z2769 u125 125),Z6490,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z292,(R Z4312 u63 63),Z292,Z292⟩,⟨(R u93 Z1051 93),(R Z5245 u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1951,(R (R (R Z5812 u53 53) u107 107) u124 124),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6785,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z461,(R Z4596 u107 107),Z461,Z461⟩,⟨Z1224,(R Z5365 u45 45),Z1224,Z1224⟩,⟨Z2076,Z5986,Z2076,Z2076⟩,⟨Z3452,Z7153,Z3452,Z3452⟩⟩,⟨⟨Z653,(R Z4797 u124 124),Z653,Z653⟩,⟨Z1559,(R Z5606 u124 124),Z1559,Z1559⟩,⟨(R u44 Z2461 44),Z6214,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3725,Z7797,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4116 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,(R Z5010 u124 124),Z884,Z884⟩,⟨Z1814,(R (R Z5749 u53 53) u63 63),Z1814,Z1814⟩,⟨Z2832,(R Z6546 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z326 71),(R Z4478 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5274 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R (R Z5835 u45 45) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3254,(R Z6843 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z500,(R (R Z4643 u45 45) u124 124),Z500,Z500⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5383 u107 107),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2243 44),(R u61 Z6043 61),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3517,Z7275,Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z4861 u106 106),Z705,Z705⟩,⟨Z1604,(R Z5629 u45 45),Z1604,Z1604⟩,⟨(R u121 Z2544 121),Z6282,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3823⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4243,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z915,Z5036,Z915,Z915⟩,⟨(R u116 Z1850 116),(R (R (R Z5767 u45 45) u63 63) u106 106),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2875,Z6626,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z342 7),Z4530,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5296 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R (R Z5862 u63 63) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,Z6912,Z3317,Z3317⟩⟩,⟨⟨Z551,(R Z4704 u124 124),Z551,Z551⟩,⟨Z1373,(R Z5401 u124 124),Z1373,Z1373⟩,⟨(R u44 Z2259 44),Z6090,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3568,(R Z7491 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),Z4883,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u94 94),(R Z5666 u106 106),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2632,Z6346,Z2632,Z2632⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4034 u53 53),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z795,Z4937,Z795,Z795⟩,⟨Z1718,(R Z5691 u124 124),Z1718,Z1718⟩,⟨(R (R u116 Z2713 116) u124 124),Z6426,(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩⟩,⟨⟨Z262,Z4287,Z262,Z262⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5200 u45 45),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1921,(R (R (R Z5794 u45 45) u107 107) u124 124),Z1921,Z1921⟩,⟨Z2928,(R Z6738 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4574 u53 53) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R Z5348 u53 53),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2061,(R u61 Z5935 61),Z2061,Z2061⟩,⟨Z3384,Z7017,Z3384,Z3384⟩⟩,⟨⟨(R Z621 u45 45),(R Z4774 u106 106),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1437 84),(R Z5482 u45 45),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2435,(R u61 Z6175 61),Z2435,Z2435⟩,⟨Z3665,Z7715,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4086 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R Z4982 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R Z5718 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2803 126),Z6502,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z296,(R Z4432 u106 106),Z296,Z296⟩,⟨(R u93 Z1058 93),(R Z5250 u45 45),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1957,(R (R (R Z5816 u63 63) u107 107) u124 124),Z1957,Z1957⟩,⟨(R u121 Z3059 121),Z6798,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z472,(R (R Z4606 u53 53) u107 107),Z472,Z472⟩,⟨Z1228,(R Z5371 u124 124),Z1228,Z1228⟩,⟨Z2080,Z5998,Z2080,Z2080⟩,⟨Z3458,Z7195,Z3458,Z3458⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4834 u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1582 93),(R Z5611 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2488,Z6238,Z2488,Z2488⟩,⟨Z3756,Z7809,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4206,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),(R Z5016 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,(R (R Z5754 u106 106) u107 107),Z1818,Z1818⟩,⟨Z2859,(R Z6566 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z330 71),(R Z4484 u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z5278 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z5841 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3258 u125 125),Z6856,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z518,(R Z4658 u53 53),Z518,Z518⟩,⟨Z1317,(R Z5387 u107 107),Z1317,Z1317⟩,⟨(R u44 Z2247 44),Z6054,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3530,Z7326,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z714 7),(R Z4865 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5636 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6302,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3830⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4250 u63 63),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z944 84),Z5042,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1866 u108 108),(R (R Z5772 u106 106) u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2888,Z6642,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z362 71),(R Z4546 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R (R Z5308 u53 53) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R (R Z5869 u53 53) u124 124),Z2030,Z2030⟩,⟨Z3323,Z6959,Z3323,Z3323⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4718 u53 53) u63 63),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1386,(R Z5407 u63 63),Z1386,Z1386⟩,⟨(R u44 Z2264 44),(R u61 Z6111 61),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3611,(R Z7522 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R Z4893 u63 63),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R (R Z5671 u63 63) u106 106),Z1659,Z1659⟩,⟨(R u116 Z2640 116),(R Z6362 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z799,(R Z4943 u107 107),Z799,Z799⟩,⟨Z1729,(R Z5700 u124 124),Z1729,Z1729⟩,⟨Z2752,Z6450,Z2752,Z2752⟩⟩,⟨⟨Z270,(R Z4299 u53 53),Z270,Z270⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5206 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1925,(R Z5799 u107 107),Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z6747,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,(R Z4579 u106 106),Z436,Z436⟩,⟨(R u84 Z1213 84),(R Z5354 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2068,Z5958,Z2068,Z2068⟩,⟨Z3390,Z7046,Z3390,Z3390⟩⟩,⟨⟨(R u93 Z631 93),(R Z4782 u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1490 93),(R (R Z5504 u53 53) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2448 u107 107),Z6190,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3677,(R Z7743 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4098,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z4990 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R (R Z5730 u45 45) u124 124),Z1782,Z1782⟩,⟨(R u126 Z2812 126),Z6514,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4454 u53 53),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1072,Z5261,Z1072,Z1072⟩,⟨Z1969,(R (R Z5824 u45 45) u53 53),Z1969,Z1969⟩,⟨(R u126 Z3201 126),Z6824,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z483,(R (R Z4615 u107 107) u124 124),Z483,Z483⟩,⟨(R u121 Z1270 121),(R Z5375 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z6010,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3475,Z7220,Z3475,Z3475⟩⟩,⟨⟨Z679,(R Z4839 u106 106),Z679,Z679⟩,⟨Z1589,(R (R Z5615 u106 106) u124 124),Z1589,Z1589⟩,⟨(R (R Z2501 u108 108) u110 110),Z6250,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4215 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z5020 u63 63) u106 106),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u44 Z1823 44),(R (R Z5758 u106 106) u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2864,Z6582,Z2864,Z2864⟩⟩,⟨⟨Z334,(R Z4498 u53 53),Z334,Z334⟩,⟨(R Z1123 u94 94),(R Z5286 u45 45),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z5849 u53 53) u63 63),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3263 u125 125),Z6863,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4668 u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1337 u94 94),(R Z5391 u45 45),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u44 Z2251 44),(R u61 (R Z6063 u28 28) 61),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3545,Z7377,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R Z4869 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1639,(R Z5645 u124 124),Z1639,Z1639⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6314,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,Z3858⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4263,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z952 84),(R Z5046 u63 63),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1898,(R (R Z5777 u106 106) u124 124),Z1898,Z1898⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6678,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4555 u106 106) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),Z5314,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,(R u61 Z5883 61),Z2042,Z2042⟩,⟨Z3333,(R Z6972 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z575,(R (R Z4730 u63 63) u124 124),Z575,Z575⟩,⟨Z1391,(R (R Z5414 u53 53) u63 63),Z1391,Z1391⟩,⟨Z2336,Z6126,Z2336,Z2336⟩,⟨Z3616,(R Z7590 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z771,(R (R Z4903 u63 63) u124 124),Z771,Z771⟩,⟨(R u65 Z1689 65),(R (R Z5676 u53 53) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2647 116),Z6374,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4060,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z803,(R Z4948 u53 53),Z803,Z803⟩,⟨Z1739,(R Z5706 u63 63),Z1739,Z1739⟩,⟨Z2761,Z6466,Z2761,Z2761⟩⟩,⟨⟨Z288,(R Z4306 u124 124),Z288,Z288⟩,⟨(R Z1044 u29 29),(R Z5221 u63 63),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5804 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6757,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z453,(R (R Z4585 u63 63) u106 106),Z453,Z453⟩,⟨(R u84 Z1220 84),(R Z5361 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2072,Z5970,Z2072,Z2072⟩,⟨Z3428,(R Z7118 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u93 Z641 93),Z4792,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5590 u45 45),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2452 u107 107),Z6202,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3696,(R Z7762 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4108 u53 53),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R Z5002 u106 106),Z864,Z864⟩,⟨Z1790,(R Z5737 u63 63),Z1790,Z1790⟩,⟨(R u126 Z2818 126),(R Z6534 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4466 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R (R Z5269 u45 45) u106 106),Z1082,Z1082⟩,⟨(R Z1975 u110 110),(R (R Z5830 u45 45) u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3244,Z6836,Z3244,Z3244⟩⟩,⟨⟨(R Z490 u106 106),(R Z4627 u45 45),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1277 121),(R Z5379 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2194 44),Z6034,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3500,(R Z7254 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4849 u106 106),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u93 Z1594 93),(R (R Z5623 u107 107) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6270,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4223 u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),(R (R Z5027 u107 107) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1831,(R (R Z5762 u45 45) u106 106),Z1831,Z1831⟩,⟨Z2869,(R u61 Z6603 61),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z338 7),(R Z4514 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u94 94),(R (R Z5290 u45 45) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),(R (R Z5858 u53 53) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3304 126),Z6889,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z546,(R Z4688 u124 124),Z546,Z546⟩,⟨Z1358,(R (R Z5396 u45 45) u63 63),Z1358,Z1358⟩,⟨(R u44 Z2255 44),Z6078,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3551,(R Z7446 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4874 u107 107) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1650,(R Z5661 u124 124),Z1650,Z1650⟩,⟨(R u116 Z2599 116),Z6326,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4274 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5053 u53 53) u63 63),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1903,(R (R (R Z5784 u53 53) u106 106) u124 124),Z1903,Z1903⟩,⟨(R u116 Z2910 116),Z6723,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4562 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z5324,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2050,(R u61 Z5899 61),Z2050,Z2050⟩,⟨Z3353,Z6981,Z3353,Z3353⟩⟩,⟨⟨Z584,(R Z4742 u107 107),Z584,Z584⟩,⟨(R u84 Z1422 84),(R Z5433 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6134,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3632,Z7636,Z3632,Z3632⟩⟩,⟨⟨Z780,(R Z4927 u106 106),Z780,Z780⟩,⟨(R u65 Z1698 65),(R Z5680 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2695 116),Z6398,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29534 ok29534)
