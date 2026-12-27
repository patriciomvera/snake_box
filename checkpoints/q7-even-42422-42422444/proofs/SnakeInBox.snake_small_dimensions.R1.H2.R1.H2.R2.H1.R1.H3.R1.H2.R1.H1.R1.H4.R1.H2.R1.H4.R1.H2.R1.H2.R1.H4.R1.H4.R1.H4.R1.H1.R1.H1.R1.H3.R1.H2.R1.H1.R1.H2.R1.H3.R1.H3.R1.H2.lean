import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s33215 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116559775956999) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 9150539929242110165056) (lf 11476983971) (lf 11476983971)) (node (lf 11953868501719538221060) (lf 1130534359763107882) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13208400242012188368994)) (node (node (lf 106507) (lf 8265042148516679974936) (lf 106507) (lf 106507)) (node (lf 1044936280432214152) (lf 1867980) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 113813212455107) (lf 855785093397463048) (lf 113813212455107) (lf 113813212455107)) (lf 1859763)) (node (node (lf 10403094675) (lf 14362706006) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 1130500272620437512) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 828759099599880230) (lf 14430134419) (lf 14430134419)) (lf 3449251)) (node (node (lf 101715094446217) (lf 8486457137089800208438) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029098) (lf 134702523695130) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14832853197) (lf 3359031))) (node (node (node (lf 1204363) (lf 954873077803057159) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 963882483865796680) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311429) (lf 134703731900490) (lf 125907840311429) (lf 125907840311429)) (lf 1621361843598311496)) (node (node (lf 13758472325) (lf 8265105198911463276568) (lf 13758472325) (lf 13758472325)) (node (lf 95119232770189) (lf 15302557780) (lf 95119232770189) (lf 95119232770189)) (node (lf 990906280989769868) (lf 6124985642184786214924) (lf 990906280989769868) (lf 990906280989769868)) (lf 16712130791)) (node (node (lf 10182981044251920580612) (lf 102266661453876) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 1130484879725854732) (lf 1499191) (lf 1499191)) (node (lf 6376054807) (lf 999906881764573252) (lf 6376054807) (lf 6376054807)) (lf 3244303)) (node (node (lf 12550627475) (lf 15302311990) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244535) (lf 134703328296992) (lf 35738356244535) (lf 35738356244535)) (lf 105785658228184424664121374) (lf 3227973))) (node (node (node (lf 4630683653) (lf 16644137080) (lf 4630683653) (lf 4630683653)) (node (lf 11745419427) (lf 9150548940839411433544) (lf 11745419427) (lf 11745419427)) (node (lf 117661570236610) (lf 1103512763341062206) (lf 117661570236610) (lf 117661570236610)) (lf 69826438291535)) (node (node (lf 1433745) (lf 125354527146008) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 1008926171754922074) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 828753600833699860) (lf 16040714443) (lf 16040714443)) (lf 1153058410180968632)) (node (node (lf 84022336846697872777953286) (lf 1117018063994028084) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 1130534357749841932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8120885273) (lf 3195163)) (node (node (lf 1302559) (lf 7822320309438543102010) (lf 1302559) (lf 1302559)) (node (lf 864796144299327662) (lf 1130507971080994852) (lf 864796144299327662) (lf 864796144299327662)) (lf 6510338081) (lf 3277151))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 1117002667207360584) (lf 15637733513) (lf 15637733513)) (node (lf 14027399365) (lf 1103509466953613406) (lf 14027399365) (lf 14027399365)) (lf 7047094321)) (node (node (lf 5435957257) (lf 12886310976) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 936849887898239002) (lf 123709085524113) (lf 123709085524113)) (lf 1720444884563509310)) (node (node (lf 963870386419859607) (lf 8265006136212335362102) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 136902151184565) (lf 1103478675795738646) (lf 136902151184565) (lf 136902151184565)) (lf 1558295504352788506) (lf 3260711)) (node (node (lf 14966841503) (lf 15302344762) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231151800) (lf 1103489671985922086) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15369789603) (lf 3473785)))) (node (node (node (node (lf 155655) (lf 1409163) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 963875881829974080) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 1103489672657010736) (lf 117111478853827) (lf 117111478853827)) (lf 16577798375)) (node (node (lf 1155211) (lf 900803496814116888) (lf 1155211) (lf 1155211)) (node (lf 1342104577880973322) (lf 1671294) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 927853687049044106) (lf 1044936277747367944) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007269)) (node (node (lf 12013723795) (lf 15033794656) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1130507969201946632) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 936849888703545382) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 101165338640520) (lf 8265105215404137693238) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227823600260169882) (lf 1103509462390210586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1843421) (lf 3440955))) (node (node (node (lf 1597587) (lf 1671175) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 1117004871196672072) (lf 15369281669) (lf 15369281669)) (node (lf 8412634141899923931268) (lf 138003608961118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835915977)) (node (node (lf 139271) (lf 963853891597418520) (lf 139271) (lf 139271)) (node (lf 846773498580123788) (lf 1035944470984310868) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465227) (lf 7010429357724455305228) (lf 5436465227) (lf 5436465227)) (lf 16577781943)) (node (node (lf 12147925139) (lf 109963242962996) (lf 12147925139) (lf 12147925139)) (node (lf 11437512780695877238806) (lf 1130494775330652172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967038103) (lf 1044949475108126800) (lf 14967038103) (lf 14967038103)) (lf 3178773)) (node (node (lf 120409073868947) (lf 1035927978309894198) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148527) (lf 138002668584992) (lf 34638576148527) (lf 34638576148527)) (lf 123710025162959) (lf 3195211))) (node (node (node (lf 11074084997) (lf 11543969816) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 1026943873765343304) (lf 15503581351) (lf 15503581351)) (node (lf 126458200178882) (lf 1103509465208782916) (lf 126458200178882) (lf 126458200178882)) (lf 131407076245678)) (node (node (lf 1695883) (lf 900818893063913524) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 15302656096) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 1071957876316946452) (lf 1712209) (lf 1712209)) (lf 2056413)) (node (node (lf 84023517546408279781031942) (lf 918836590779252790) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 134702523645972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8120868937) (lf 3178785)) (node (node (lf 6375612447) (lf 13691732026) (lf 6375612447) (lf 6375612447)) (node (lf 860289795624386718) (lf 1103503965503078436) (lf 860289795624386718) (lf 860289795624386718)) (lf 123710025212113) (lf 3424615))) (node (node (node (lf 9740205138888510980100) (lf 8043618169236979400728) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 125358688534614) (lf 12416491657) (lf 12416491657)) (node (lf 14027399305) (lf 5460866824533992112136) (lf 14027399305) (lf 14027399305)) (lf 2056437)) (node (node (lf 9731940489) (lf 125357748748360) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 1103464381204840456) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 936839987327189024) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17248821441)) (node (node (lf 13745439023113) (lf 918844287360761910) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 1130507970141470742) (lf 16711688377) (lf 16711688377)) (lf 121510733373595) (lf 3244331)) (node (node (lf 10625612834976808763408) (lf 12483280954) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1597507) (lf 1130525563401519142) (lf 1597507) (lf 1597507)) (lf 128108474425541) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 12482723847) (lf 286739) (lf 286739)) (node (lf 160531180961796) (lf 1008911878103760960) (lf 160531180961796) (lf 160531180961796)) (node (lf 125908377182403) (lf 1130525564072607792) (lf 125908377182403) (lf 125908377182403)) (lf 16577847527)) (node (node (lf 1155085) (lf 13691453464) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 117661971955796) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082829) (lf 8560172030501967134728) (lf 114912724082829) (lf 114912724082829)) (lf 8523817079)) (node (node (lf 7748434236364146507923) (lf 1867948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 1103496267042521096) (lf 169328347856916) (lf 169328347856916)) (node (lf 121510330671253) (lf 8781587019075087368230) (lf 121510330671253) (lf 121510330671253)) (lf 3178765)) (node (node (lf 50031738707987) (lf 8265123229802647207990) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548475) (lf 137999715434528) (lf 1548475) (lf 1548475)) (lf 1826911) (lf 3375425))) (node (node (node (lf 872488965) (lf 125358553333771) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1026937276695478344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052547) (lf 138004682702958) (lf 14430052547) (lf 14430052547)) (lf 16712016101)) (node (node (lf 385035) (lf 1026943870544117784) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 1026943874704867414) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8191020978444014092300) (lf 7449731147) (lf 7449731147)) (lf 206716307161192)) (node (node (lf 14295441557) (lf 1026937275353301044) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091735) (lf 134702523580428) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167561) (lf 1071984267011932264) (lf 5839167561) (lf 5839167561)) (lf 3326229)) (node (node (lf 12684796045) (lf 918839889582620730) (lf 12684796045) (lf 12684796045)) (node (lf 106115691405495) (lf 138004279394336) (lf 106115691405495) (lf 106115691405495)) (lf 1008928926708973774) (lf 3244369))) (node (node (node (lf 13221601413) (lf 8264952076524132401176) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 1008916276150272072) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 1130525565817438282) (lf 44535120437257) (lf 44535120437257)) (lf 909393)) (node (node (lf 927837191354318986) (lf 963870387358842934) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040452267) (lf 15033417824) (lf 16040452267) (lf 16040452267)) (node (lf 6510223433) (lf 828753600967917590) (lf 6510223433) (lf 6510223433)) (lf 2105533)) (node (node (lf 118208171548823) (lf 8264979114614571089974) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 1103509461987557396) (lf 101717107974297) (lf 101717107974297)) (lf 6510157849) (lf 3326241)) (node (node (lf 4228112407) (lf 954865384040333370) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 1130534359360454692) (lf 175926223028256) (lf 175926223028256)) (lf 140752589668572) (lf 3482023))) (node (node (node (lf 10268778629) (lf 837753102030815256) (lf 10268778629) (lf 10268778629)) (node (lf 15637881009) (lf 1008926176989413466) (lf 15637881009) (lf 15637881009)) (node (lf 128106595131529) (lf 675614713043927048) (lf 128106595131529) (lf 128106595131529)) (lf 2056439)) (node (node (lf 14026940553) (lf 1671340) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 134699301470216) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 127555697704992) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 1677910025) (lf 9150485880549023481910) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1130525562327777302) (lf 1531963) (lf 1531963)) (lf 120410684874907) (lf 3178801)) (node (node (lf 1335331) (lf 7896107289032050409536) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1130500274902138922) (lf 14161584323) (lf 14161584323)) (lf 1099005867797004452) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 981890277923356679) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 125357211500608) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853765) (lf 1130534360165761072) (lf 117111478853765) (lf 117111478853765)) (lf 1908841)) (node (node (lf 11611021453) (lf 116558433779736) (lf 11611021453) (lf 11611021453)) (node (lf 837764100167843978) (lf 123159530176596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301325) (lf 5534689831825006821388) (lf 121510062301325) (lf 121510062301325)) (lf 8523800663)) (node (node (lf 29138736029701) (lf 16644407416) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857885867424759956) (lf 1130531058946473992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 936853188446388286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293453)) (node (node (lf 85232590957989897410068490) (lf 123157516910646) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058221) (lf 138000520839200) (lf 12685058221) (lf 12685058221)) (lf 69825364451415) (lf 3522881))) (node (node (node (lf 1409392645) (lf 1867787) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8043744296414825070664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909065) (lf 1130517868430622782) (lf 15503909065) (lf 15503909065)) (lf 1957999)) (node (node (lf 647215) (lf 1008889887871205400) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 15302574166) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 1044936278015803404) (lf 14966989007) (lf 14966989007)) (lf 1153058410315284712)) (node (node (lf 14295670933) (lf 119858847760436) (lf 14295670933) (lf 14295670933)) (node (lf 105015642841239) (lf 1103496267310956556) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967255) (lf 8191291225207982391364) (lf 8120967255) (lf 8120967255)) (lf 3277079)) (node (node (lf 120958896783508) (lf 8265006138411358617658) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115691372703) (lf 1130500274499485732) (lf 106115691372703) (lf 106115691372703)) (lf 1008928926440472734) (lf 3342681))) (node (node (node (lf 7231862348606289805445) (lf 7084369463003828371480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 126457259802696) (lf 11879637129) (lf 11879637129)) (node (lf 7047094345) (lf 1130525566220091472) (lf 7047094345) (lf 7047094345)) (lf 7449747505)) (node (node (lf 3288473613) (lf 1008908582655885370) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 126459139047526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573321) (lf 1071957876451164182) (lf 123709085573321) (lf 123709085573321)) (lf 1153058959936684220)) (node (node (lf 118209782210711) (lf 918839889314185270) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 137998775877654) (lf 12416639129) (lf 12416639129)) (lf 12691900407449786056728) (lf 3309861)) (node (node (lf 12819095707) (lf 119859250413626) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744825) (lf 134702523793446) (lf 141300197744825) (lf 141300197744825)) (lf 6913024067) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 864774699795087384) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936280432230564) (lf 15034056800) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12175256455500754599946) (lf 101164196823048) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2056419)) (node (node (lf 1543675923) (lf 14228488276) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 1103473177297993736) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 1044949469739221024) (lf 14295916739) (lf 14295916739)) (lf 3260675)) (node (node (lf 2214797321) (lf 13691699254) (lf 2214797321) (lf 2214797321)) (node (lf 1414162721943142426) (lf 1130493676758532122) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9224362949183415074970) (lf 3309873)) (node (node (lf 11208532131) (lf 13691781184) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 1130517867088445482) (lf 1859779) (lf 1859779)) (lf 1892455) (lf 900803497686532120))))) (node (node (node (node (node (lf 155653) (lf 116559776407636) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 954868682575216704) (lf 12013854883) (lf 12013854883)) (node (lf 1459205866317692932) (lf 134702523875376) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 108203214782563847118798886)) (node (node (lf 221195) (lf 1026930676404387864) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 136354744336504) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 882806691161735176) (lf 120410416455883) (lf 120410416455883)) (lf 1728691)) (node (node (lf 12013707411) (lf 117659287928918) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 134702523547656) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 855785095410728998) (lf 14698569923) (lf 14698569923)) (lf 3383707)) (node (node (lf 84122707067016) (lf 116560447045686) (lf 84122707067016) (lf 84122707067016)) (node (lf 9224227824150620029082) (lf 138001058578458) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1810651) (lf 3424567))) (node (node (node (lf 1335435) (lf 1008916274136809479) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 981896882375311432) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 138002266783818) (lf 125908377182341) (lf 125908377182341)) (lf 136904835916005)) (node (node (lf 112711552835717) (lf 1026938372985896984) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 1117018066141511764) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 6272559594774731063308) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712130775)) (node (node (lf 10268876947) (lf 105565196386356) (lf 10268876947) (lf 10268876947)) (node (lf 34638307581975) (lf 1130485979237498892) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038163) (lf 1044942878038360132) (lf 14967038163) (lf 14967038163)) (lf 3260687)) (node (node (lf 14698111123) (lf 1117018064128245814) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956091) (lf 138001863180320) (lf 69823350956091) (lf 69823350956091)) (lf 105785658228184424395685918) (lf 3260741))) (node (node (node (lf 4630814725) (lf 810742501127651352) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 963880279876485192) (lf 12282290339) (lf 12282290339)) (node (lf 126457663258818) (lf 1130534361105285182) (lf 126457663258818) (lf 126457663258818)) (lf 69826438291503)) (node (node (lf 1695889) (lf 126454038577176) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 15302606938) (lf 7449600047) (lf 7449600047)) (node (lf 1827023) (lf 882806691967041556) (lf 1827023) (lf 1827023)) (lf 2056411)) (node (node (lf 84023517438318590189256710) (lf 126455917625396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 1103472078591655956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510256201) (lf 3244315)) (node (node (lf 2214846491) (lf 8265042167208377647162) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299327646) (lf 1103489671851704356) (lf 864796144299327646) (lf 864796144299327646)) (lf 53332689952801) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 819738703521300504) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416589989) (lf 963886882180743252) (lf 12416589989) (lf 12416589989)) (node (lf 15638012101) (lf 1130534363252768862) (lf 15638012101) (lf 15638012101)) (lf 811059)) (node (node (lf 3288604689) (lf 1116998272247857216) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 16644030584) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322191048) (lf 8191210137324945391642) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1720444884026638398)) (node (node (lf 963870386419851410) (lf 1026926280371077174) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416622745) (lf 1130500273559961622) (lf 12416622745) (lf 12416622745)) (lf 12765570287405265141786) (lf 3309863)) (node (node (lf 999903581552459926) (lf 125356808847418) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 1130514568285077542) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15504007363) (lf 3539321)))) (node (node (node (node (lf 286727) (lf 136350985707640) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 8265123235300205346880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 1130514568956166192) (lf 125907571876035) (lf 125907571876035)) (lf 15638257831)) (node (node (lf 1269899) (lf 954875281389813784) (lf 1269899) (lf 1269899)) (node (lf 10994520702000933650442) (lf 8043744303011894837332) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 981897982156300426) (lf 1071957875511640072) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007253)) (node (node (lf 14161207443) (lf 1117015864433901664) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 1103489669972656136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933397) (lf 999900283486847014) (lf 5704933397) (lf 5704933397)) (lf 3260681)) (node (node (lf 101165338624136) (lf 1026938374999162934) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953559227) (lf 1130531060154433562) (lf 12953559227) (lf 12953559227)) (lf 14832804045) (lf 3244351))) (node (node (node (lf 1597603) (lf 1671179) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 7896161336625625464904) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 134705745166440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16712016103)) (node (node (lf 385041) (lf 8265123213309972791320) (lf 385041) (lf 385041)) (node (lf 846771849111306380) (lf 136353669906516) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 7231790286609372577804) (lf 6376005711) (lf 6376005711)) (lf 16577650871)) (node (node (lf 14295408787) (lf 9150485879449511854132) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 1130496974353940492) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650839) (lf 1071971072872398928) (lf 16577650839) (lf 16577650839)) (lf 3195157)) (node (node (lf 8043618172539877081226) (lf 136351656640566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 134705073340448) (lf 69823216705591) (lf 69823216705591)) (lf 123710025162911) (lf 3342667))) (node (node (node (lf 13221568645) (lf 1116987275789402136) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 8486511190180933402696) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1103512763743715396) (lf 1646665) (lf 1646665)) (lf 16040706222)) (node (node (lf 1433759) (lf 12081004596) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1117018066946818144) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 101165136347158) (lf 53331750412361) (lf 53331750412361)) (lf 2056381)) (node (node (lf 100615582834835) (lf 7822257256844736544822) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1103489670777962516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 5704851481) (lf 3211553)) (node (node (lf 2080595991) (lf 112162669314106) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1130525563267301412) (lf 1581121) (lf 1581121)) (lf 141302345490641) (lf 3457383))) (node (node (node (lf 9740205143286557491204) (lf 8264979098121896673304) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637880997) (lf 1035945575730430038) (lf 15637880997) (lf 15637880997)) (node (lf 15638012041) (lf 5534689829625983565832) (lf 15638012041) (lf 15638012041)) (lf 2007267)) (node (node (lf 11879456909) (lf 13423181896) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1130485978969063432) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 936845484885409824) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 141303889002688)) (node (node (lf 1677910037) (lf 7822320307239519846454) (lf 1677910037) (lf 1677910037)) (node (lf 136902151184537) (lf 1130514567211335702) (lf 136902151184537) (lf 136902151184537)) (lf 122610245066955) (lf 3260715)) (node (node (lf 10625756950164884619280) (lf 1116994970625966138) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033730115) (lf 1103509463195516966) (lf 5033730115) (lf 5033730115)) (lf 125909316706469) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 12483387450) (lf 548883) (lf 548883)) (node (lf 1315079680977813508) (lf 1035953271506518080) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 117111747322053) (lf 1103509463866605616) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015)) (node (node (lf 1206973497100812292) (lf 7896161310237346398232) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6862972516324592599178) (lf 9150548947436481200212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849541) (lf 8191291192222633558024) (lf 121509793849541) (lf 121509793849541)) (lf 8121147495)) (node (node (lf 1220629) (lf 136354744074360) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 1130517864806744072) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364932) (lf 936849889374634032) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195149)) (node (node (lf 10404224882845061103626) (lf 119858981978166) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559221) (lf 137999849668640) (lf 12953559221) (lf 12953559221)) (lf 53332690034775) (lf 3408193))) (node (node (node (lf 1409359877) (lf 14362435670) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 116561655005256) (lf 1368103) (lf 1368103)) (node (lf 15503794371) (lf 1130511271360757822) (lf 15503794371) (lf 15503794371)) (lf 15638241481)) (node (node (lf 385031) (lf 8486511163792654336024) (lf 385031) (lf 385031)) (node (lf 3288719399) (lf 123159664394326) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8559955859918876213260) (lf 7449862223) (lf 7449862223)) (lf 141303956299961)) (node (node (lf 117108257235077) (lf 116560312827956) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 1130507969470382092) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885333) (lf 8781532989073698357310) (lf 8120885333) (lf 8120885333)) (lf 3162391)) (node (node (lf 14832279693) (lf 7822284280641524072506) (lf 14832279693) (lf 14832279693)) (node (lf 106115691405487) (lf 138004682096672) (lf 106115691405487) (lf 106115691405487)) (lf 8265145767599913156766) (lf 3260753))) (node (node (node (lf 11074183301) (lf 1026919681287946264) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 1035953272043389000) (lf 11208532105) (lf 11208532105)) (node (lf 7047028805) (lf 1103509465611436106) (lf 7047028805) (lf 7047028805)) (lf 909361)) (node (node (lf 1187857) (lf 125356540788790) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 1117015861346893920) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 936849887629803542) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007261)) (node (node (lf 118209782161559) (lf 1026922981836144694) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526455) (lf 1130531059751780372) (lf 12953526455) (lf 12953526455)) (lf 8120967193) (lf 3178789)) (node (node (lf 6375596055) (lf 963872583295090746) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 1130496976098770982) (lf 106115691421881) (lf 106115691421881)) (lf 1153045214564942032) (lf 3359091))) (node (node (node (lf 110511187370117) (lf 8043645190834743672856) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637815433) (lf 14631403610) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035209) (lf 828744803935240200) (lf 128107132035209) (lf 128107132035209)) (lf 2023651)) (node (node (lf 14027202705) (lf 13691617406) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 137997836353544) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 130854232637472) (lf 6107619411) (lf 6107619411)) (lf 3219847)) (node (node (lf 18143619751945) (lf 954875283403079734) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 1103509462121775126) (lf 34638576050203) (lf 34638576050203)) (lf 9224371956933029675210) (lf 3211569)) (node (node (lf 2617548835) (lf 1026930679088742464) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 138001058709546) (lf 15235326147) (lf 15235326147)) (lf 9003056068993060733092) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 1008911876090232839) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 126456722931776) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 134702926594110) (lf 125907571875973) (lf 125907571875973)) (lf 8121032807)) (node (node (lf 13758505101) (lf 9150539907251877609496) (lf 13758505101) (lf 13758505101)) (node (lf 837765199679471754) (lf 9150593983432754987092) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793800333) (lf 5682263784414951669772) (lf 121509793800333) (lf 121509793800333)) (lf 8523800631)) (node (node (lf 46732801155093) (lf 1409150) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 1103512759717183496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 1044939579503476798) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326221)) (node (node (lf 10671579283) (lf 9150593966940080570422) (lf 10671579283) (lf 10671579283)) (node (lf 1548469) (lf 16443179040) (lf 1548469) (lf 1548469)) (lf 69825364451407) (lf 3547567))) (node (node (node (lf 2483134469) (lf 1867915) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 8265105225299742343240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430101699) (lf 1130525565012131902) (lf 14430101699) (lf 14430101699)) (lf 8523735143)) (node (node (lf 81605370723245044590002182) (lf 1035953268822163480) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 1117018066275729494) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 675621310113693716) (lf 16040730831) (lf 16040730831)) (lf 9445854497302812360888)) (node (node (lf 7822230218758660702340) (lf 123157382692916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 1130517865075179532) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272537) (lf 8560226106682844512324) (lf 6510272537) (lf 6510272537)) (lf 3293463)) (node (node (lf 120958896783500) (lf 1026926280639512634) (lf 120958896783500) (lf 120958896783500)) (node (lf 105015911309487) (lf 134702523777060) (lf 105015911309487) (lf 105015911309487)) (lf 1004422578034032798) (lf 3391835))) (node (node (node (lf 73735) (lf 7822239225953552613400) (lf 73735) (lf 73735)) (node (lf 15637815463) (lf 1035937873914544200) (lf 15637815463) (lf 15637815463)) (node (lf 5436416009) (lf 1103509466014089296) (lf 5436416009) (lf 5436416009)) (lf 860241)) (node (node (lf 5435957261) (lf 12483657786) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 16644866168) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 8781587010278994346006) (lf 123709085556937) (lf 123709085556937)) (lf 69826438225983)) (node (node (lf 819742003801809042) (lf 7822284278442500816950) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622839) (lf 1130493676490096662) (lf 16711622839) (lf 16711622839)) (lf 1794139) (lf 3162407)) (node (node (lf 14966579355) (lf 981886981804605498) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 138001058676774) (lf 141300197744817) (lf 141300197744817)) (lf 6913024035) (lf 3408249))) (node (node (node (lf 13490069641) (lf 918844285347495960) (lf 13490069641) (lf 13490069641)) (node (lf 1044931881714614408) (lf 1117015866581385312) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1486230763019452426) (lf 855758700152094728) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2056403)) (node (node (lf 1812111379) (lf 1117009267364134996) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 1130494775062216712) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 1044957166320730144) (lf 14295916691) (lf 14295916691)) (lf 3285391)) (node (node (lf 84122774184073) (lf 112162400878646) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276699) (lf 1130494776270176282) (lf 105015911276699) (lf 105015911276699)) (lf 9224371956382669815962) (lf 3375413)) (node (node (lf 11476967587) (lf 112163071967296) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1130525563669954602) (lf 14161633475) (lf 14161633475)) (lf 57731273482279) (lf 1008889888743620632))))) (node (node (node (node (node (lf 286725) (lf 123156846174304) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 117660629778496) (lf 15235080355) (lf 15235080355)) (node (lf 11953868501719538221060) (lf 138001058758704) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15638257891)) (node (node (lf 352267) (lf 109961363914776) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 15436709990) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410282221763) (lf 936849886690279432) (lf 120410282221763) (lf 120410282221763)) (lf 9224480056518695862450)) (node (node (lf 14161191059) (lf 14631141466) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 138001058430984) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 882806693175001126) (lf 14698569875) (lf 14698569875)) (lf 3178761)) (node (node (lf 101165338640532) (lf 9150539923744552026166) (lf 101165338640532) (lf 101165338640532)) (node (lf 9224227824150619963546) (lf 1130507970409906202) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15101305045) (lf 3359035))) (node (node (node (lf 1597579) (lf 1008916277022687304) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 1035940077903855688) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167502018) (lf 134704134553680) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108608659657)) (node (node (lf 13758734477) (lf 117657945423896) (lf 13758734477) (lf 13758734477)) (node (lf 846773498580123812) (lf 125358553677908) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989720716) (lf 6493920523659648335884) (lf 990906280989720716) (lf 990906280989720716)) (lf 16712130743)) (node (node (lf 99516071190675) (lf 7822320306140008218676) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 137998104789004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134423) (lf 1071964475802632260) (lf 14430134423) (lf 14430134423)) (lf 3293455)) (node (node (lf 14698373275) (lf 125356540411958) (lf 14698373275) (lf 14698373275)) (node (lf 69823350956087) (lf 138002265882656) (lf 69823350956087) (lf 69823350956087)) (lf 105785658223678075989245982) (lf 3342661))) (node (node (node (lf 9463472261) (lf 900814493675225112) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 8265123239698251857992) (lf 15503515811) (lf 15503515811)) (node (lf 126458200129730) (lf 1103496271069052996) (lf 126458200129730) (lf 126458200129730)) (lf 16040902862)) (node (node (lf 1302667) (lf 136349643374616) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 14630764634) (lf 11879702699) (lf 11879702699)) (node (lf 1958095) (lf 936849887495585812) (lf 1958095) (lf 1958095)) (lf 2056379)) (node (node (lf 84023517546404981246148614) (lf 136351522422836) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 1103473178103300116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8120967253) (lf 3277083)) (node (node (lf 2214846487) (lf 981896881435787322) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299262110) (lf 1130514568150859812) (lf 864796144299262110) (lf 864796144299262110)) (lf 6510223393) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 7084387477402337886232) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 14228750420) (lf 11879620745) (lf 11879620745)) (node (lf 13490495625) (lf 1103512766159634536) (lf 13490495625) (lf 13490495625)) (lf 1666396739890462770)) (node (node (lf 5436088337) (lf 112163609215048) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 1103458883646619656) (lf 12953460911) (lf 12953460911)) (node (lf 8265082710607389065360) (lf 8781587012478017601562) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17249018081)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 134702523662358) (lf 16711622837) (lf 16711622837)) (lf 122610379350219) (lf 3162411)) (node (node (lf 35736342700049) (lf 126456320278586) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231119024) (lf 1103496269055787046) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15504007331) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 12214951990) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 981890280339488832) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 1103496269726875696) (lf 117111747289283) (lf 117111747289283)) (lf 16040911075)) (node (node (lf 1400971) (lf 963882480644571160) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 8265105231896812109908) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982089117834) (lf 7674728314962298044424) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007221)) (node (node (lf 12013756563) (lf 123156846067808) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 1103492968507588616) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 1044936279760633894) (lf 5704818709) (lf 5704818709)) (lf 3293449)) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 1130534358689366042) (lf 12685107381) (lf 12685107381)) (lf 1810645) (lf 3277119))) (node (node (node (lf 873787397950750852) (lf 1671307) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125905692565637) (lf 8043735289215570313288) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 138004280049768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257865)) (node (node (lf 647185) (lf 1026940572009185304) (lf 647185) (lf 647185)) (node (lf 846773498580074636) (lf 14228111444) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 7453151215494289850380) (lf 7449747535) (lf 7449747535)) (lf 1117028512710705334)) (node (node (lf 10268876933) (lf 13691682868) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957911) (lf 1103478675124649996) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 1044957171689521246) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227925)) (node (node (lf 10403094669) (lf 12214845494) (lf 10403094669) (lf 10403094669)) (node (lf 69823216672815) (lf 138003608223776) (lf 69823216672815) (lf 69823216672815)) (lf 122610245099727) (lf 3178833))) (node (node (node (lf 10000375941) (lf 918833290231054360) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652258) (lf 123158724870216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436416069) (lf 1130534361507938372) (lf 5436416069) (lf 5436416069)) (lf 131407076245678)) (node (node (lf 1695903) (lf 900819992575541302) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 125359358984288) (lf 11745452199) (lf 11745452199)) (node (lf 5436465225) (lf 855766396733489174) (lf 5436465225) (lf 5436465225)) (lf 2105589)) (node (node (lf 118207768879251) (lf 7896044233139708969014) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 1103496267847827476) (lf 106115288719541) (lf 106115288719541)) (lf 8120868889) (lf 3244321)) (node (node (lf 4228112411) (lf 8265096210403906191418) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 1103509463061299236) (lf 35738356162593) (lf 35738356162593)) (lf 1153045214564942032) (lf 3309929))) (node (node (node (lf 9740205143287027277830) (lf 1026922979822878744) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637717129) (lf 14362968150) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035269) (lf 666607513789169672) (lf 128107132035269) (lf 128107132035269)) (lf 2007251)) (node (node (lf 14026940557) (lf 1117002670294368328) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 1103466580228128776) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229187940496) (lf 104465953177632) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3162371)) (node (node (lf 18143619768329) (lf 8265042165009354391606) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622809) (lf 1103496267982045206) (lf 16711622809) (lf 16711622809)) (lf 122610245066907) (lf 3309867)) (node (node (lf 10625756967207516225552) (lf 918844288031850560) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1614019) (lf 1130531060959739942) (lf 1614019) (lf 1614019)) (lf 128108474179749) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 102263910547514) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 15302393920) (lf 11611185315) (lf 11611185315)) (node (lf 125907840344261) (lf 1130531061630828592) (lf 125907840344261) (lf 125907840344261)) (lf 16577781927)) (node (node (lf 1206973497100812292) (lf 8265096191712208519192) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 783720904639398026) (lf 9150566961834990714964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 8560226073697495678984) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447)) (node (node (lf 29138736029715) (lf 15302230142) (lf 29138736029715) (lf 29138736029715)) (node (lf 101716973625493) (lf 1130525561388253192) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 1044936280431722544) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244301)) (node (node (lf 10404368998033136959498) (lf 981884782781349942) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559213) (lf 138000118136864) (lf 12953559213) (lf 12953559213)) (lf 69825498701915) (lf 3440961))) (node (node (node (lf 2483101701) (lf 14630871130) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 9150539933640156676168) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430101705) (lf 1130514569895690302) (lf 14430101705) (lf 14430101705)) (lf 16712016073)) (node (node (lf 647175) (lf 123155503644696) (lf 647175) (lf 647175)) (node (lf 4228259887) (lf 9150593984532266614870) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 8781316788803793485836) (lf 14027448523) (lf 14027448523)) (lf 136905775456441)) (node (node (lf 12147925125) (lf 9150539922645040398388) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669479) (lf 1103489670241091596) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167513) (lf 8191291221909447508030) (lf 5839167513) (lf 5839167513)) (lf 3211543)) (node (node (lf 103364428988556) (lf 7896071256936496496698) (lf 103364428988556) (lf 103364428988556)) (node (lf 106115691405471) (lf 1130496975964553252) (lf 106115691405471) (lf 106115691405471)) (lf 1008928926708973726) (lf 3342673))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (node (lf 15637733541) (lf 15302459464) (lf 15637733541) (lf 15637733541)) (node (lf 4899512329) (lf 1130534361910591562) (lf 4899512329) (lf 4899512329)) (lf 7449944145)) (node (node (lf 1140957193) (lf 12215222326) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 15436906598) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 999900282413105174) (lf 114912858317001) (lf 114912858317001)) (lf 2007229)) (node (node (lf 118208171532435) (lf 102266795671606) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719513) (lf 1130534358286712852) (lf 106115288719513) (lf 106115288719513)) (lf 8120770585) (lf 3195173)) (node (node (lf 6375858207) (lf 8265123232001670463546) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 1103478676869480486) (lf 106115691421873) (lf 106115691421873)) (lf 140752589668560) (lf 3391859))) (node (node (node (lf 13490004101) (lf 1026926278357811224) (lf 13490004101) (lf 13490004101)) (node (lf 15637880969) (lf 119860458668122) (lf 15637880969) (lf 15637880969)) (node (lf 1044949476249731208) (lf 7010438362724686807048) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2023635)) (node (node (lf 936845489248239752) (lf 963886880033259604) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3959857203) (lf 1103472077786349576) (lf 3959857203) (lf 3959857203)) (node (lf 14430150867) (lf 936853181466918944) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 2214797333) (lf 981896881167351862) (lf 2214797333) (lf 2214797333)) (node (lf 1414164371814629418) (lf 1130534358420930582) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9224371956933029675162) (lf 3244337)) (node (node (lf 2885984291) (lf 109964048269376) (lf 2885984291) (lf 2885984291)) (node (lf 1663171) (lf 1130507971483648042) (lf 1663171) (lf 1663171)) (lf 1099004218327990436) (lf 94568201674776)))) (node (node (node (node (lf 1335429) (lf 12885426187) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 12885934144) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 138001461477438) (lf 125908377247941) (lf 125908377247941)) (lf 7047274569)) (node (node (lf 112711552868493) (lf 954846692342661144) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 1008922873220038740) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769924) (lf 666609712812425228) (lf 990906280989769924) (lf 990906280989769924)) (lf 7986798679)) (node (node (lf 46732801122309) (lf 8486322028001467220020) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857884217955877012) (lf 1130534357481406472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1071961177267748926) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 12550660251) (lf 1008906380545622070) (lf 12550660251) (lf 12550660251)) (node (lf 1548461) (lf 16845832224) (lf 1548461) (lf 1548461)) (lf 69825364451359) (lf 3178821))) (node (node (node (lf 4630618117) (lf 136354743648267) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 1026938376207122504) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503909059) (lf 1103509464806129726) (lf 15503909059) (lf 15503909059)) (lf 7449927759)) (node (node (lf 1187979) (lf 15302066200) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 125358687895638) (lf 7449468971) (lf 7449468971)) (node (lf 1695947) (lf 828744804740546580) (lf 1695947) (lf 1695947)) (lf 1153058410315284664)) (node (node (lf 1237015) (lf 9150593965840568942644) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1130525561656688652) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120885321) (lf 8560289163674697580624) (lf 8120885321) (lf 8120885321)) (lf 3326231)) (node (node (lf 990895282450497676) (lf 105565599039546) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911309471) (lf 138001058660388) (lf 105015911309471) (lf 105015911309471)) (lf 1843297) (lf 3162463))) (node (node (node (lf 188423) (lf 8264961083723387158552) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 136352864600136) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 1103512764549021776) (lf 57729796874249) (lf 57729796874249)) (lf 860209)) (node (node (lf 2214731785) (lf 900825490133680192) (lf 2214731785) (lf 2214731785)) (node (lf 4362477615) (lf 1867902) (lf 4362477615) (lf 4362477615)) (node (lf 114912724066449) (lf 8781695096670051434518) (lf 114912724066449) (lf 114912724066449)) (lf 1720444884563640414)) (node (node (lf 963857191877664914) (lf 7896071254737473241142) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 136901614297241) (lf 1130494776001740822) (lf 136901614297241) (lf 136901614297241)) (lf 52232909840411) (lf 3211559)) (node (node (lf 12819095703) (lf 1026943872825819194) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305118384) (lf 1103486373450989606) (lf 869299194305118384) (lf 869299194305118384)) (lf 15504023779) (lf 3424633))) (node (node (node (lf 13490135177) (lf 7822320290746845429784) (lf 13490135177) (lf 13490135177)) (node (lf 1044936279761125512) (lf 123158993551456) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1486237360290619402) (lf 1044909887320227848) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2056371)) (node (node (lf 1812127763) (lf 125358688272470) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 1130496974085505032) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 828753601907441700) (lf 14698602707) (lf 14698602707)) (lf 3293443)) (node (node (lf 101715094462613) (lf 8265096208204882935862) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 1130496975293464602) (lf 105015911211163) (lf 105015911211163)) (lf 15101305051) (lf 3391797)) (node (node (lf 12013838499) (lf 7896161332227578953792) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1103509463463952426) (lf 15235375299) (lf 15235375299)) (lf 61029942616103) (lf 10201686040))))) (node (node (node (node (node (lf 548869) (lf 1409035) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 9150548936441364922432) (lf 12013887651) (lf 12013887651)) (node (lf 1459212463588810756) (lf 1130507971886301232) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 16040927463)) (node (node (lf 614411) (lf 9150485864056349065240) (lf 614411) (lf 614411)) (node (lf 1342097980609806346) (lf 16644669560) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8043708269824413548682) (lf 999900281473581064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2040053)) (node (node (lf 10403111059) (lf 125359359361120) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1103486371437723656) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 909828290939273254) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211529)) (node (node (lf 828746454143238280) (lf 954863185017077814) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224218816401005428890) (lf 1130525562596212762) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15101305037) (lf 3391803))) (node (node (node (lf 1335443) (lf 119860458774618) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 13691846728) (lf 15369412773) (lf 15369412773)) (node (lf 7822338331541218279556) (lf 138002669437008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257893)) (node (node (lf 7527046280383705464964) (lf 9150548914451132366872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 126458065109076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 828743704692031500) (lf 1695823) (lf 1695823)) (lf 16577781975)) (node (node (lf 117108257235091) (lf 8265042163909842763828) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578646) (lf 1130493675819008012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716439) (lf 999913478834339920) (lf 16577716439) (lf 16577716439)) (lf 3326223)) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956079) (lf 134704133701664) (lf 69823350956079) (lf 69823350956079)) (lf 123710025195735) (lf 3162443))) (node (node (node (lf 10000343173) (lf 125355869536280) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 981894678385999944) (lf 12282355879) (lf 12282355879)) (node (lf 126458200178888) (lf 1103503967650562116) (lf 126458200178888) (lf 126458200178888)) (lf 16040902830)) (node (node (lf 1433739) (lf 10201579544) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1035953273654001760) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 999900282278887444) (lf 16040845519) (lf 16040845519)) (lf 2105595)) (node (node (lf 84023517546408279848181766) (lf 12080627764) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 1103478675661520916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510256153) (lf 3293467)) (node (node (lf 4228128799) (lf 1008918479200059450) (lf 4228128799) (lf 4228128799)) (node (lf 864796144030826654) (lf 1103496268921569316) (lf 864796144030826654) (lf 864796144030826654)) (lf 1585320401457250336) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 7822257240352062128152) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637815461) (lf 1008923977966157910) (lf 15637815461) (lf 15637815461)) (node (lf 15638077641) (lf 1130534363923857512) (lf 15638077641) (lf 15638077641)) (lf 2023669)) (node (node (lf 5436219409) (lf 954873083708735560) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 1130480481410842632) (lf 12953460909) (lf 12953460909)) (node (lf 941365585509941392) (lf 101166210138144) (lf 941365585509941392) (lf 941365585509941392)) (lf 17249018049)) (node (node (lf 18143619768341) (lf 9150449851752004452406) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526425) (lf 138001058545686) (lf 12953526425) (lf 12953526425)) (lf 122610379350171) (lf 3195179)) (node (node (lf 53330676293657) (lf 1035930177333149754) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620096901296) (lf 1130517866820010022) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1035953273856082082) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 981886982677020730) (lf 286731) (lf 286731)) (node (lf 1315079680977813508) (lf 1026943873228472384) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 125907840311491) (lf 1130517867491098672) (lf 125907840311491) (lf 125907840311491)) (lf 15504007335)) (node (node (lf 1663115) (lf 1008918476918358040) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 1026938377012428884) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 8191237149027105013768) (lf 114912724082885) (lf 114912724082885)) (lf 2023543)) (node (node (lf 14161240211) (lf 126459139424358) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 1130514566271811592) (lf 169328347856932) (lf 169328347856932)) (node (lf 117112149942421) (lf 1071957877524906022) (lf 117112149942421) (lf 117112149942421)) (lf 3326217)) (node (node (lf 50031738740763) (lf 963870384271835190) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 134701180551200) (lf 12685107373) (lf 12685107373)) (lf 1810637) (lf 3350935))) (node (node (node (lf 1089541) (lf 125358553333767) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 8265096218100487585864) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 134706147819630) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 136904835899593)) (node (node (lf 253963) (lf 981868290106933272) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 1117009264277127252) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 7674512144379207122956) (lf 6375989323) (lf 6375989323)) (lf 2039929)) (node (node (lf 12147957909) (lf 8265096207105371308084) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091751) (lf 1130500272888872972) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510272597) (lf 1071978769453793374) (lf 6510272597) (lf 6510272597)) (lf 3277077)) (node (node (lf 12684845205) (lf 1116992771602710582) (lf 12684845205) (lf 12684845205)) (node (lf 96114251522628260181950494) (lf 134705744511008) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 122610245099679) (lf 3211601))) (node (node (node (lf 11074117765) (lf 7822230218754297856024) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 9150593976835685220424) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874309) (lf 1130517869235929162) (lf 57729796874309) (lf 57729796874309)) (lf 131407076245678)) (node (node (lf 1695919) (lf 954863188104085558) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 1035951068054077536) (lf 12819226795) (lf 12819226795)) (node (lf 6510223439) (lf 1044917583901622294) (lf 6510223439) (lf 6510223439)) (lf 2105565)) (node (node (lf 100615985504407) (lf 8043618185729653817398) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 1130525562193559572) (lf 12416639157) (lf 12416639157)) (lf 8120967241) (lf 3277089)) (node (node (lf 6375596059) (lf 9150539925943575281722) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 1103512761596231716) (lf 175926223028272) (lf 175926223028272)) (lf 123709958095056) (lf 3285391))) (node (node (node (lf 9731907717) (lf 102264782405656) (lf 9731907717) (lf 9731907717)) (node (lf 12416589961) (lf 117661435412566) (lf 12416589961) (lf 12416589961)) (node (lf 114912455598217) (lf 828743704423596040) (lf 114912455598217) (lf 114912455598217)) (lf 2007219)) (node (node (lf 11879456905) (lf 15302492332) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 1130488177992351752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 114361557975072) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 2214797335) (lf 109963377180726) (lf 2214797335) (lf 2214797335)) (node (lf 9150449853405433594008) (lf 1130517865746268182) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 122610245001371) (lf 3326251)) (node (node (lf 87046201075363972919787536) (lf 7822320312737077985344) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 1130534359494672422) (lf 13624713411) (lf 13624713411)) (lf 1099005867797004484) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900825483422728199) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 1117018064799334464) (lf 12148056227) (lf 12148056227)) (node (lf 125908377215173) (lf 1103512762401538096) (lf 125908377215173) (lf 125908377215173)) (lf 9076870068535266394278)) (node (node (lf 147335631970314) (lf 1026937273474252824) (lf 147335631970314) (lf 147335631970314)) (node (lf 837765199746654346) (lf 1026943874570649684) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724033677) (lf 8781587002582412951560) (lf 114912724033677) (lf 114912724033677)) (lf 8523800679)) (node (node (lf 46732801122323) (lf 15436447846) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 1103509461182251016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 882809992917844030) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260685)) (node (node (lf 10404369013426501148682) (lf 1026943872557383734) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1581245) (lf 134701985955872) (lf 1581245) (lf 1581245)) (lf 69825498701911) (lf 3506497))) (node (node (node (lf 4630585349) (lf 119856096591962) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 954873080621727816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503843529) (lf 1103496270666399806) (lf 15503843529) (lf 15503843529)) (lf 1117020816129425608)) (node (node (lf 647199) (lf 9150593950447406153752) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 1035953272982913110) (lf 7449485359) (lf 7449485359)) (node (lf 1712335) (lf 828753600296828940) (lf 1712335) (lf 1712335)) (lf 141303956185273)) (node (node (lf 14295408773) (lf 117659824472116) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669463) (lf 1130514566540247052) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510272585) (lf 8781587032269226901566) (lf 6510272585) (lf 6510272585)) (lf 3227927)) (node (node (lf 120956615032972) (lf 8043645209526441345082) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115691372719) (lf 1103478676735262756) (lf 106115691372719) (lf 106115691372719)) (lf 1008928926708908190) (lf 3277145))) (node (node (node (lf 13221798021) (lf 6863008534118911098904) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 1117018065336205384) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 1103503968455868496) (lf 57729259970569) (lf 57729259970569)) (lf 7449944113)) (node (node (lf 2214731789) (lf 864793394579767354) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 1117019166726881382) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 1044936278686892054) (lf 123709085573325) (lf 123709085573325)) (lf 1810621)) (node (node (lf 118209782145171) (lf 9150422830154240180278) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184567) (lf 1130488178931875862) (lf 136902151184567) (lf 136902151184567)) (lf 12691792315561036808216) (lf 3227941)) (node (node (lf 10671579287) (lf 1026940574290886714) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 1130500274633703462) (lf 106115691389105) (lf 106115691389105)) (lf 140752589652176) (lf 3252619))) (node (node (node (lf 10268844169) (lf 105563317338136) (lf 10268844169) (lf 10268844169)) (node (lf 828759099600830600) (lf 125359359623264) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 8559964864919107715080) (lf 1663051) (lf 1663051)) (lf 2023603)) (node (node (lf 1204243) (lf 125358554054740) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 1130493675550572552) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 999903577189629984) (lf 14698586323) (lf 14698586323)) (lf 3252619)) (node (node (lf 1677893641) (lf 125358017265718) (lf 1677893641) (lf 1677893641)) (node (lf 1414164371814629402) (lf 137999044313114) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9224371956933029609626) (lf 3260721)) (node (node (lf 2886000675) (lf 1008918479602712640) (lf 2886000675) (lf 2886000675)) (node (lf 1728707) (lf 1130514568553513002) (lf 1728707) (lf 1728707)) (lf 1099005867796758692) (lf 864774695634010119)))) (node (node (node (node (lf 1597573) (lf 105561572507659) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 1116998269160849472) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 134703329247300) (lf 117111747289221) (lf 117111747289221)) (lf 8121032777)) (node (node (lf 11610988677) (lf 8043744270026546003992) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292621) (lf 1035953272848695380) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 6051198665889813790732) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986667575)) (node (node (lf 10182836929063844724740) (lf 100067638165556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424645268) (lf 1103463281961631756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986733143) (lf 936856486981271620) (lf 7986733143) (lf 7986733143)) (lf 3211535)) (node (node (lf 14698143899) (lf 1035953270835429430) (lf 14698143899) (lf 14698143899)) (node (lf 1564735) (lf 138001460477984) (lf 1564735) (lf 1564735)) (lf 105784551419033653416149022) (lf 3195205))) (node (node (node (lf 2483200005) (lf 15436177510) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 117661166649416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909071) (lf 1130531062570352702) (lf 15503909071) (lf 15503909071)) (lf 8523735119)) (node (node (lf 1302673) (lf 1117018062114979864) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 101165002129428) (lf 14966972619) (lf 14966972619)) (lf 1121531563521933496)) (node (node (lf 47832447000599) (lf 15302295604) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 1103509461450686476) (lf 135802505322647) (lf 135802505322647)) (lf 5839069209) (lf 3162395)) (node (node (lf 120958896734348) (lf 9150449853951027707962) (lf 120958896734348) (lf 120958896734348)) (node (lf 7084410014100092207262) (lf 1103486373316771876) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6510338129) (lf 3211615))) (node (node (node (lf 319495) (lf 1026920780799590424) (lf 319495) (lf 319495)) (node (lf 15637880999) (lf 13422805064) (lf 15637880999) (lf 15637880999)) (node (lf 7047028745) (lf 1130534362313244752) (lf 7047028745) (lf 7047028745)) (lf 663601)) (node (node (lf 3288473609) (lf 1008911881190768704) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381430800) (lf 136354743697528) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556881) (lf 828753601236353050) (lf 123709085556881) (lf 123709085556881)) (lf 1720444884563640382)) (node (node (lf 963870386017198226) (lf 8043645207327418089526) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526453) (lf 1130496975025029142) (lf 12953526453) (lf 12953526453)) (lf 1558297154224275482) (lf 3227943)) (node (node (lf 14966579351) (lf 1008908579568877626) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545776) (lf 1130507971215212582) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15369789635) (lf 3449251))) (node (node (node (lf 900803498022609028) (lf 7896107267041817853976) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1044936280432230536) (lf 126459139686502) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12175256455500754599946) (lf 828753600028393480) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1859795)) (node (node (lf 10134659219) (lf 1035945573582946390) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1103478674856214536) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 828755801064947750) (lf 14430134467) (lf 14430134467)) (lf 3318163)) (node (node (lf 101715094462601) (lf 1026937275487518774) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816351084699) (lf 1130500273828397082) (lf 102816351084699) (lf 102816351084699)) (lf 14832853205) (lf 3424565)) (node (node (lf 15235063971) (lf 116561118134336) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1130531061228175402) (lf 1613893) (lf 1613893)) (lf 61029808365607) (lf 13691617419))))))
set_option maxRecDepth 524288 in
private def p33215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d041e182a30d961b1c3628e078792382c1e24b41968203147264b4196820f0c7238bb301ae02043658e4918020aac72681e103ba07646318b75171a381c0b68e4e9c0f01746fa8e071c6202ec15c824f17dd39361e18e4705921b147264e4f84ca2c72726ce130789392e3f387409c932d041e18e471766035c70382c901021b14361829d05362f44013802b007638bc5c680930e221bbc39f8e49078a03340f081dd091a318c5ba8c5501fa15740ca4e498786384c723c6cb0d8a0aa4156808d059e390a720c3c30d961b1405e80bf01820f141758e41055239161568e4383f60a6a720c3c30d8a02fc06083c505d630641e58df1018602f436586c70d86027407680e90916317c5d983e7163a3154703832f00b6021c5f782b31bf138fe05d8e3d8e821f9c38f4e3b8dde38e63a481ea9c6303f402e8e309c6f37ec3a44e3587920b241f34e3381fa02ec718c71d0e3e1c8437786f30dee1d243a0873703d606542c981429c5f07646f34b55899a05940b9816d16aa2dd4716c0ff02b513360718e0700be07a43a4874d0dde1bdc38e875b0e1202ec11c806d00ca17e4266803718be35746264e2b80be08dc3ad86ef0e0a037c7038e2b02da000c0324e2b80be05b40a08e29846e389e39c87cf0ec138960a080651c471ccc710c7e50e09387e3a58e1d8fce1caa1e1c6c30786241270cc46900fd0f0e37d8c010786246a709c3d71861383636586c70792382e1a983e69bd712dc06846fb8d8a023470543c387860f2c6f58e131c1202147068c631c32033c15782d305922fbc60c805f0df5386604286c507920c84198833d17de017c0fb82b9046e1d7c37b87211c3238241768bb31c3a034425384b90176039462f4e1d8d961b2470dc089011606ea706c08507860f2c6f58e131c121b146fa8e0d07920c8419e8bef00be07dc15c82370ebe1bdc39080bb01a62ecc06b80e51682317c0448dff01a22e3425a855d18a9386636586c707cd38366fa86c3018e033c15782d3059237fc5f78c19171a017c6fe855d1bf203647068c549c2f124424543c3878637aa706c48b18be12445a04deb9c26382436286c316ea38346318e19078a033c16785bb1802147470b80f701fa37aa70ccb7500ba384c70483cb1c32033c15782c9059e306460080850df5386670986c51c3536060478d809c1b2dd402e8e131c121b1436185991be6021c2ae8b8d011606ac70680f71802385c1e58e191c370f241a98c309c33382406782af05921bec60c4e1780ba1b141e083c506420abc169814917de1cec0fb82371c2b1bfc3b14df38d8637ca709c6c303c207646318b8d1c2315746f94e0f8ec602ec37f872487871b141e183c09bff1b143618dfe9c1b1b14705c2cf052d38265d98e0783821b1436181c3038a2e345ba8e05811637fa701c1f7046d38061e18b749bff041c0d546fb8df62eca6fec2df01761dc46fdc7e50e3937e636180e705be1dc4377871d017612a46f946fb8d86038c16f87710eee1bbc37d871d0e9e02ec6fa8c630b6e37de2de81ec9beb1b0c2578df39b3631526f8c6c51bdf02fc06083c89bdb0f9c1e24deb9bce2e326f4c2271505379e36286c31bcb022c0d54de39aca16da6a3c6911a8d378633d867108861114261852c9bbf0cbc61843c3866230c21e0c3c301960f026eec6c505ae193c06683c49bb71a2c209858b0a2536d66da87849bb31a2c35e4dd7840608143424da9872e36a26eac6870c521ae26e9c153068d374604d84a49b9f1a443704dcd8622372e3ed877d8fd21df26e4c68d05f20c626e3c0cf0b71371635286870dce0d5c35e4dc39b0a00b2381c7030f2136f634384f51b79370634d86e09b7f079c1e84dbd827214526ddc7910f031fb43c04db98d1613d42c681310a2936de3f58db58fda1dea6d9c2f3062136c609f83269b5f043c08686848e031c043c183269b5b1b141c18385060e0a523bfc7df0efd36a62c78da89b57082416882949b53026c0dd4da7872e1b626d2c2cf052513b6166829489c7138c06184ec8bdf1a242f74da38706365c6d0c08d03f60b3c14a4d9f8a52148c0884d9d87ea359a6cdc08f097a0fd42464a838d1a0d7c1c9831694ff2a0c30d8a7e8d831b943604d998eb61f943b843878d8a0e3c1c34d978d8a0e1a6bfcd7f0d7d365626181df0a5216ca6c9c3950db1364622186a70881363e3e787389b1b12f46c5c4430c0a18243424d89871a0bec18b4d87819200b26c2c1fd03fe1a126c1c4bd0881360625f848c9aff1a8c2d84d7d8d721a8435184489af7131c0684d798b0e12826bbc6730cfe14b26bac6e70d8135ce35086be8f7b1f943de4d718b0e12926b7c6870d8135b625c84ea9ad71b144f44d69859619326b3c08f097a121a6b2c6c70d92175a2e5c5cb0b921b626b1c4b909d602fc2db4d61961e157458a4d5f8a5a1a9c6ae4d57811e0fbc6ab4d5d896e11842dac3ed088516c62da80cd0b61354e25b8d529ab712dc23484429ab303c4237807e9aaf123c25a84869aab12dc23484409aa711a4275421d845e08740164d518b1e0e7436c4d4f8b1e1b626a6c2010525166e341867506b2092c1a345638b36158c25886dc9a97184c69f4d49820a043c0dc44d989b213840684d478d621b7c3ec8d458fda1faa6a1c4f909f600b26a0c2f707420dd269fc201059a093253dc4d114f5) (ReplayFast.packedGroup 6 0x3dc07e8e869d1f039c05d4db5861e36d41bb4e8d8fda1e12745c3c506a60f22744cd9b16d53a1e7178b7a8de707dc3798e029d0b03341e44e8398463a063618d9a9cff038c06f8af29cfb286c73dc63b143939e6362836706b20f026e5cdcb0d612ec613a8657176139de0e281cb16ed39d64d6863b134d37366e686b09ce7366c5f147138fce1c4a054c3c30ca602a2738cded18b139be00a847e9cdb11a470b4e67810a017c0fb86f3182939963f387669c8339043af4e4780be30524f2c6c513c9385e36586c91c0e01fc0bd81b89c0f1b2c3648045008e06f237bc4b50ded37fe39080ba986307c414d4c1583ee08e25aac0e517311bce379875c8def02243618e16815302a437b8b01164f03745cc46f780160f0c6028bd70cf219c4334827504d2185c60a85f10bfa2b52054c0a901120f0c731800b17ae0b0402f86c5164e032c0e081dd03b22dfc04180bb0e421bdc3af8c0516aa30542fe823903e207dc14d8bf0964f02a4044800b17ae0f0c7328e0717e230c40678b271bfe391a593c1f70582017c3618e0d16fe399c11c8d9b18162c9c608855d1cd718ec5624e679c1a2dfc73182c100be1d7c37b87210176073c5938c109863002c5eb83c30152381c5f881f70112399473182c100be1b1433e8671078a0f241a9832118620d1c11b80d11c1a1d7c5bf86f70e4202ec0e784c31821381e36586c70d8a0b3c7034e658d8a020c0428b7f17e2379c16780270535391e73182c100be1b1405d87210dee1d7c7238321079230141678bf103ee08e42fe8c1516ab09ac13a8b549c8f017c36282371c0607c45f882cf053537fe0448dfe81530f0c731800b17ae0b0402f86c51c8e2cbc37d808117e202a47328e6b1cce02ec1e480c71bff2e640e181c516fe37fc5b14e6b83ee02041608e698e3e1bce3798767050d39967328b2e8153002c5eb8e470df62fc40fb8b2f0786398c160805f064208dc3af86f70e4202a4733c0810382399a054cbd71c8e1bec5f881f70582017c19082370ebe1bdc3908b2f0102398c0548e678176399606b8b989cc71b0c2588e4f9b36302a054c0a91c1a2dfc0e18b989c1b022c6ff4ded89862c9e36180b58a5216ea054cb63038a2e62005c6c505a6002c0e08e0d0789002e1e18e4f01520b4c36586c70d8a002c1f383c1078a0c8419e81e103b230140428b670cae37b41308c2c80170af40428e470df60b4c3628251065e09741e083c9079607840ee80b516aa002c5928b23164e395c5734b5597322ee45808e5716c5002e04280d9001502d636180b50962366c5aa4e4f8152391c37d8e4f0785397e032800302811dce3f387728dff023c25a80d0815302a412880a905a602245a083c30d961b1c36286ff038207840ee81d907ce0f04190825316ce397c6024e619ca602ea72fce5b1bd91de63bc80ba9cbb1f5c39b4e538e6e39063eb87209bdb2c1402e82b701be2e745c18e5302da03f43bcc7231b1e050237fc2d30d961b1c3628dec8ddf1bfc3bc400b856e0b7c6fe8771001601743778e4116bd396e041808516f902a616986cb0d8e1b1405483c507920cbc1f34e59896e309a5adc7e50e6502a6169808916820f0c0e081e103ba07647278085057a02a45dc8b5b16f22e445e580e3096638cc0b68bbd04ba2bda054c3c305a602245a08e4f057a02140ee81e1038202a45cc8b63182212cc72b8e59160138ce02e8e329cb309746024e5780ba00d406e816d1ca301946fdc0bb1bf61c12054c3c305a602245a08e4f03ea0af404281d903ba07840e080cd0d960a9436280a91ca20cbc1e083cb1cab0b7c3b886ef1c831d9414340a981121b0c05480e301ce39045d48e171749394e5b38c2900ba12cc05d4e5181121b0c32c8b67184e01747208e171845393e5f88bf304be392632b8bfe8e8b1f3c3a24e41857a021436184b1120a0a1c3b386f30e3e02ec0718b770aba2eb2618c6cb0d8e1b1405f8dec96ab0af40428c0b174a314407184b31bf92d063628e4087871b2c36283c3168202245aa8ddf05a630c41528e4184020a6a618cddf1c2630c2715c4610851384e36283d71c130cbc1e04ddf9c122d545e88bef03e6017c5a080891c820f0c3628ddf18320b2414f8c01010a0ae47158e1307920c8411b875f0fae1c8406884a70175384e1e18b41053e300415c808500be1b140f08c631bea02ec39086f70ebe380c1908e129c570f0c6ef8c1917661b1406e8b1d1c5607747248e139c260f02724c67d0ce209bc1a34e2b85921b1417383c49bbf2d545e88bef03e62d0404483c30d961b1416d82a5059e0a6c0138e2f171a020c7158ddf01c62eca715c2cf1682022472084a71bea03440f08c629bbf0acc02f86c5017637f439083cb0dee0f043af8321046d2d565a083c30d8a0a841518c01183202141588b55038207840ee8c6316ea2ecc6fa805d01c602ec39086f70ebe377c5f78dfd1c0638861e583210781377e5aa81c116820f0c1508c01010a0a8c60c82b103c2318c6fa81dd16ea01745d980e301761c74377877105be1b141e58ddf07811d6e710875a9c03072c0a04b5597662d547278b1c96ab2d041e182a1180239241698bef03ee0a8c60c82b1010a1b1470083c107962d52700cb4107860a8c60c82a1180207dc15883211c563802727c2691861366616f8d99046d39363f2875a9c93)) (q (ReplayFast.packedGroup 6 0x3c262598df49c83390411e4f078c962eca782c6c30d8a26541d1894e9e07366c5d2478d8f9e1e32780cb951dc22e4271bc0bb1c6e07ba77fc18d03553bf67758b229d131b0c2578e889df7024c5994ef9895e02ea77bcc0706462d8a77ace5d0e853bce5bc89bc9c871b145dc8bf1011a390a778cef117193b860fd8ee09de30dcc60047a18fae1e82777c1fb05513bb607f8e9e9dd70224362829f052d3ba6165864a9dcf1c7c05d4e3d86e602ec71e81929dcb2fc41b98c069c131b147044ee3811a35aa770c6c5011a0a7414c4edf9d3207a276ec05b01aa024c0338edb9d2e1c5276cc0fd02813b360ec82c907893aee04282849cfb379c08081be9cf30e8c1e74e67858a0a6a6b5c6c51ad5395e3f787878fd21e1a706c05b01ba07140f481411bbf39743a64ddd8f6a1e3c38d4d6b84020b3414d476d8eda005c5a0c7c30df926b63e7872290df21bc5ac817915d521be0b8816f15e5207636283d707811f7634886b08f771fbc381c7e90f7519063ef87dc848f0bd418841ab8d861b14381886f103a19047068247180e2da402e8b9f038a06ac06580cd03b630ec4d68bf505362d0401581fb17be12345e082b3186a021c2578e57183a2c2432582751886301632b8c3e935b26b43258c42935b12cc6b541ab9c1a091c5b48b9f038a0174603881d0d961b2436186c50356009c0148101037e26b45fa8c051d62310c6b584a70962123461a4d6b8562021407180bb0e3e307432b87e7187e1d9c12f828703ee2f7a602cc0717ea0ac40678c0505aa2f7c7678e66980b301c62182d91717307432b825f187d26b67068b69038a1b0c3628ebf05360a8405280cf055e0b445e0848b188630d404384b11cae307432b8b0904ea30fa3c2c29b17e9091e70686cb0d8e1e1450a881d0d9619f4338834b068a091c5a0825106a60a944d64785903a1b2c33e8671079626b45bc834b068a091c5a0878496f30f2c3628b8a8c8321bc3628b850c822de41e58b8b92ca3b646b54b798d8e1b2c381886f170a190450ac3e30de71b1450a46418c82032c3818b7f10de2e1415a867d0ce20c841238b7b06860d2c1a986f305a22e345bb83cd143a1b6c6f68b86935b1b1446d891b07462382379c05f16fa396c379464190de1c0c4d6864116f526b65c2881d0d961b1c3628b41135a2de446d891b074623841a983de96f31b2c5bc49ad970a1b2c4d68b79854a09445c14a1592ca26f24d6c6c5135a236a320c70310de1b2c363823307c6190240ec6cb011a022415488088c832ddc4378b7b00be1c0c5bf8b85056a1b140e383cd01c626f440e8a1d05be37f41d58775094e1f5c3af823d0c9619045c6486f8e06301475a8b7e8f0b094415247038cfa19c436287031d7a1e1437d8e0d1d86076474583c5068e0b9c12586471d76245a37dc7030d8a1bec1e083d717051bee3c287031d7a19a433886c710de0b9c1eb86fb16fa285412d824b0d762e2c48b861b123128565bd82b91cce17e431d86471bbd21be3818b771d7a19a433e86790ce21b141e281dd16ae21bc1a38e7904c609bc1388aef0be205b445e486f8d8a3af41e281e1170e07745ab81c1018a2ddc12782591bba2d045bc8aef07862df472d84b3057a395a3c2c7031d7a19a433e86790ce21b1448d82e707820f140ee8ecd1cfa0d1a381c86f0cd219f433c86710e062e1450a82e712ca1e141d18ecd068639f6127825b1cf93b36334867904c609c473ec5f115b91e164378703170a2854173896505c219f43388e7d04961e141a14e7d8c8e39f45c64a158e062e1443786690cfa19e4338891b07460eac47088d506a60d0c127825b0be22442381c86f0cfa19c47068ecd04ae0d2c381896505ce26b648d83ab11a925964b283a1075628724b2c9ad07462592381c6790cd23b3413182710be2383433e867104ae0d2c3c289a110de0b6c17b870306ed1e1633c866904c609c42f88ed714291c0e1e787030f093b5e17389109d9b3834437867d0ce20d1476682e712363b5c46a4ecd8cfa19c41a2886f1d9a259450e8ed787563072766c67d0ce20d144378c1d07460e844d6486f8cfa19c43628d6b11b60b9c17089bd10de3b6c7068ecd068a3b5a766c6c50cd219e47664edb8cd219e43628b831d9b098c13885f113c121be36283c503b22e0c5bb8ebd0d8a39e41378ea71d9a21ba76cc3a512a93b5e4aa83a518393b561f189bc9da70a2c3b487d70ebe3b4660a8ecf8bf21912766cb5702da2bba755c1dd068d301675e81d91d563a2c6024ecb8d32165c3704ec985ea0c3a763c4af1d033a0461a4ec5986a12c46214ebf81161b1475f4ec38d8a3af4760c1d907913afe14c8297004e032c6f34e0d83ae383275ec2d7059202a275dc63b07853aae0ec8e0d0cfa19c436282db01520b5c74583c91d560d1a75cc2d71b9f12ec32547eb8fda1fac6e7472b8e561f9c3834d619ac22bba75bc4c70c953ad616d80a91d670b5c758c4c50c953abe25d80d09d5b17e43234eab8496191a6eec6c50782092c6ee4ea9895e39ca753c6c503ba0cc41e44ea5820238ba751c0cd0c953a2e3628e8a9d3f077474f4ea185b602a274fc33102b536d617a8db49cef39dc5ab81c316b11d963f287649d3b1b0c6cd8bf69d371f5c3af4e998e9a3a5e3eb87089d2b05b40f44e938d8612c47394e9180ba02ec72981489d0f) (ReplayFast.packedGroup 6 0xf342ae8a0c96ef12cc0e0805b010602ec39187cf0f821c843eb875f0d8e1b2c0ee83e3142a08dc1908e7b0db62ddc5bd8ba50aba133273dc5f90966070406680cb018a1b1461a8bf50aba0a6c01584490a3a18ec2d24b778db62dec1e68b7709992dee04184b30d86283473d8b778aba302a40fc6c70d9608ec0ee83e309663bfc0e080cb018a1b145bd8b8516ee2dfc5be86db079a0a6c40f81f11cf539a636386cb0476077461883e309663bfc0e080851cd22dec5c28b7716fe07dc1e68e7a986330c40d54e8981761fa650a871d0bf21f9438287e8986312cc5ab823b03ba070406580c500b61b1404180bb0e3a1c8439187e50fae1f3c382875f0f8239a47418e8917262e7c5d28b951e021b6c2ae829b0dea16940138c3102ca1474190815e9d1312cc5ab81c100b6020c05d8e691d061c8c3e787c10e3a1f94388823b03ba032c77e86db1d1215745fb8eeb1e462cda77ec08301962fd47758f2316653a260e08e878b821682741c0cd0196031436186c508ee1234015829b1d3939a62598b570382016c04180bb0e3e1f9c3b3823b03ba020c7078bdf0f0a0a1a707c6c50db60dcc4f4495f8d861b144af8b9e96af08ec0ee87191dfe032c36186c501ba037c06a80e116ee2e7c5d68b99164a2ea477586f7172a257e5d283730aba276211dc71904763bfc0e080cb018a016c3628b5716ba2dc40418e831d12257c5af829b005638c45ba82c11c1e285406f80d51dfa2d8a707c0cd0ce219ec2fc852d08912856707823892bf08ec5ae82b90e322dc47448e831dfe2d5c04181c100b62d6406e8e6901751c6611d81df03c22da433e867106962de411d81df16ba3a0c77f8b57010607845b482bf16b2037433e86710696070406680cb00b61b0c38c82390bf228543278b6316ea366c5b584b101761c7438f87e50fce1c443b3895f16462d7a50acb690d961b1c16d8a149d07032c06286c503e207dc14d8b5e8e3308ec0ef81e116d219f4338834b0d961b1c50a81df04763bfc5ab808316ba07845b482bf0ec61f0c3af87d70ed21c644af8b5f165307dc591c3730515257e77f81df16ae020c5ac80dd01963bac7918b22903b1b0c2588f02847708ec40e8b2912be08ec5cf4e7b8582016c06f80bb0e421f5c3af8e7b047138c606680cb0c95257e11d8eff16ee257c06680cb173a0f5c7838e0d8c7202a25dec1e1173d1fa6221844b00d11f563f487d50cc9257e40e823b019a032c36283c10642257c1608f0696533bfc5bb8323057e257e09e81c100b601844378ed90e721f3c3b08c30903b08ec5c944cd8d861b1478283a1074a276a1d4c6c30d8a257c50683ab136d08ee78d83a9047613345948321103a2f6a594cf1b075208ec743877782da3832266c3a9019a032c32580a8847705b406e805b04761ddc594874d0e9e1f5c3e787090e6e1d7c391806502da070402d8003028614740b680dd019a032c02d806d0896133472182b9182a18f62fc8446899b001400080dd03820334065805b056602ec11c863d0c961332594c16d01ba07040f4477782da03740e08edf0de908ee11d832103c205b406e8eff0382016c40e8b83185203f43bb8bbd0dea1c143f287330a42050a3bbceff1706020c0b680dd0382016c7708bf31c620ae405d84af1d051bd602d8f2487533c6c0b68eff07521ddc37a8b848eef07041d4877702da037415f8e248eef0ea477f8f1b02da2dec37ac0fd1c190ea609e8eff03c63c6c37a8bdf1e562ca477f8b7b1e3605b406e81c10196016c0f48f270e9e0ea41b987cf17a61ddc77582df17ad3cae77f8b7b01063c6c0b680dd038207a43a787cf0e2e3c8a793c0fd01063cac0c946f59dfe05b406e81c1019a016c36586c706462e1460e8785010603f479881e907c61d343eb86f50e121cdc0a1851d1e4e019c00b844b07d21102793c03504c62f0278dc3cb1e363cc479347858196031436281f103ee1e12798ceff0d8a0c841e08323170a03f40b680dd0382033402d8f3303d61d343eb87090e6e3cc40a1844b0a3a11546198f3587da1102799c6cb0d923bfc0dd86c506420f041918b8501fa04f40f1816d0382016c36185bd0b6214740a187330fca1c14798844b0b7a033405f85c518721154272849718653cc60b68f2f81ba3cb602d806c9e571b0c3a187410fae1f9c39b874b02863ca60f5851d0b7a16c2793c3cb0d8a3c6c19083c102da037477f81c100b61b2c3648b7b17be020c07e83a1074a21c40dc819302621d0c3a089d10fae1f9c39b874b028614bc0f54f25806a0192791c03101253c860b680dd0566389278fc5f90c9d3c766008ee117a13c6e78d823b8d961b2477f81bb00b605b40e08f1d1db21ccc3f287050e721f3c3b0816d01ba070406680cb00b6389403282b305720b0400280351c8608ec77585f90c9e300278ec16d01ba3bfc0e080cb1c4a0acc15c8b7f1dd62df278dceff02da04f40e0805b0d862dec04180fd1db21cdc3eb8743032a39cc33e86710aba2fa40f0834b16f22f7a78cc0bb0e3a1f9438880929e2f016c7284f1585760ac46034f119e223c4e6cd8c509e23033406584b11cbe318a787c05b006e115c0334ea98d863aa2786c2c318013c2e06680cb1cbf184c3274c31819603143628e03046e30c45ca4e2580b6397c3e18763046e00440028e249cbf016c386873b1cbd))) (q (q (ReplayFast.packedGroup 6 0x257c041805b1da612ec77e82af05aa0b445f48b7d17f52cae02d8b2a9dfb373c769cba318a2020c02d8c5901c212a475880cf055e0b5416b82d117d230ec5fd81f7039a2caa756c3d718512e8e758855d12be020c3618d9b17453a9e06f80d5165d2e8e16882d5055e033c02d8bf717c62df60fb8ed296573b3c50a48d798162fdc1cf86cb0d8e1b140768ba507c60aa446b4a1d8d961b140468297053603440fd8b2a92bf063c0c88b7d12be2e8c16b8a1d18752e8e5b881e30d8a287461d83c9078a0c841e587771759257e4af8ba305ae3a0a5d1cba312be15745be819103c61b145c58c3505ae0f241e2832107961ddc5d24b7d831e2df450e8c3b05ae3a9c6144a1d81061b141b98bfb011a35ac1688a1d05362fa462881f1057e3ab46e78c589d5b016c07084a91d5a2852743c4c50c9d2df64af8e8305ae15745be8ba38982192a5becc3505ae2df25c8c2d70c952df67538c2292bf15740c780830d8a0dcc740808d1ad60b4414d81f1143a373c4af4b2b81da0ab250ec6c5011a0b4414d802b0d861304246495f80b6313c5f184c501c212ac15f864f0edb17e450a46f789760a2e168864a83c7078c0d5423b97f62cac5fc855d0dee2fda0f1c1e301be037411d8b990516384c5ce428b83c6037406a8b2501c22ea437b8ba504763b8c5ca86c5173e0a2c1b983eb1746125c4e4428b83c6037406a8b2501c22ea437b823b1dc62e5406f8b9901563bfc72d8b9f12be0dcc5d681df16b203f4145824f17210a2e02d803503ea1db414541e38356078c77f823b1dc6396c0e080cd0196016c36186c5143a07840ef8b7b1c62366c5be8e870e821f9c38f80bb1d8a3a261b989d89d0f06540cb80fd06e62da25bec0cb019a08ec0f08b7b1dfe3b8c72d81c100b638cc5be80ba970b2e1423f4a1d84763b8c7438e31019603345bd83c3057a28747098bf29d0f38c411d8a1d1d12078c77f8ee31cb6070402d80bb1d0e384c0ee8eff04763b8c72d81c100b602ec38f87e70f52078c3618d9b1dfa004c07e847f16d53bf65ce86c31b363bfc11d8ee31cb6070402d80bb0e421f5c39b871f0fce1ea438e87e50e0a078c5b38e1102da147477e847f18453bf6066805b07d2001c220844b00cd3a1e38f87e70f521d0472d81c10d86065c0ca80131d0e0dcc6cd847f18693a1e39187cf0f822fd45ca8bfb18021b6c74347278e4e02ea73dc37305112e2e5b8855d16d50a16631855d1be5078e11d81c1019a032c36181e303c2077c5bd82851862366c72f8ec506e63bc45c58e7a9de32dd42588b6a9717016c5c54c319dc6397c7194b7b96f60aec15e8e5f18852dee7718bf51cbe30c2142c1e31dfe08ec7718e5b0382016c05d871f0fce1d043b38b7d050a078c5be87210fae1cdc38e87e50e9207842c881c10d8606441b98b7b173d2df639087d70e6e1c743f2874903c208ec7718bf516fa2e5273dc81d176538ce74e84b1180138866188e7a83c73bfc11d8ee31cb6070402d86c51d023a2477881e31dfa0f0c15e80bb0e3a1c843f287d70e921cdc7198b711c422eb2719c23b1dc63a0477f8ef103c63bf41e182bd1d12396c0e086c30aba366c5d28b6b02da38ca77ecf0b04753bc611d8e891dc63a0477f8e5b0382016c0ee8e8306e60aec05d871f0fce1d043b38285832600441424e89819a032c361864b1e123c42741c6c31876366c2ae8c349d033a742ae8bfa9cf72fd415e8c4296f72dec0b68f291c2138860b681e91c423b62734c6db075d390e05d871d0fca1c140344e1180b605b40a14df584ae096c6164b7d9dfe08ec7718b7d0382016c0ef8b5f02da3b6479383a103d130c615d8f0c977b1b2c36481ba971705b47934b7f9d2e1ec250ec23b019a032c50e8b7f180e397c0054b7f943a03340658b7f1cc6192c60c4b7f84763b8c50e8bf105763bfc5bf83731cb6070402d80bb0e3e1f9c3b38288970b0aec1b980150515287606680cb0c9628745d9805b1dfe08ec50e800b1dc6207c5c58b84971b1b0c7894b8b9cb606ac5ca81c106e60a243b387e70e3e207405d4b859dc6396c0e08bbd170a2fd461d8ec701761c7c3f387670f523a042ae847f002a0a1a50ec23b019a032c325800b143a0f345c58c42943b08ec06680cb0c96002c36386cb07c63b8c40f8eff0d8a2e3450e8ef11379287677f823b1dc6396c0e0805b14392e3677f823b1dc6396c0e0805b188628766fe863f8c7e28725c3c16d1db12dee61d81df16d12d5e38e80ba91af0f341b988d6903f3c5415a8bf484770334065864b04751c661b989d4847708ec0ee87190f0b1e1416082c317bd1e165f782bf18851c665ab823b03ba1c6477f81c10196031402d86c50f0a2e345d98c4318c637d404180bb0e3a1f94382881f18020a6c0fd8bd102f21bd240fceff171a020c0e0805b1bea02ec38f87e70e821b0c1b98e11032d1e165ab823b03ba1c6477f86c30f0a2fa461d8b87103e2fec1b98b7b179712c47894b7b903e2fec0fb8eff170e020c0e0805b01762dde38f87e70ece0a2a40fceff170e020c0e080cd0196031402d86c30d8a0a6c01581f103f612345e58c51006a12c4744478596ae08ec0ee86cb0d861b1c61883e31cd2207c741878517262f7c5f18bd70db62dea3c2cb770d8e1b2c0ee83e30196031436186c503e207cc3c2829b1c861b6c5ca8bf716f7) (ReplayFast.packedGroup 6 0x1c7c3f387a9039a20540418efd1aca1b6c2df85a09e97016c05d871d0fca1c14034800514293bee40a808300b61b0c2538f4b1876073c6cd84c5186a1e1405d871d0e3e1f943f387110ece1ea423c8007002a3bec1438bf49df72ca477d4f4b80b613142538083039a1e1405d845b0d86366c38f87e70f5220545928f491e962b1636d8ac49e97129c40a80831ac93d2638f87e70e82073440a80831e8b3bf47a0c373032d359623f8c508b4b1b6c2d24b258e3a1f943828f068e33132436386c90ba6205436186c518c62ecc77e85c30e3128760098194902b078c40a8a1d1aca034c06e80df01aa03845cf8b99164a0b240448ba91c1b12e40684d65902a38346b28f4905a63adc0054d659c1a1b0c40a81e31e8216dc0c686cb0d9235940798f4d1e7938367a58f451ea238327aac74903dd3d4e07e8e109ea33d1440a81e31e82063436586c91bc60b247a7c0f301a23d3604481ba9e8b3d2c31c8a1d0d863d14762cd9b1d893d2e7a08a1d16fa2e447a4c815143a3d0436181e30b7616dc2de851d00c22e7c6f6886f03862da407e8e111e8f38ec3994f458f0a3d126f1c6c31bc53d1640a86c303c63d042dd851d143a020c02d8ded16d203f40e581711ca702ec72981429cef063436281c31cee2e7c19e83c89e871b0c246c08f0919279636289e49e83130c40a49e593ca18ec4f44a1d902a078c33e86710d8a0e7c50e80d301ba037c06a8b991e760dcc592808909863cf45c98ded06962d6479fc32312a93cf616380d09e772e545948b2496772cec5948bf8943b1b0c6cd8a1c9e7312b479bceeb1be53cae22884d29dab023c361848d07de122c1638c4301a203ac6b84a1d943a0dcc0e688150106078c02d86c31e56129c2dd851d1daa37b45b580fd02e2050c39b87d70e86064a76ac815143a3cac25383730576073404184b11daa3bac79387390f9e1dac1444ed58d8a078c253839f0cfa19c476a8ee916ea2fbc6f683230696255276ac39f03c61b2c33e86710d8e1b146f6834b16f23b52799c3cd137901b60368f319d3207ba795ca1d05760734041805b1e5302ec38f87e71e071d9c7814f278d86078c26185bb0a3a016c5ba8f1181fa3c42792c2c70c953c6e7388b6e9e17016c3b64b759bda2dd24afc1cd0106257a783c05b000e01a2781c3730576020c1444f018972131c62f4a1d8d86366c0e6881503c639ec7818a1d096238cc6f6808d1ad63bc47498323174a3c847838c0a943b3c0c16181cd102a020c0f1805b0d8602ec39087d70e6e28747718ded09863c6c5af4a1d9e0620547808f0b102a0734161808300b602ec39087d70e6e287478ec1e300b61b0c6f684c316ba3c6e2dd80fd0a3a3c460b88142943b0b0c02d80bb0e421f5c39b871d0fca1dc41cf81e30d8619f43388a1d019e16ec28e8ded06963c345bc82de9e1b016c77b8b6302e2051a50ec1e30d921b0c36384c30b6e28742eb4f0b811a20540f18f07858a3c1636486c30d8e130c2db80d101e6175a780c2c3010607340f186c317a637b42618f0116bd3c0e40a8e7b073e078c33e8671180202346b58bef1bda0d2c5ba8b7901fa0c8c3bb8bb29e0316ec07e83230a3a3a4277ec7210fae1d7c38e87e50e0a30040468d6b17de0e7c3c281e300b61b1478e82c503e61bd414d823702ca009c190832302b62dd273dc4c71cf63bae16a864a9cf7078c26381cd1cf63ab46f6828b17a62d7c0b88ed386463892756c2b5057e2f5a73dc4c71dd1257e07e83231d2120563618d9b102a257c06e8bac96530b14775495f902a31445948c3b12be20540548b3d83c61b141648ead07892ca64af881518c612c4041805b039a0b0c05d871f0fce1d9c5948ee31cf62fea594c95f102a318c2588083039a016c16180bb0e3e1f9c3b38be9167a2ca45fd4b3d902a257c63184b10106073402d82c301762cf43298c10967b1c743f28711102a020c1628eeb1e462cf2621c08f096a03cc0684ba396be2e5407e877696fb0f0c6214b23814a129240ac6c31b36157440a8f050aba2c8c5fb895f17452cde2de85a29647257c40a855d058a302c3298c5491af00dc22a8068902b3b4c4af855d18aa3c240e7808303c6016c3628b3717ee0af45be8815186a0f2419088d701761c7c39087e70fae1d9c39b875f1dfa2c8a46bc0dd174920565fb86c506e61b6c40a80d101e6235a5bec4b71da52cde4af855d18aa3c240e78083166e2df43f44b3781be03546058eeb166d3b4e4af855d1e023c0c5fb8ed31e0b3af461a4f03989e3154162865918153c062ae8c4f01c2257c62a8f09039e020c0f1805b0d8a3c043f48bf7057a02ec38f87210fce1f5c3b387370ebe2c8c5e28c3507920c8477ec33d17162e1c5d24bc598aa0dcc36d8c4f0d921b1c36285d3174a170c4ef4b23857a078c3628be3164630d41e483211df92c8e5f181f7057a020c59147e980b61b140468d6b05362f8c01581f103f60b045e280bb006a1fa2780c55d189e03844af8c551e12073c04181e300b61b145be8bf7057a02ec39087d70ebe3b4c74183c906423bf45f1832f18453bf602d8e029da715745d1ce0f18a92df6064895f0aba315478481cf0106078c02d86c51ad60a6c5f1802703e207ec1608bc5017600d438e87210fca1f5c382875f00ca08dc0b2832102b60f245c583231869257e3618d9b1746)) (q (ReplayFast.packedGroup 6 0x12a46f98f39172212b42548df31aca129c40a81e30d8619f433886c50c960b4474e8d9b1bda30d45f1834b16d61c461b98323129d11e63618e4e816b0cf423c80a90e22196423c80b51dc63884041805b102a1c4459281cd01761c7c3f387a90ece20d205ac83703c61b0c05a84790f0a020c02d80bb0e3a1f943828b2b08b601a2595c08300b602ec38f87e70e8220540018194906f1c4423c88371dc6388459281cd0106016c05d871f0fce1ea43b38ee308f220542618e41184e20d241bc4c3167a11e43888785106e2c9632c8b7c906f11e406780c90d8a20dc14d81f1164a19645f74b258106016c05d87210fae1d7c40a8dfd046e0c8426648378106016c05d871f0fce1ea43b38479102a196441acdf3170a3002388c33d08f22054041805b0d86301c60c8711039a366c161808d1ad6302c05d8bd70e421f5c39b8835158a20dc6084ac583c61b0c2dd85290a3a3c3241bc1cd0106016c16180bb0e461f3c3e0871f0fce1ea438e87e50e0a205436d85a109a22c9241ac33d102a1b0c2618ac5182111e675984790e331314775447983c61b0c2628479016b07340e580b488f320d4262808308f22f7c14582b3101e2fd223cc08300b620d415a80bb0e3e1f9c3d48741098a205436186450e320dcc0cc801300223c2c23c8e728e331314322864b05a21c64303845d17fd20d619e8083180e0734262828b1dd62fc45eb8ead101f07dc595471981062f4c7678f4a8e231b0c36283c39dca276219ec81503c61b0c3888ee3058e0cf425383c31862192c784880f16fa12c441a8718901f3c2440a81e30d861b147928e408e331b0c62c8c4f1daa16da1e1c4a7095a12a479b433d8e220b1c0f18de30e321c441638ee3010606340f1805b0d961b24362880f078a0f241e58321067a2dbc32583c317460af405d87210fae1cdc7a7883696df020c02d8e591cee0af405d87210fae1cdc25b883780b62ea45c38b6e901f1c6438882c71dc6205404181e300b63b643258b7b01761c843eb873717963c9c4078836979730e40798bcb01a1203e36186c5101d20de3618c0117ea2fe436d80f3106e034276cc4c31cb239dc4c98e4113b71b0c36283730db6276a73bc4c5096e317a72cc4b717f1203e1b989db101e1b6c06880f318bd384e26384bb18b11c6638882c703c61c646f1c1cd1ced02d659e80b516d11c6638c871103c60b1c36283c9067a0c84709839f1bc63b8c76c8e588e33378c38882c7102a020c0f1805b16f602ec39087d70e6e1c647938c3b17963c12793c2c71dc620540f186c30d8a39042dd8f111e4b0dcc4078f049e23147402d85291e222d7a720c6c30d8a3a245fd47198106016c6f18711058e2dec05d871f0fce1ea440a86c31e4a390439187cf0f8216443888ee3102a1b0c36287190db6276c2d083730b862e52792cde31e4a1c426f1c711058e3b8c0f186c51bc60e7c1e48e131cee0c8419e84c507863b66041805b17e60af405d87210fae1cdc5b38ed902da2e72789cddf03dd378e6f184c31679378e3888ee3098a388440a808300b61b0c05d871f0fce1ea46f18e419b3611f461a4de38e223b8c2628e210106016c05d88150d861b147a48c271d12130c5fd4c278d862b1259ec1cd039e30ea388c711102a390459e86c50592078c1e283d70d86309c41ac0f3106a034259ece410e22078c2648de3167939663258b7c9c83390438886c50592078c1e283d71cb1390638880c90592078c7828b3d9de2132436486c70ba6390459e4ef183c60b2436283c507ae2e72720c8150d862afe2e18abe96b3390405d476d8572380a388c6c30e221db42538ee91d891db63b687111872020c0f1805b0d862d6461d8b9f0972070c77485bb0f0a147405d87211bda1f5c5b487371ea52d663b68711187203cc5ef88150106078c02d81cf16b23ba43c280bb0e3e1f9c3b38bcb01a20b145fa81f7050d2f2e361883496b31db43888993896e30e2388c81503c61b0c33e8671039a1c442538b590b6e3ba42de8d9b1bda0d2c77884cd17963a4c191899297970184793873310de2ecc3f28f5496b31b0c5ac8f091796318a5acc4a71dd11c460e6808300b61c442618ee90f0a02ec39087d70e6e3c7438884c3039a020c02d81e3102a3ba43c280bb0e3a1f943a486c30b6e16f42dd851d00c219f4338895f1bda0d2c5ac886f099a07ba3f4c17903d51c460e6808300b61db43888ee90f0a02ec39187cf0f821c7c3f387a90e3a1f9438288150d861b147898e890d86366c0e6808303c63d447a28e9d058a1fa27a8cc5917f63d360798efc9e8b073440a81e30d861b6c41b85a10b7a3d1406882c517f23d3422584ea9e9b20540418b249e8b063436586c901d606ea789c1cd0106016c05d871f0fce1d0440a8f448e2307343b688150106016c36186c5098a1e1405d871d0fca1c4425b8c5918be1b6c4ed83731e462cea77dc7e70f511db63b684c903c61b2436186c71df63c1e2eb85b69dfb023416280d08917023c2454efb89861db2592cf0708f11db640a808300b61b0c77d8d65164a30ec5ef81cf1b3630d4774878501761c7438f87e50fce1c143d4847907d20054783844b0ed9359636184ab09523c4a592cefb1dd21e1404181cd00b602ec22d8b248edb1db42214b258e3e1f9c3a081cd102a020c5928f410d86366c39187cf0f82) (q (ReplayFast.packedGroup 6 0xc8c14248138cf219c440942858d860a144ba44cd816a1334587487381e637aa434c3c3011a1b14162829b004e2ca436586c90cfa19c443444cd816a2c742588afb00be1332434c26f0686056c0bd81bc906f03cc706482787861314162864a8e231b2425086c30d8a2e2c4e28a75075625d2266c0b515f62c4c57b8ae7057e00ec06d8f1887870f0c0d581cd03962cf46f68b688787396c05a83c30e2206ac266880d0cfa19c41a586c506e6209c5f18f3f16d5209e1b9867d0ce20d2c36186c510d227641b98739104e1b0c41b85bb0a3a21cc5ae8f0300ba03f43f38735028605bc5c94873864609bc5b348698986287241bc55d17160c8c5f4482786e61b144aa480d906e2c2239cc0b50d8a2bec79f8aea899b1c440d5867d0ce20f0c1a584cd016a1b0c57e8bf517a62d7c600805f01fa0c8c40684c30b7614740a487390f9e1d841328bb503e608da409c2730c2d20363618bfb1d021b6c4ca47118356078c1e186c90d861b1c40684c51e0e078c16586c90d861c4407780d1011212844098e83104d204e3628373102520de1378c1c8e2319f4338834b016a1b0c3628afb15d62c246b08710901b0b2c33e8671069602d457e8bf517a62d7c0778323098a203406843c390d20f0c0d58ded10e603bc26688371d0639b455fcc3b173e1b2436186c70ba62afc61c48379bda06ac72d8b25106e383c5c6483786e637b409e86c30d8a12c440889d90aba3c0c5d687e70e3e02ec0728f1b08d220da592cded01de0a14736894f98c61b24363894e958b0b94068494f8ba6253c62f4a1d896e287461a8bc518a1287636386c90ba6129c2668a1d18762fa45d68c5900be03947944a1d8d86157476c894f157e2e7a4a7c6c30d8a0dcc4ed89d50b862eca439c0b50d861b14584837313b237b46b0486f84de0d0a434c0b515fa09bc5f9483781de385a266c4cd05760ae45ef44cd899a2fd240ec55d18511cbe3e7872e902b0f340f4480f864605223d4c2e901a102d605a81aa8e67095c1a244cd857e2f4a1e1c2cb1d61078e25d8ee8816b078c05a80d301be03841e184cd1d4e303c04480a90e4b0b5c75744cd878602d406e8ef0878702d406f80dd1732078c40a80b501be035407083c301a61b0c2668b33011212dc06882e11209133640780b501be2c9c05a80d501ba3cea1e1c6c30d8a303c61c8e8916750cf626280d0816b0cf405a80a9016a0f0c2538b90816b205436186c50e4a3a2405a4197879a26da05ac3c3016a1b0c76240b5878602d416a84a70c9502d605a8725078602dc05c84a703c6016c03086c3032e3b1c5ef8c3b0b762e7c294851d16d221bc07e8e110e661ce43f287cf0e0a1d840328c15006e17e441b4197867a20540f186cb0cfa19c436384cd032d1d1e6f6834a832f1d1c36286c3102a1c941b983c3067a078c36586c717d2065c4a783a906460f7c5b8836710d2056c07f8177169d065e1b98815032e2fa23a3c72506e620541e18ea9067a1b2c363874707c60ea23a3c815032f02dc05c808300b60c8470187630f861d1c0cb40b58e4a0f0c25380b5102a078c361867d0ce21b1461c8eeb06e62f9c6cd8c4f095e3c6c73883230696253a266cded07c60d2c1d4c4cd07511c961e1833d102a078c36586c30cfa19c436387251e121d043d484b11c6602346b58b8d07c620746cd8ded069630d440fc3cd07511ea636586c30cfa19c43638b7d180202346b583e317660f340bc83a910e61dc61ac83428e83398c60c4725878611e45fa8e9d095e39ec5fd4479894e0a2a1e1c33d08f202a423c82d7016a0f0c6e7871917cd0f0e1e187410562078c23c86c505ae0f2419080b50106016c70187630f861c9405d81cf1c26192a3a0c3c3016a11e416b8eb903c61b141e48321078a0f2c02d8bf9011a35ac14d8be703e20acc6cc447987860cf440a808300b61b0c23c87711dc6207c05d871f0fce1d043d48ac5164a366c61a8a1d08fd2c9623c8b24958b2b1405a84790106016c1e1833d0ee23b8c40f80bb0e461f3c3e087210fae1cdc40a8c0117ea2fe476c8b2b1c922dbe233860b088d2cae60088150a3a3c442d28e40958b02d423c808300b60f0c19e87711dc6207c05d871f0fce1d045628b2b11ae30e2595c815164b020c7a04ac59dc62fe446bc4bb1dd520de6ae8c32901f205436186c51d111dc605a84790106016c407878501761c743f28705102a1b0c3b88c3917be366c61a88371aba235c619483781761c7c3f387a90bf239bc50a477188f2020c02d880f0f0a02ec39087d70e6e20543b88bef1e3a309c5f44771816a11e4041805b101e1e141e188150d8620dc3b885f91cd6020c02d80bb0e3a1f943828b2b1aba01a422a8c4c906f1b0c62f8e6b0ee302ec38e87e50ee22d6419084cd05bd20d60418196901f11e419e8083098a20d478a8837101e2f7a41bc08300b602ec38f87e70e8220547a04835898a20d41458bf4906b11e426283c3056a0a2c74e8bd30106016c05d871f0fce1ea426288150c8a39bc7854479839a070c5cf43c3867a0f0c05483c3016a0cf475c8c0e878702d419e8c0f102a020c02d8c07039a0f0c60c82c301761c7c39087e70fae1d9c3d4873708f220d47718b8517e120d625b8c071832073440a8bd7158a309c60843c3816a0cf460784bb102a1b0c362828b078502d605a84a7095a) (ReplayFast.packedGroup 6 0xa6412581e4853319e433485f10d9212844f283c2850b2fc4600865917f1078e05d82d503561b1c36583e3032e3bac26386470496097426641979dc602d40cb8b00835702ec05a81e3035602ec12c80b5163a02d47718afd06e61b2c36389e504ae092c1f081e4835702ec1638eb7017602d40d581e384b22c220d5c0bb035609643c241ab81763b8c0f18259016a2bf41b98738817702ec0d5423983be37b2073c04b1ab102ee0738285186a02ec11c8c1d016a09d4584423996fa301460340bb983a301c5cf8bdf056602d458480bb04d22f040f98238852f0b443274239898e070c02f86c30c96191406585f90b7637b411c851d16d21d8c07e816f0f861cec0a140bb973e070c0418c3b095e0a5c37b84bb180e038c02f82b301761c843eb875f17ea0acc02f8ed0852f30ec2ae8abe83cb1b1438f40e788f20a1475686cb0cfa19c436383e301ce07945f18c0b174a017c1e680e3052e31440ef834b0de5079607386c70d960a141f1867d0ce207940ef834b16f21bca0f2c6c70d960a141f18479016a0a645808bd717321d0460c8c1100be0792073c6c70d960a141f184791d5a073404186c301ce2f8c6058c55174a017c1e680e3052e31441d485b71bee1d3c3e787230c7e02ea1d4c4a70b410a5e5d281cd01063c2405d871d0fca1d242e081ec81cf1b1c365828508f202d436486c301ce0a5c14c8bbd07522bcc5d9804501d22e7437d85b70bae11a403f818103711bee25c865917510ea675681cd01061b0c1e680e307522fbc74984c30b6e37dc3a787cf0e4602ec02e8ded16b90ea607183cd039a020c1d484b10b43017c6fe43a980be038c1e681cd01061b0c1d485b70b7614746fb874d0fae1cdc5ba80fd101d0ea602f8df91e010a6636386cb050a0f8c23c86c3177a0a642d083cd07522fbc7498be90aba20640f245a197662eb42ae8bb110210ea607480450d8e1b2c1f183a9039a020c071805f1d5a12c405d871d0fca1d2436386cb07c607941e685a108d201fc0b281ef0b7a354a2d0c65918b10ea6071805f1d5a07340418c631e12157405d8811103e1c8419087d70ebe09a411b81f317a10a6605a86c3163a2bcc6b08b15079a1b6c50642978d8e1b2c1f18ead039a02d43618b0117ae2e643a08c1900be07946088297098616ec28e82991bda2d8c77b80fd1c52052214cc08d0d8a07c40f9829905422ee216cc05f04710a5e3618b2f01ae0a5c06785bb0a3a209a14bc08d0d961b14722829683cb3ab40e680830d8619f4338855d0db620441d48a0d069605fc45781e703ca168405d89ad0f81039e36386cb050a0f8c23c82d90df6039c0cb8bbd011203a426180d0832f02d43628afd101a2bca073c28508f21b1c36583e30e22065c75680e710de2fa237dc67d0ce21b147728c1913d226f436d8b790e8e304223cc6fb050a3ab40e6808310d22f8c6058ba500be0f3407184791bf921a614286fb05a23a8c365808d05a21b1414b829b03f60ab475681cd010602d423c8869098e0344074894f160121a636386cb07c63ab40e6808310d2253c074833c929f02d457d8af31cfe017c1e68dfc90d302d436486c30d8e1b145808b99182203a42ae80d10976174c60785c3141627541d18ac08df738c437d47118d8e1b2c14283e3032e1c4237dc2850df62fdc1b98c0b0d961b1c36283e31e662e92406c3731e651bee14286fb032e1b1c36583e3101a0dcc33e86710d8a26f46f6834b16f1209e4af8ded16c5203636386cb07c61b145f88b95079a26f433e86710e8e259211dc7230175065e36386cb050a0f8c3628197177a08ec1b98827101a15747998bac901b011436386cb07c619a4361867d0cf219c4362880c904f011433486c30cfa19e433886c518221574406c81107520d2c0bf8d5904d217d44eb423b808a024407886c70d960f8c264867d0ce22fc45ca823b103e20441a5817f1c31065e05a86c30d8a2bf45808af31ac20dcc0cb46fb901a2f4c1b9828517ae1b2c36486c30d8e1b141f18b93079a26dc2ae86fb17d120762548e8e90231b2c33e86710d8e0d0c1ef83a8901b0a1475686cb0d921b0c36383e30df6039e02f81cd01061c441b981f716ee039c6078ba918b2038c77c40e7895202ec0738b548e231b1c36485d30d862fc45ca8bfb17f20f342ae85c31415064e07d81928df7131c783428583561c4414280b5161e09bc61142858d961b2437d8284878729fc63342858cfa19c4142834b0d961b1c36283c304de0f845f9871f86e63bca142c81d050a02fc0ef871f1cda1e1605a86cb0d922c746b08b1513b61bec57e471f850a077c40e878503821b2c364882710d21bec04186c5101a0dcc4378c63175a31642588f0301ca1f9c38f8811017521be2ae89db129d21a633e867110dd209e36386c90ba602d43618b1d1ac22c545898af30db6170c560481d9c620a12409c05f06462d62406c6c70d92174c36186c517f22e547408bfb0b86264456083ab13a91ce636386c90ba602d436186c51ac22c545898af30b862752388c0b510191bee59481ba899b20741d443c3816a2bf41b98738850b1bec41383c3011a0b1405a828516122df407780d104e6264c32a8c3e850b020c41383c3011a0b145948ee10cfa19c40e68f0510e61334434834b102609cc36484a10e220a1473a832317ce19545f6428597de))))) (q (q (q (ReplayFast.packedGroup 6 0x2fce16a864e868b1aac1a24bf189ea145a5f7c4170a352fb617983a5064d2fa633f85f10bde015c1f8842697cf13d428a4be3883a146a5efc41d0be91dfe3c4877f048d2f5e2c18bd097a71aac0a9852c97a306942ba4bcb882e17ba5e2c5e100592f062c68512977b01f423a4bb98bc2177c0164bb589ee15ca5d9c6890db12ec609c831c975b04c428a456189e215825d4c2cf06fa3b025d2c08709621e9a245c48b091a0fbc6b84ba3806e037c22b80688c9316240df45d5859612ec32445ad8b5a13f42b945cf8baa1b3c2e74b9f879a071c3344b9d82ba0d640b14b9983a20c8c0a04b9589fa15f42d3857297270fb42948aea971b00d40344b8b8c1a18443424b878bce1a125c2c58d0db12e0e16482ee96ff0fe41fb868496fb021415d8e3c96f70e6c18b4b798b0e12725bbc75b05b12dd625b844296e304ec2c681ba96df13d42894b6b83e61bd43ad823696d319cc35d4b6785f20c5a5b1c4c308912d7e231844296bb12ac3d34b5983ba03425abc03108a22d560338edb01292d3e6dd83ce96830f5c1df4b27878a0f1c1c88b26967b16f42d94b3b81aa00c40324b33857a37fa597c55b03312cae2c586d8965303ac15182ee964f0c046cb4b25873a0aaa58ec3b501a12c6616481e1106d2c560f08afc8ed307d4143876904212c4e27a8dda961f03fc0b1472583ba1c92584c1eb160b0254389874a9603131c4374afd85ae35ea57dc4c30a52111a57bc72d0e292bce713823c95df2dfc2694aeb89861102406ce970e5a397440680668ccb0bd41ba44ef89de1992573c4b708812b06187877d0f260f3a55fc5c503d529d60a18a1d9b1e1be250ac4b709c9283606080bf0789282e1ec86d893d300ac21449e588b6171479689db8e1627663a781ea93af117c79649d588b63cb208fcdb5023d27162e0852103d6377c0a149bd804e08c24dbc129042e00b24d6c50d024126563d38e388fcf07843f3499387da11224c8c0df0f6d25d62ad819492cb14742fc844892bf36141184955898a16d24a7c68d0d0e0dba332c6650ef521be16b864c90d312dc224482783ba38b240fc3ed08c610aa40ec7ad09a520661b883cb077d20460768497014d203e1f6842a8fbf02140fa87de901b048429881428fdb1e641e843f387e60fc434247e785ae0f1a3b4c7570ed1036606c82b3007607cc11b875d0e2602523f2c16d0ecd0d26355834286830d0433b834880db016c03647df856239523ebc0811e311f4e02f8a148fa3017c5ac47cf87ea36321d7c05f075d1f360708f2a8b4b12cc2d247cb857e257a3e4c0811db91f1e3438d7c8f8b1a1c6bf47c38d8a368a3e0c1c51c211ee60e28f208f6f0204791406980b601a2032c05b00c901ae02d806a80cf016c033423780be08da143c085050d065604181948333020c0cc447b810e11ea11fc05f047d08f602f823c829301740a4414380ba050a0a2c05d0289051e02e8146828301740a0447d810e11f204ac0810129025e040809688ff021c23f4289810a0a22266c68709991ed63ef87c88f071f7c3c147578fae1d5a396c7d70e591e9e3f28b568ddb1f94376479b8fca1e9a3ccc79b0f311eae3e387c48f4b1f443e546658fda19923c7c78f0f711e7e3c787b48f171e3c3d247858f861f323acc7c30eb11dd63e787c08ee71f3c3db474f8f9e1d3a378c7e70de11d563f3879e8dfb1f9c3aa46658fa6199200bc6fd002d1be637c80168de31bc400b46ed8dda005a334c0dd00b619a23b6c05f0ed91d9e07e805d1c01064e0e181928ec712dc5b7475f9d7a3a2a3a3c6a11ba91d062c68dbc8e7f1a8c6ec4739811a36aa276c08d09d91cde0468da48d831a1c36047238d0e35ca390c6871ae91c7e0788d52890f023c24340a78112029a2f8c6890be10c6e346831a863b1a3418e4489811e122214dc08d05350a4e0468292852b023414a471d811a35321c1c6c507051ae634386b88a2b1a2c28a45758d8615d22bbc6c30aed15e636185788ae71b0c2b945f78d1217da2f9c6890be517d634485f48a371a2c28d45178d16145a289c68b0a251466345851886331a3418c431f8d1a0c7a18bc68d062d1aee34386ba8d7f1a1c35f46bd8d0e1af21c4c6c507110e16362838487031b141c0457b8d8615ea0f1c08d03c51c460be8eec8e131a346c446fb87ea360a05ac0b516391bde05a8b008de702d458c46699dbe01920c9c083032501b62e2845b00d918fe37586d8836f1c243eb877505bd06d60db86d7036916861cc82a4899b1a8c35c4479856a038c1e682de87cb1dcc3b343dd8b6e16e427e8578875f0afc0e683731c060ebc3af87d70f150f0e1f286d107b90ea63c787aa867b1f9439f40938102036401d80928533005c5a08762850b038c043881d0b8a38ec38e41e58116076c41b41e38d8a399a0d5c2cb0679065e05a8b0481773bfc05a80bb032e2bbc12e8b82832f065c05d80b51612097460e41978d8e1b2c0d583e301763b8c362819718162e944068bf6832f1b1c36581ab07c602ec33e8671032e078c14280f1053211a412e8e17068a079214ccee317e230041308e48850b02ec0d586c70d960f8c0cb8ee30cd219e4703826104a60a942f8828501d21b2c3648089014e12740dc846507da01fc098842a850b1b2c05d8ee303561b1c1f1819704a619a412e867104c21aec0f1828506e6) (ReplayFast.packedGroup 6 0x1b6070806c9f0b13046f14f038d2e3c0a6ecc05f1bb11fa606e87e89bef12e46fb45a38956168a57ec08915f93a9e0e78ea69cff1a2c73f4f8381b602525abc0db16ad3e06258847e8b4b07542d24f7f80621f223e2c6c10f893dde2c18f769edf15fc7b74f3b83b63cea78cc0391e312c8e2c78b229b070b546c14f7d874a37025e8c58317a115b60ed856c9ccf0e647334f798dca384273ac12f1ce9381e1b58e068e3b0b3438e4db18d8a36c27b9cf731ef2029a7bdc04f04613de600e801f052a033c2444f77834a15da7bac1a50aea1a0c6cb4f738182030c14a802b09113dc626382d101a13dbe0d28f529edb188c35c4f6b86020d0a618c63518613da60b68ee49ecf1d6c0324f659c46019a7b1c2fb071a0e0a7b0c161161e062a14bc4c1052d3d7e2638f5d83c216da749c1f71d253d6e30d8ad4997b161428a4c73997a31cc65e816f18f1187630e861f15ad3d6652f863b14b1294e52b861b14a515b6087856c95fb03a457e4f579c4e051a7aac1f3057e08da7a9c4f70ae93d4606d84ad0fad3d3e34283f31e9317940164f4587da2b9a7a0c3c9078e0e2c6cb4f3f8c0e3ab2276c20109d9100e021844f08053cee25f856f0b6d35ee0838e9e97f30e645fc4663806635ea323c1f90499191632280cf0c8d180e31d86df0fe21e0c3da83250cc6180a77acef503313ce629a853b0a822a6a79bc04b08e201fa799c58f037d1d5e38a875704213cae2c585189e5307140718d609e4f0c8462a4f258d12364a791c75904213c862478d571e3b2fdc2134f1b83a23b9278cc0d701293c562c68be69e231cb43a14af78072035c57b4f0d8cfe1462785c3230f713c2638280649e0f17742f74f0583e608da781c63b0c013c0631d83a51b793bfe06f82b30f4e3584382800300c93a8675086f69df307dc3e94ef78bfa3b02723c2b91c8d1fae3f587dc9de71a54778cdcb1b65276e4ed86f49ddb189c2154ee98bba17c2772c2bf1da53b8e2c58be69dc332740e28c989dbf1a4436e4edd86460afc62f4edb83e63b1a6f6c1cb1bd92bde04a8af702413b3e1c88ece86af1a941ab8e6a95830bcc5604cd58c6a1afa65fc16f18e532f665f816d02e632f265fccbf02d2332a663c23f1c4e0522643cc8719aa05a46634ed9874a370476ac3cf1da31e643f94c4d873a3132767c583034a06e25fcc22b17f20c5a763c2b30fa53b161c783829d8307cc16082d89d732f0409d4eb7808a03a403f4eb3803e00940158d430a2d3ac66c384429d5b1314221464f818603043274ea987de121a2b6c56d1bc9353e1c88d4e9d4f15740cc4e6983aa0b0c7344ea387fa1a1274ec56f1b393a4e15c823e9d1f07440a445ad8b02120c2d64e8b8846014c2fa4e8989b21732741c39d037619240808de4989f0e2c6274e818d8a0e2c36c4e7f89ea1aac3424d938dd2364a434c86908e939ee352835b0d7939de355852c8ba716242e94e7586a23162312c5dd0c492fee2f885ef00ae2fea739c39d014a0aa2738c40b083600b2737c63b1a3939b63508e6b8dce1aea724ce490fe9399e044808d04560aaa724c089011a0b9c10f82a696ef087c18f480b96ee01a2312c6250bdd1fd63fa8e491015398e1c983169cc3023c04585830aed39261cb8e490dce031c06283c907c138ce06480bd011e02247194e5b8dce18d435d4e5989b6175a402c07d0311200e2c784a08feb1fd44018e530a8a20123face590fea394c2a988049cb33964044808b072e04c40de4e598b161ffa72ac223054d394e1cb8e169c9f16145f34db1818e031404783c901751a7e34f8db09c930e5c1b3835f16e30224010801901162dc40da4e45811202341544e41811202341554e3b873238ea71ec2e7055138ee10f82aa9c731c043f84e3389d612822afc5950abd38a627e85789c4300c45aa4e19872e0f8270bc089011616240dd4e138112022c0da4e118d461af2619c3951865383e36b83e69c0f1a8c37386bc9c07388c0a04e0180a2029a6fcc6cd0d8e081e10382090d092ffe1ce8bfe9bef16e405f84e89be703cc2744b5f87da2d7a6f6c0fd1ac1378e244848d0b02308a6efc087095e1e9a6ecc2bf03aa37fa2d1c5bf0b45373e075829f014d36f634b86de998733142288cc29b7713142234db5896e139a6d5c2c5053a07ec1494da5809201fa3f5c7eb0fb1149e27f852707f21a126d1c43100592f4627e8bd09b3305c464c4d8d8f76157a3c7c5590f1e1c3a6c4c0530275360e309824c9aff1b9436c49ad808226b26bec08d059e03426bdc0df00c935d628685568e571154286872b00cd35ce1bd83c09ae303e407e8c9a9ad70b241e3472b8e5604826b2c10d1bc9358602e8e529ab3015c0164d538bc61aa434243e585620b7c1f28eba9a9b0ac40fa828698cf075c083816298c7130c2234c01897a300262fc1c51cc2051a62cc2f907360c6262ac1d906fa0b3c1df473786fa1cda628c0eb014d313e1d88301070131362c780a5037d30fe16483c898770f9c61ccb190bad30d62c485d098670b9c1f34c3186d21c82614c21f062d309e2c28512984713f42ba4c19882a17ba60ac513182319fc2f74c0f89ee376a605c2cf078d301e27b8512980b131c3264c0187ea110a217c0a505591096212801f085d2ffe07680a697f70fbc2134bf98d0217d25fbc57f09ee14525fac2fb1b2d)) (q (ReplayFast.packedGroup 6 0x2f4660388f8924f3fcc7bb45078a8a15242a6888084670e44119892b0a0e105481d4507989e08cc6d4858f0a0e38cc7fc8bd109fa16b42d7857909d612147d38927076603427fcc58f189e38cc1198c07124a412c30c8627201e3fe42078927073e24642a285491eb2351c5284ff98b1e38cc492904b1b520e4449585f50f8609ac133904707860ecc1da80d109023fe2807d00f1231412e1c8892b0bde17c420790470f853e9e2c780a11f4d08ce04581a5124a3e2411985f10bde103c35649258b1e007c05084211fc108ce6278c071f1208cc4928415203f24647e2cfc5201f2a642a78a329fe7151c2a58a4e953b2a742a78a369ac72a742a9889c924b17d41358267078508ce7c48619189e301c6b1840f082a17b4313892507620dec1be839f04663f1448c46038d36180a4cdc99b0a8625c2119caab011626a454c86b12096153c3ec820b12d61e0411982f30d2a0c926b1cc4f07663e240ce81a5011617d4319821920963fcc6b1901f1ff33fcc2c784a3013637aa7f9c58f1ba2127424080d09f13022c49ec5e10bbe412a495c6810bc2403a493c39107063e3c183904a924b2494495893d0a8624d2492c9271f12153c4924927924e15244974fb992fa15244b64f77916e221c2a1889a8a0f0e4428381a5180e3ddc6d6858f0b723ee47f94dad818a36b27f9c4b9090612727bbcff91eed141e60385071f7310546a44f8f811641426a4cd491f1e3ee47f94fb58412412a7d2d04707010a46105829101a135267d28d491f6940de0dc8c6703093e965468a9b0a7a28ba6a4c5330a9228ea627c6eb20492c3e0458023201d1ab610c904a8a0f40942c78c07161e18943758fa51fc202240508d49189e1ab4283503586ce06227d2c5df2075141e2c78fe10a0e0224050903720952c3e6038b0f1f4a3e3c8268ff3952614dc51a49a98d221a5434989a89f4b2c3c81286eb180e163c1c886890d8a40d4014801f0bbe04ec2f785f50c4e09ac12a826704da3e947f986ad0d0a06e41bd83c29fe73fcc1d8819d02ba0d027d2c02900560e44341900f033a05748248fa5153540d62c78fe101120284825902b8bc208642fa4d499f620a448254507872219fc34185070bea06843e14b0fa04a1bac6a485df0bde17d4135826704da0f0c0c5818907620ed45874d49a04a1bac603858f072235242c78fe120560284044904b0bc240dc2f786270d5935266a48506980f40d46035017a04a23c2603c58d180e405a829c58d0a3540ae1aa902aa0a30e0c1c2808d208d413e045808d070941362a985390a9e21fa825c391208e00b40d0900ea09341242a0855514754126440853d114116ce06185b299eb33d469a85c519ed33d62e085bf19e9411e18383090059411604580890379405e2c6851311e213e4341867f072216345ef87c3202e3f867f084a2a087128c820c0ed09d540fe11485f2a07b048470f81eaa07718cc2f7503987de122281bc6890d8a0c1c2f08684a06b107447850338c461afa80ac58d202940c609881bea05f1aa412585dd0c4e185a816c6750d713b5676a86de9fef17bc7fb85f6a057313c1d88fb1058a0f0a814c617204f13142204dad819607846d650258d12353a811c62b0d7539b63158e6ca04318ac391501f9b363dce2c18f751ff23dca276cc4f076213b280ec57f180d406e1f78d66a03316547de5017835a146a80ac1310a354036362900ca0270e9476550118d521794342500f9b2e0e0c1678294a01b0c0473f500b8b322ac2804c53d1561401e02a8428a00b178410c85f0a0071a9c342500181c63b6a7a7c6a91e9d3ffe02b80530a313ec67d8829495830e945604dd18b1e37427d8c5e11f61353e3628d4e9ffb015c2154ff184963fc27fdc545132d2f162fb85f108422f127fcc3910b0206942ba867f0d061f0c2fa849503753fde34087c289db13b47b5430f85e60c3a7bac58307223dd2751c3fb1d453fd6299854515613dce7b98391034a06ea7f9c38b06020ec41c14ff18d523daa7e1cfc3128d3fbe1fa8fed897a12223f6c7ed0fe53fae11182a49fd314cc5594fe78b16123c25a851309f213dc2464fe5896a13aa7e5c0c101863f2a7d7c3951f5d3f8e095802c9fc3123425a84a49fbf3f6c7eeca490aaa22c27edc54f1fb3154c4414fd7819a0f1a7eac0cb019a3f2a7e9c029003e04ea7e8c4151645137626e80d09aff1a1c6bf4fcf89fe00b27e6c69b074a1b7a104c20903f617c27e5c29b005612327e4c61b1f8f3ef4320c6410fe13f162a285491499189620a86249f870e9448f4fc18cba0f3a7dfc2e71f313ef634b863b0db9330e13f829d04f9286e31d8a1a98df330c6374fbb8c762a9a7c6c5471f193ee629c854f14553ede01683090a021a127daca4f0a622ad27b0cf6103113ece17582ac9f6307ec2fa4faf85ce0ab27d6c6270be13eae2a1852f147d3ea6210822d0be9190632087dc9b7b18ec6de4fa7884212927d2cc73110214c44504c5f80ba317a7d1c2230be93e8611185f69f3f150c2a28a569f3b150c2a28a5c9f37088c2f84f9984460ab27cbc53715213e5603e81829f2718cc2fb4f9184020b3414d4f8f8a8615142978a409f1b150c297887e9f1714e44494bab8b7e17145d54f898a8615144954e838b123a0a7c3c0d7161126de11289b6938b07244e24b7d839a2df24f2c0e113c9) (ReplayFast.packedGroup 6 0x7841e2496b92d6266a858c4f709f63792857c58d208a04c45b850ad8bc2086c2f8420984120a6a855c1bf037604046c450a980aa04ea50fc3051bc926be4d78a1ea14f00b40d090509ea30c047c649f1807a3d42117c1310ba206d42b68514825308bc09449ef93de14cc2a489f09847169c61150a59c3e0482851c411214313e428c509f811602346cb50738da206fa68bcd171a421b6c69249c3811e270a75ac1e107051bde37b8eb50175068e0d19072a0e341c42204e7d8db239f40dd457787ba15da84ec1d702b93e0e01e8f82a137075c083815aa13307646f24e2f837606fc0458e2f02023a9402a80bb13870fbc01649c19382270c2a489cc938315144e050979ace177c1f785f4a12b03e40a148678a8a219a849c2cf053538be01580270d86379471780cd21233d0c05d508f868e0d0c7dcc1dd02b925ae7dc854f12d5416605f905882530e6c0944d878986110a5f6c19b037127ae34d8bec935f27ac1d089ae92db160c28281a312da25c67d8857892db160c83d85750912068c6c3496b92d625b42a2897082530874485812892cf1aa447d868492af255c4b3508d858e185a094c1290631422e07c81c51ac142261f68eb0a09b0fb44855049a09a41224e0c54f1381421e1a3908582161a12841c8fb06850c762f886810bbe178418e8f77825200b2485c2fd05fe00b247dc3031eed2046028881091db23b4485854311f5420606684429eef0c140164eff89721392605cc0b10fa154c5174c0b8a9a151444049e580be3bfa4dfc17913c9259e4df83ab12cd2a6e68c85c519d9249e4938f7718162a6a54ec6ab0a020c1434249b38b1a350c016812b0a2922ae4d988ab15393e363558dd29caf0294401434182a60d02569c12f063d29863418342929b0e8c1d2894c9337266c4c249b394c22abc2a18ad2915715242a28a5090e30e84438489f913e22ac2cc88a0860f3e3418348af915e22a62c988a892b726cc1d5895a92af0e941d1895686eb0e8c1ba8e570dc535fe2c48d7ea0ff040c0828684a0fb163c251507b8b0615ca83cc2f505e6254283bc101037541d604c81baa0e714142ba4edf873a029411182aa8c83190476f4b1d87662c72837c15320db0d644024a8b951614cc2a688a4891741bc836854b0a6a2902240c4a1091612046c04899913215242a68884913328cc2aa8898912715242aa8892a0b7008482d4a8b9522150444c49fd93fa15242998a3e93fb28cc29e8a9093df27bc29e89fc945b28b42a48533147128b6545853d145941a66079068a0e31a9c30b506f9526226c29f8a34a0db221c29888a6a0d7319c0dc50698b12104c26d8ddb09f212746c085cea0cf19d42895065818202fc1e3506387da1112830cfb5062d417e1d283cea0bb0374034505b803204ec8224c078dca301a6eac6a10dca375282cc0c30b75415e1c885890d8a35fa812c4df09ae03427eed025156236e45898fdca04b14f42a09024a0ab163428a504b9162150455850259492286c45850178a72154c45144f3874a13ca807c539151d3fde33f84f920513d2635386850bc7178c7a44fb5842e08940164fa78d56403a6eecddd09a536362a68533114113ce34c84f30b3236343704f898b32299a050c0a11e6526f602989bc9ee70da47364f638b1a2dba119c233122136b61b68cd4989f0db435f489f8b2a165c44f4c078c6a1ae25e8c35d0d79286e209901489bb135426e493d8c6a1332495cb7f08911f0e29684c30b6d18fe0dc81bb0abf013409d423384662f42183c92b145614ec43e4233860e08cc2af893a846708cc0d2839105f61f0c384863f204a24f435b8f6307b21baa31fc63f0465269e4d38a3b0a6a220231fc391180e0bec0d287c30e123d8c2c186890d8a313c50d863e860f36b41834a1b87220bec50d862f1f4d36b64788233034a0e4417d87c30e121514812893d0d6e2462627c58307b23a02605c55114692fee085815e8d5b033427442338d5a23c420a892517f608cc319893c97f70e443178ff71f1217ba587c2270be51ab6356823305f637a43568c4f11e124f61c882fb1f4e06843dd8b0f127a17bc2f8840f04391ab631886ac94370bec1c88f728d5b157c50d858f124a38cc356840f17f624ec60388f9143624942c78e330d5a103c5fd85430abe23225fdcfb507220bec6cb81a1043a2f1250dca79180e29942a188e4934f14c42a588a0925714dc2a888928f7704d4117831c8abf0c34183c233060e1b9c80b442180a206f2183cc070722412c2af8583034a2fec6d684210f76269c3418579011e0c1a3ddc1a5072224aa36ec35b0d7d1ab64928c0a8abf412c48482330abe23c42ee858f124a18942f78e330d59157e50d88f1180e10840c688f9123624142ca855f0f761b7250dc8f107220c04587892514361054605c93d0bdd286e3528c0711f2150c2a386bf06ba22124d3cd9718160e0a36ec9a70d363df450d86dc934f3ef44d34be98cea15e2495c3011f4d0c1e495830717d1412e31882328843163c1c88ff7082a1084719904aa0770b141c04fb1897e12227b9cd9707060b3c7d84bfb834a160c7b9857697d32fec5f48578860f3e9c7fb8307061239c2807c3591ba53fe61b3818a9f633ec414a8ff3803a00ac2134fa792561f0c2f84233846623c22afc4f10abd36a611485f68d5b103c31386ad0be1))) (q (q (ReplayFast.packedGroup 6 0x1a1c08e8b170c6e17e43458b0304be09c457c8aff056607cc16c875d0e26024c5728c4780a2207a5d5c11d162e09ac5814ba1823a1a24345802f0066010458b881f1615276e03e81650226060c0c58359229e09ac233811d0c5a315c36986cd0bae118c8b7916917422f0c6238bab0392276a62bc6d30d9a175c08981830d121a2c286916f152e2eae5d58c57174d45be369866d0a5236546338fb10af1315e2e085c518ad453e0b2844b023a01f458b803300d61c2c3a78113030645bc2948113229d45be63090f5175d45b62308467189145a658b84631615459e344868b152d458e07090dca19f1b4c36685ab0ba1433636986cd03c21742835c18304ea0612476c6870d1623b27cfcaa31f3e2b2a509c5491425150e5248f9f14610476835811d0a853a2613781849427153c54b49a38096203a4cfc6890d16203a2a1c9a30a861a1c3448a568a87268c4cf81130da61a2436a86cd0d0e150c56585d10bae19242d480ed09ce124424b907d1225268e4d1861f0a15268e08986d30d121b5436685490a8a29248b185a90bae192407684e70922125c83e88e88a171a243458a30823b41ac34486870d1a047421c85fb0a16267e34486870d162a8a41ec35306851f562d48e888dbf1b4c36685d10bae16ac26c45fb8d1245a42a6861b1175142e4a086890d0e046c45f411da0d610e4835811d022617ec285807d0da61a2436686870d162b5c7fc8a130ba22b642c88ed88a171a244cf411d822641ac2fd91670c360472192c2a51221047634486870d161a3455189410a16045c08e86870d12268c56f863b064917ee1ac90cc864b1a5c3438689107a1a344a0816505e6433c36f87ef0fe21f543c185d90bf6176c19250cf8d121a1c1cf83a5142e0d9c867516b8a5217428b4c6890d16186c54f516780fa41ac0898183086a10c40a8861902261b4c36a916901a2459c07681bea2cf45a403e916708e945a636986d52089459e06891670da61b540df51678d121a2c028809b085941ae344868715761a248b38549147a044c8b3854d0da61a2436a88a300fa062c0c1835920d5453e8a7818b03060d6463351678d121a2c54751658a9a228a8b1c6d30d121b342e88a48915f1b4c36684e10bad227e44f88af11712e16354834a8ad71a2c1ce8b8487f70fec2b5848ca2c31a2c1a1834703ba421c73f815ca2bf0a3c1c349e9803a27a28aec0df0de9456e2c5841d0a253ad60ed8eb499d7038406e8ceaa2b306dc37a503d81f2071481e51098b1a442285cc0452171455e727858522ab01542895153898e2e42003c015000e45463ae86fd04212d9e1a78b66a29f1b5436981b8a29b0afc11e4a618cea29828a5c0d500d1452625b8446a28f162c28d514587260c541f34cbf82f232fa8a1c0fd028545061cb81ba8527081c1494ea9897e3aa289fc1c502da43a289ec4b509cd44ee2308f44a27300c40335137817e03342735039896a40e2899c01b22650dde17b8376a26b392c3a543e583ea0f923efcca5193e1f7c6515133805210a2898c02b00520c2c1f94f13838a3c4c0a0512f83e60b62896c48f09cd44ae3c5871aa2531a941ad8cd4a24f18d475b51258dca175a55fc0e5157d448e2ee86230be14276083909ca243011c09d4ad7958e2a7c2a28ad69f6312f41fa84489f5b0fbc7d84a1d8bba3eb2194ceb704ed0c96194832500ba287288fc17d223b03fc0af511b83ba058258ec38b0aea15e425f83ef163a414288cc1530311445e21e88fb1f19445637284cca2271a8c35f4ed98cba3b625b4c365044e444c18b86d116d217c2889c6810be1444612480d0a21f04e462c43fd8cfe15d42bc83fd1f610c96192832903a2050a886c6830cee14b2885c59f032a392c3df51099a86144a883c3b9078544161c991049b930e4c1139104869b0d346e45105869a2d9a881c0571385440637286b89c73157466f4dc18d3638e46e046f987d6010c37c4e4380b6390a87fc60b16bd43f601980fb01ba065485b8066a1f7074c29090949c1b078470650f988c22e4a87bc0fb038606525aac45516a943d62e081c90fd11cae019872aa1e7072c0a150f18a1a10027a9c57f1ea543be3458b84a1db037c03450eb8e16019a1c1c39107050bd617a8376a1d303740f48e9900cd439e2c58512a1cb059c1e850e38d0219cc1a350e19e1a17d214cc1f305323d527dfc3951f7d437e0b390dea0fb029483e4ad387362b4a5d6c58d17591eee1cd87ba8ba71ba42e94afd83c22bf2611c57d1845068e2c181a297a31a943728bd0901b05ac4064edd80be3b723bcc05d0ef1276e06e89da9edb1a847b650df838a425286ec451006e019a86dc7610e16019400282d89bdb020c6f650d98092370a175c2eb05c6034286bc5850bad4356023807e98530e6461450d38bde401473850d180aa109a867c2e50785433603e8153030d40fe18283030bba10cc738903f11f5432e15682ab05c60a6a7d9c0991f654326044808f0945431e045808f0af143166008b750939430e0ab8d870a592f4e0ab8346868b054c5e986830689430633b87c2a17f10742f74f8f8722022c04680c5018e2c9c7c750bd8bba42ee354824b205142e607480a68ff7177c20885ee8ff31fec2a785530ff11fee3fd85551049082e121820aa16f392c38350b5872e1922859c5910ba1215e1d188569337) (ReplayFast.packedGroup 6 0x23c1fa8fb10df645c4354861300e6420a8bac18b06663284634815302ca0c8405684a716422c7c0c58337065a0cc46549177195e116c796892b0e0a17e48ba517782a6059419080ad094e2c8458f8a1918d2062c1998337065a32844958b7f0bf22b9c2308467195632cc787870522eb39348a6517387ea35528b8c4a7011e12ac2568cb1196a0fd42208079162935661f98d58a2df2cdc659516b806a44f28b4c4ad1969459e0088236a29f09cc652513d81c201a2897cca5207309bc6534fe78666329a7e3c32f194d3ef606182cf053a0bba77cc0851df13d9e6518c5519353c2611e87d11c9a00047844f33891e40e2786c4b917213c0e2b78d9a9da705e47964ea98bfa202c5044e9584d2329a72ac1d5039a32c42b78c9a9c93326c0e18c9c9c7b32c40e48c9c9c77327407a81c7162a32a2405c001001e202a6e5cc991b323b4a665c3911e6532ee1e68ca898f309446534c4b84be329a622cc9d0386072464d8cb1181714a46334b3784ea329a50cc17f194d278e28e8529196213ac25986db03aa2cda4ddc1f5041e3aec3bfc77f05e926962318f3e92c70e7404c81be924f249c283cc0b0a0e15542a7889492a715342a98a9690f3269450c83a113c521c64388963075626ea438c3a50746254a431c85710e221e2323c6470501215e42b8862937331e40b88cca935f255c4d7496192c20eac4dc4bf582e205dc0bc8cba97df037474a4ba182b239da5c0c16d028d28261608f4a933f12447f7485980a2267a42bc85710b1126607684991dfd25461d183a512a1280e07890d493a3261c4e883a11405274e4e9898f074228222b2c4930aca3aa2598c4f5200520fe09c8b30901320ec41f88089283092c13f483f844628744a0861b107d2cc61cd858d20892c1e044808d1c752bc62c5841d21912ba620b8b6e93b716145f7438b818e03141e4838a9283250442045778d860324062808f011615da4a0c619019200943e389318d9e1b4470d48e78112023436882aa90630e3472446dd8d4a1b72417ce33082a43223f0c301213d0e1e046808b06020e1a3eac0c7017a0bba3d2c089011a39523cec5b90afa15e23adc61922010e3e36784cc87170224046838b0fea0e5471e438b811a022c1c54385811a022c1c7838487170e2c1c2438d811a022c1c68bf48de330045ba84a08ddb087c56945db8b1610747868bde8b9b0e3c2e6828f1f49173601681a920a10a662f0821b17bd06f620e8b231fce41f208ec6d30d9a175a08cc0e101be303206ccf3d0c2d005634a8dcb061d001e08e86d30d121b3400a80070a1a036408d81190a9215140de8883116245b42e641bd800e047400a80d9023604643448591037a228c2a4811b1f8e1a244418439117506f6003801501b2046c34488c082331a1c34488be822b1244076913c81b31a24343868d12821a34344854d10a5001e344868b0d1a24c400386890d0e1a2c06c85531545036600a80d8800f459c00a85db000e03663458689112d001e00a811d022605ac0ba8177022a04640038eb715e1001e36986d50d0e1a3485a81bd000e0c8437640078da61b540de86f101b22c5c5748ae504be09ac6bd808115f22bd4583805f0532001c7aa40d984de09a413a825d18262f3459f80d917d51bc66158b03166209cc136826118062eec06c8bd88ddb0dbc84d8b648bb70054344868b112e1a243458a8f0d121a2c552868b0d0e1a24551843902320454225811d0da61a24366868b0fba1f646a28a9f106220bc7de86f10b22176c2ec85cd0dda45b43ce84048de31f843d28f028aaf199c33685af02b214b2285c6d30d9a1f5406842918a52130c2dc409d84e60f9a00ac01513b601c44cf801502ca047404e827502fe31245d78b7301f2437c39a8e1d1359027608e8c2b0d0e276c00a807700e20274344863704da09841398bbb0522307c344868b0a1a2a3a148c03f0bf21b4c335866f183e11346128bd9180610fc21e871f09ce017c0f982b3219e432416c875d1c2a1c4c0498b31092230845ca808707d6005c07b80f901f600b45b28b810522381204ec015023a02746248275183d02764ed86890d16027200ac9db023a1a24345850b11ce0054331855702ca142c4ed8ba10de2239c00a866300d61c1472686890d0e1a2c31b825f04d609c404e85f917c22f0c3038f67225d198e22a845b188900564ed850b0de2239c0b2811d0d121a1c00a8455189218dc305860704d609c42fc8be118962f0c6048ec10eb6198a00ac9db11ce0474344868b002a155e624809d8a1a28c200ac1650a16276c5d0806b0e161dcc38387550e0a393425b86f111ce1a2436a86870d1618dc305860704d609c42fc801517c214342ab85bd013900567b382d9002a07cc8788bc29ecf0b041598c1698af07cc5d5c2b305b12bb63898f1891cf044c36986d5133e01440df46f18a16276c5d08165023a1bc434486871856307c31b85f9133e181c305805100ae30bc5ec8b3117763b0406a8f668de3142c4ed86890d16143422a8a308a17276c5d58c5716062c2c2868af50d121a1c08e8b170c6e17e45d0835904be09c457c8aff00be0acc0f982d90eba1c4c285844d16221bc40498ae48de312dc36986cd01da13ac2738491161a021c1f586f101f203ec5748aed22d6319a04ec8e709d6138c04e82ac98af2eac57a89db0d12)) (q (ReplayFast.packedGroup 6 0x7640ed8c99195232c42909186857332740d38caf053a093c65082b9010600040068c9b03ae076464c8ca902da3d945cc42b9834e32bc15c849f8cb632ca15ccc9d034e32bc14e824f1942033415c8cb50c0e2d7c655849f057e32a40f08b2f196243742e18aee893f069c657829d046a093c65081c11e950ae60d38caf053a08d41278ca10382282214ec0e5193908d62fc81a7195e093c650823518d2327424f846b08ca32cc65585fd0b8a32d481c81a7195e093c650805f03820a747d882b90bab1e9c40e42b987ea093c65082bf195207640f08f84853b069c657824f1942017c0e080cb195a0fac26987b10f5a1e843d3840305720acc64f8ca3194a07ec14e8294893f32740d3824f1942033405f8443088e300400f83ed07ee1474656849f00fe021c0b2815119323b7465481d903c2326c2bd8cb10aba288a11ac5d5049e328415f823519522cbc6f187e48bab17e4066917922a232ac5af8cb30baa00048d15151806e468a81cc085010e328c78fc2971959356e3268cb4834f356c65281a7207231a26adc1a718d211a40d38c69231a32cc06680bf09d616f46ad8657196a45441278ca10566329c1278ca1019a032c1348c9f03e63c7c16c515182ca3274071824f19420acc0e080cd017e1d843a781ef079a329c654817f03c2326465885211375356e05f824f19420acc0d38c6900fe369400f802f193e07cc6ad915105b1356e2fc8d5aa31b069c59b8c68834f093c650805f0382069c659918d195207740ec81e1165e327464c8c9b1ae232c406e808308ce46c48d28d8f0f82329c28e82711e8a329465582b3006e39428d2c1a71966463465481e119622cbc0ec8c9d01ba119c8d88c9b0106093c650805f03821c2c37a8c9f234a08ea8d8c4b3095e32d48d98caca34b093c65082b3236146360d38cb3234a46328d9c3f51e7d46968bc91b31932327406e81df196207041e691a50b8207ba8d2d1792366326464e80dd03ae326c04181df1962093c65082bf00be07043a4874f0f4e436c2fc91a4a36745e41278ca106460afc0d38cb3193a03747858b6b193e46c61338ca4834f069c879c0dd1939378e7118f2c834f45e40d34b2f83ba36620d3c1a7195a021c59785d5849e32848d58cb108be3cb43828e9716b6376465481dd03b2326464d85211ae243ca0d3c24f19422cbc0e081a7089611848bc8cab1e5a00dc383870d0eaa1e148d68cb523460acc6528de30ba9468e8bc824f1942017c0e08e510106326c0eb81d9234546b61608ea89bc710e42fc84611956112c7f784db0c4a18847fa8406834f0fd41278ca1235603340658b21163e300437d8d910bf23ccc655803708ae01a43828e4d1c8e328c6cd8de309fa069c8bdc20705352cbe06680bf015a46ac65884af195a2cbc2258457225a32aa597c0ad165e45ea8d5c24f194207040ef81e119323da465451a39b9632a2597ce4d067a2d6c05c824f194246ac2fc8e4705b208f465181f100222cbc64c83231952078464e91a319612cbe0e080cd0196075c0ef8c9b196212bc65683f5091b0a6c2468371165d46ae5ad80ad049e32840e091ab1952469465881df19323da67b48c9ca35707740ec81e1193a32646b88cb10f8212bc28e8fb11959469605680b9049e32840e080cd0b2212bc65683f51f62372c0eb8de2849f46ac8bc824ea337038c64e424f994e09748d291b116b646b40e081dd03b232646b8824f028632d48cd8d82a3631c148d591b11966096c12a8ca522ba327a8d8d1a701be275a8d6cc79235946be6ae8caaa35b327c8d3918f18d200d419080df00ca1c145ad91a50fcb07740ec8c9d0fca32628a7d14f196537f68bc8c69038232740b78c99194e075c12e826f19363284652808300be0afc1e680e31bf946a612f8ca0849f46a464e824f02da46ae8c78c68a353463c63491a502da32728d2d1a51939469e8ca8ca4849f463c0f08cb10966076464d8c6901ba093c8d051a5a32a46923f2c7e519354696652915998d232a41e682b501ba31e48ac8c9ea32b095c6534f17a32a3c5a127cc6901560b0c15b8ca9194a07740ec81e1193a32646b88cb102da093c64f803500ca1c145ad91a38a421f028d0c5211bd9467e40480d10592467632b8ca4a337184c28e802b23331314224519783ba058a8cac0351f95464e1f5847aa32311ac659518f84ba329a8c6cca5231709c46534af395e6051a8c4c6591969461e0e8805d0646331c6ff8e911d36004411f4cc7801a003c6634ec7810a07dc7635185996a030425684b3096232bc6588cad0872366c2d38d6ca30745f40f75085821242128c0cb01196945fe1eb87e6a2fb05940b6815b19312066158915910323aea8bdc7051e5a45e60bc8c9c968314a4658479d895a32ba38ec79d0b750a161be81e1098635f406982cf050a32940778dab18d2327c0b6871d19422dac1908b41194d1c76174871c9f97329c1288c9e850b0df426181e11afa0a14656856f1f950a1602e816f050945de28e82c101e212dc4dd91770bfa45ba4ddc75d0ec2399437e8d8f028e050c191800301fa35c46538ca904d207646be8c9f1376328a8bbcec122eb3a5464f517180220b62841c0ef01a101ce03991749e9b0acc15c8ca51e9a328a039c15316422c7c0398caf22ee32a419c833f16fe3552039c17f02a612a42568cad196a) (q (ReplayFast.packedGroup 6 0x17c24481071936020c4f983e518863b9c14e8caf059232a41628ca306e604241c480cf005211242218d9f08ce32c465986db0bfa279a1f2c107193607341668ca5059232a41628ca306e60b1c65081f713e6399475d42cd891a32841f28c6900b6041c64d81cd05a632a41668ca3233603dc1248c4316f90f960838c9b039a123465082d319520b346518373195232741e6919b07ca094c64f448da33612240e680cf020e326c0418029091a32c4259872718d21d142fc85fd2322110a3a2d19b1db645d2393c489020e326c04189f3039a033c085810900522c8458f864d0896362c38ec45f196519367a58e43235a17e401b8cb316be32aa246c029091a12b465785290996185632b8cb2891b466c0e680cf021604240148b21163e123463486570cb232cc65784731b15123624481071936020c4f981cd019e00a42948449088217e42258f4a8913041c72441cd993a0734656876b196a12240838c9b03861c740e68cad004202c432680d101a61854650805f010627cc07b8029004e08ec3a28ef9091a328a38ec1cd195a1dac65a864d0c2a32840838c9b010604244f980290bf217f47d884431966367c5af846708d632c46558caf0f5a31a20e6c76b196a12c401080b10c9a034406981cd19521854650805f020e326c041810913e603dc38e81571b3e0f246588371039e38fc753471d8ed632d42588477004202c432680d101a6073465486151942041c64d810b13e603dc01484490bf21c9c38e8cb08ed71934325472780be020c0e787d104760c843a283c906e23a9a326c61519421dac253805f020e326c04189f3098612f46588cad039e157439383a90c991dae14e8cba8c9b129c23e41cd820e326c08480f7004e0e7c3b581cd0e8a193426384c1196232b4753837318bd19363b5810b02122c8458f8b8b0c9a1daa6f5cf85233136962949198839b04243b581071936073404189f30c2a328402f8da50476129c3b0839f004e19342fc8e4718bd369601080b101a60a7406884bb195d1dae01080b10ed6034c14e80d1197712dc6574c5f965e328a621c109020e12cc2588cb1195a367c7d8476b996a041c64d81cd073e1854650805f021227cc0138b2f194607dc1b9876b1d75122608481070052008405884a7096612b42448cb1195e13746cf8ae68ed7020c4f980f70ed639943a28ee7033212c42ad8d9b19592cbe14d8ec5052918567f3810b0212009c5908b1f049a183e30786150d09288e1be8c9a943300840788dea93e727cc50c8cb5056e469a50cc4c513e60abc72f49f3855e32841608cb50c96328416084c5196926ee1608cb5016212ec7a647ad80b616fc255829d0f4e1eb43e644cb88ce2b9a201c1c519390fe625684b1195e310c65642878896171414e8287196212ac269428785720a1c8c442b98cc232ca143c44b0b8a0a7426484c505b611ac3038b5f18d203d4655817921ba1c2c387874f0f3e0a1c0478e3b162a32ec0f74287853a32b425484d2850b131405882cb210620241398cb2849f0b2c75741a7857a0a1a037d16f00de0fd465683ed19560fa40d38caf095232bc227829d193a171426987b10f42100c64f8265046b198465241a780de007c078807f034e286464c41a780de0fb465580b108a63acc261802501e20344157801f00fe18641fc8c9d027a0614134826f06ce0db42f98ca513e6295c51883cd195214cc7868cb5193a071412e82691942327c4dd8ef680df130c0588d8700de3284309860b196a32cc4048655195e03c4888406f9b0e32740d38caf00de093c6598607196a0b0411a424f80de069c65784c3193a02c44048235055e0acc8418ca4846b361c2fc84c3088214742948c99038a08d4654829d1df237b46518285193501be0d38caf193a130c220852919320714291851d1b0e17e40588b21163e02e425684a9196a32b45c5808f046a32a458a82d715e60c841e4806f208d08d61918f572299069e64e84c3088214a464c81c50a3a361c2fc80b101e2069c65a8f3f1e1a32cc6548809064603440a382d10e76328c70a8e92834f327464c81c522ed02c60e0824f1942069c657829d046a288c6348c9d016232c40ef81e103b632646548c9b1ae20afc1918083165e1de426582b8965f02c465881df102732643f2c16f193902c65118c69046a112c0d38caf053a093c65081c1019a02fc25587e502ca369403f8c9f003e012c2218cab0bf2113c0588edb229d1f960d38caf144631a464e85c309560a741278ca100be07043f28c9903ba075c6548c9b057e020c11d874f102607ba3f2c1a7195e12ac64e823508960a741278ca1019a2cbc0ec8ca9057e0c8c3f285f9088e300428e8cad010e317a597ca2318d2093c6508b2f056644ba597cc9b034e32bc255829d2341288e11a81a708b632ba11ac1a7195e0a7411a84ab1962288c8d58c689447093c65081a7195e08d42558cb103c232a40ef8c99064632740ed8d71053a17140b782b990263c4a11ac1a7195e0a740e08c9d046a32a40ee81d903c232646b88cb10b8605bc29081430e7a1e7c2694235834e32bc14e8235057231a40588c9d049e328402f81c1057e08ec3a787e51932077c65885c3102637f40f74a09803e01fa409c3cd225d1f961278ca1034e32bc14e80b103820afc40940b1834e32bc14e824f1942020c0588c9b03ae) (ReplayFast.packedGroup 6 0x466c16b82d11952328c0428e470eda17e41918c991b4a32c46ec80ad98d202b42308cab006e112c034870b0e9e1c1472680b70172119c659880900de02c42598cb5022232941248c7919420a1c16b82d11952328c6e5876d0642056c64e8165053b17041e681ee850f02c42338cb3101212bc656824f89ba3fba124c11108ce12dc775827a822303cc127410f9dca3282085c10d0162042c1658836821b01bc0118019004a2024659860708ce3ac2085cc9d18d232940868ca1021e042c634410f993a31a40868ca1094e184c437410d821a05b405680b7017201bc05887b91e16329c1908ca90fce0f241e583d906e2043c6b88c9b022216f48c18b010e9e05162fc90da822302dc25385b91ebe14742ad8ef50f81043e58f90b51ebe159c740410d85aa0b5c6508f0b1951042e0b6915880df043c0378ca10c26182c65a8cb3232a4672037c10b1932100c01480210036042c64c810d064632a44f9810f0bf201bc0a28c6904920c840588ca7050e32941eb83bf208e21cc657829d1df2328c62a8c9b0222020c28087d31e9607cc2258c9f1f7a1102143c10b19320514634806f021e17e44f980f70052466c14384c5193a05b486d8d8f02861474220844b10163d2a143c9f300de043c2fc810b193204341918ca9049232d432b8cb3021e18243028cb5021a0c84014801b0042009c0588b21163e196465784cb1f6e0f22124c2c9059e3294651919b1df10516086810b19320fec16680b1021e01bc0858c99193a07140a28a19195e0a742fc8b21163e329c137826904ea329464f8cb31db6195c0418cb5193618443068dae828b17e41648249059e32946508ca323363b1a037c14518d204340858c99050e01bc1fdcca906460b368c78ca080df051463484a7021e00a401080b100de034416b9185196a35543ce406f80f603c40378caf095632c2143cc9d021605bc64c4145821636640a280ad016e129c08785f9021632644f980f700523cb422584410a3a050c6c790db1942182c38e414580c2129c0868321021632643828e4d028a32bc25484ad095632b465a8cb107f6328419182871952329c8bf80f4828b00a425380f7016e042c64c870516b6050c28e8441021a02c42338cb30a4232c40a28ca5059a13842dc42cd8e0a3934253810f050e3284309865719690a1e08785f9021a042c64c80b10646391c11fcca91afa328a0a2c10b193200840588286821f042c64c80f70052043c22484430a3a08fc657846918d236640a280b7015a050c711876a828b00a40878443047e32bc2348c6908c232ac01b810b1b32112c224851d193203dc0a28cb103a6050c6c7870b00d5051611f8caf021e04340858c99004202c40a28ca5050f2c640798ca91e7a0c8c65041458052043c221823f195e11a4634810b1932466c2018144847f042c64c8403047d0a1632c9180847f00a40878449021608fc6348d99053a110c225851d193203dc6f18142847f00a40878449088614740858c9901ee11ac3f28c9d1966071432a8143196a1cf4142879f050e32920a2c029021e110c22584490a3a042c64c89f301ee05140a18d611b1e0004875414582163662087c10b193227cc07b84a7098612f425b8cb1195a32bc0e98087053a043c4098d60821f042c64c84c30a4232c2086c10b193227cc07b810d094e130c25e84b7196232b465781d3010e0a742908e90821b042c64c89f30052006c05884890882110c28e85f9021a32bc0878c69143203c464e807f038a09240b28af31941043e0878ca5233600a424484430bf2110408589f31b3205146c7870b21b6328430589d71965043e0868caf005212242218441004202c408780f310e6093c8c2410d8052122422185f90882042c64c89f3053a0434658874518d212340a28d9908b6329439d8d8f059a38543858ca100ce001411f47458fca01ba246c0290912110408581451b1e366422d870b0f59043614e80290912110c2fc84410a0214740858c9913e603dc5908b1f03a612ac7488083198e326c650810d0c1d1226085844b0912363c385874518d2123465082cd194a36643d6d19b1e591de687f8cb28ed7119c2308d9919663c3c65543fb8216009c25684ab196a32c46c183051e060fec08842cd8162043c16383f9059912363a28c690912363c385873b1c2a112c4f98727091a3294056810e8e8b122439e879f08d232746578287194a043c1429168891b112c4f9848d00d11c9e876848d800a08da244c10b1932100c24441458216326407b851d1b320512244c10b193203dc3f281408293202c3e8410f8216326402e89f301ee00a408782cb058e0b241628cb5194232a465181d1010a05246ff829d195e12242338cb30bfa3a4c70a84690e7631a46cc8b9889131104221851d0bf23a3c7138e92821f042c64c89f301ee00a401080b116422c7c06888732106034c6578c69193a05b40e281410ef2363c04180010e16326c033810d021e112c22e8d8b19650f968ca8ca0859b397c65a41499cba3a6c0a489651d2507361918236821727cc07b8029020e326c04181cd09120b3465a82cb05ae0b4416a8ca51952328c650919b06e6017c0858da5196237ac6568ea7095e38fa085c2cd196a042c0848b21163e2e2a166c1cd059a329416282c7194632841f2875d091a17e4723448d839a0b3465282c71942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328415982b918d201bc058816302ba0c840b282850e0a393411b823d000a17e47d88993195a11ec655428583aa07dc65782b918d206ac8cd823f1e5a32ac2258f3483ab07dc65782b918d206ac11a8ca1233602c40ea8ca91afa328c14285f91c8e3934382917913a90a160ea8ca9049207dc65781ab053a32640e9828519610a760fb8caf021a08d465081ab23360ae463485291962116c2df84cb0f62134a0eac24903a207542b342498492328c04681f7195e06ac058829d01a20b448c4429d83ee32bc0d584c5231109260fb8caf021a06ac11a8ca105660ae4634919b00b6021477c8dff0bf23a5c11f8cab07da0924756918884930ae463481ab046a328422584ca847f00dc228913c83ef04340d5823519420acc15c8c692336016c05884b703ee0f6440480d105a2328c042823f1bfe3be474b85f9174646ba11fc1f7096e02c41ec880901a20b5c24641f7875e07dc2fc9149047e38f42948ee083ef0a7465684b7016208fc2468d7d194608d465081f7021a06ac159806f1c8e1d747328efb1d760dc423e855b031e092211fc29d195a021c25b810d035608d465082b3233602c42598ef909b208fa259c1ab046a3284159919b053a32b404382b918d2043465a84b70c9a12cc65985f907f5136608681ab046a328415982b918d2466c02d806f01621f4c3e8800506420c8c72886db193112ce65a86570355123626c8ca8875f32d40d584670c290a7665a810d035608d465082b3057231a48cd829d19520ebc7d88c010896119c659848d1d5214a40ea8cb0875f08d40d58cb5053a32a425b810d19420acc15c8c69233617e41d7844b1016193472a8d9a875f08d40d58cb5053a32a40868ca105660ae4634919b0df614748c38c990a5232c40ea83af1966117c75443af853a32a437d810d0356466c11a8ca1056614748c38c990a4a0fd425b82b918d22c8458f8d8b075e436c3ba89e2875f01bc058816502b60cb4653429d896e0ae463481ab046a32840588d7d233e328c6598467180217e41d78e471956393401b870508aa43b2086c1ab046a328415982b918d2466c05884a7053a12346cc8ca91afa328c2598caf021a1c7465a8d5d096232ac6568037180201942338705196639342fe8e46896712cc65881ab046a3284159919b057231a414e848d195212b42548cb5195a023c58a471d8162043465a84b1195a1bfc25381ab046a3284159919b057231a414e848d195235f465185f9230a391c37d8e4d0e0a1daa086c4b3196206ac11a8ca10566466c15c8c69053a1234654810d162912ce0d5823519420acc8cd82b918d20a742468ca9016212ac25984af195e32d465682d70dfd0a7615c8c69035608d4650806f01622c8458f829d02b6057419085250a5232c425584b3095e32bc65a8cad07b204341fa86ff08be0b44651876d1c9a1c148768ba3005e32ac47d8f4f1ab90a7605b82b918d206ac11a8ca1233601bc058816500e6058c2948cb1095612cc6578cb507b2043422f8725099632a43a6829d1939184632c8cae8c0b00d403487050eca353211ac23505aa32d40d58c4b0c2916961f6802c846b08d465780b1096e034401288091966182c2338b74846b06ac16d8c4b046a32ca0d5c1ab19490ebe236912c835706ac1d7447b88a20fac89e87050f3611ea166d17d19390a1e3ac870c83570f941438809016217f40d58cb4850f169465a8809057231a405886051942184477e80d119460b341648e4719521d84726878d0eea1c1414382b908be31a2302c5a50c0a32d236dc16502b51816163880901621812143cf2d02ca0a1c6cc4611901202c4067860590e6195465745a5901202c40d545679682326215cd12f057232d459b861485732cdc6598809057232bc07880b1096e03448cd82db193a0b4416b8ca9079a3a543ef42b9966e0ae226ecba9078512268ca8ca50986196465a82d5091113660e38c9c89970acc8cd806f01623a5c74d8f2d0e4e05946cc832102b5123664c81d11b95122632c8d5a87f7115465584b716bd0f666538cb3235232cc1d78ca5194e32748cd80b100be0acc13a826b18d2327c0f9817916d61bd419087050e1a1d9472686ef05b20f6423c85f919522c0440c8cb11946093c78f43d985ae11e465443bf87da26921d7d18b19650b368798c68850f01bc058815d02b61474294832119621b6c73485a5075e0dc42ad82499bca326a05cc467196620242308cab18d2016c0588ca1137602e46568249196a0444652827f17461c141438ca9193a466c02d806f0162071c1278dcb196214a45ce42878162119c6598809022232948cd82d709ba136464e824f19622c0421c8df6849f07246ef4249817232b40438ca1137631a42308cab08ce32cc404844b096e02c4258824901a221cc069827f0c9a32740e381c9038a070c6548cb11932326c1988c0a849332cc65085fd09620fac0438c69006e02c4060919f1952092465182c5194a466c5d1864d0e0a07447268c99047a0c846224249816207dc723875d1c9a399477d87051d763e04035837106e6156c6cc8e05193502e66508c6908c232ac01b84671966112c05c8cb50bfa092430a8ca5058a328c7238e4d0e0a417464e424988ce32cc40480b1049d02e61fa846719662024058824f18d2119c6598461195602c44048111194a2e8c3828e4d1d2e) (ReplayFast.packedGroup 6 0x259c1648071030e09da19ac94d12b90cb630e8a52865701f43168280861f199c3388d9285a30d8c56942cd977217ca160c4f509f242ea15cd0d3200a2ee47388da8853b0c3c6db8fcc850b107c79542498d9e129211ec393220a014c1a64237873a06e20c3c0530092061a11ac2f906a23e320fcc399043e2d9a0fbcf3903ee15342a98a8c83ef3ce455a8f390a8e2a4a0b4ccd3198a05a464241d583aa22dc44d852f114d07be1808a1e83ab07546c6889483ab15147c541b78dd238620d5c61b1285052665f89b8828f13d48ad41458d8a3af41e241418826451a087c673179504361cd8bb0821707842dc40b987221b1487740b18d0219cc1a140af84462872056c4952035020e42b8863074a0eac4324073872e0f8a037c6cf20e500be0728b5c801f0e4c1a6400580a2270a000c001194246540024001994e00044dd8caf05663294138849e800b329400082b519520ac465182b7196a0acc6508fc71a95000600082b900de043407a802f195a32740078c9918d2001465080730e0a2d6c72680b90df6300428e85f922e21f02017c00f19320ae425884af005d01ce64e80051942003c64c82b918d205b4037810d01ea01cc069806503aa1dac0018cab1aba3d142fc851d21b6363c3e040059f96003c64c82b918d205b40378ca500e6043406980c101621bd4382870d0eca1bbc0418ca308f20014654408380de32940398d3f1a960522037c073000202dc0078c99021a034c06082b918d202c407983f9195e327465a84ab00de05b46588ca1194e45fc7728ca880e700041908073194202dc0078c99021a034c15c8c691b323892039c321016e003c64c810d01a60ae46348c79193e01bc6578c9d02da1bd43828b5b028e14743b18cb300e632d4309810b1b7602b46584073821a01bc65780f3233901be25584ad196232d43098488805f32d40858cb0800301cc0078c9908060002002c1f51031000601780011942001408680d305723c5c6344005821a01bc0588085010e020c6518cad193608041be87371bca15a44b14001801e0ae46348d99021a034c0878ca5015e0f2c0db810d01a60ae463480650282000400240af805e02bc0028141801e3b82002c10f194a003c64c810d01a6030c15c8c6900b61e9c6ff8e5113ca1c1474d80050a3a3cb416c844b0c7902be0078c99021a034c15c8c69010a020c0578ca319363c9c712410f805e003c64c810d01a60ae46348c9d038a3894653832107ae043c04280831ecd043e0078c99021a32740e280f3195e034c15c8c6900b61e9c38281aa805f003c64c810d01a60ae46348ca903a232740b6810f234e043406982b918d2016c0078c99195207440a28dff1d3639743d387050282030c0ea8cab005e328419187d1039a17e40088e8f0a3a264a017c141001e326465481d1057231a402d810d01a605143d3870503aa32ac0f7802f006a327c0fc810d017a01bc2d241ef8282003c64c8ca903a20ae4634805b021a034c0a2806f01620b3472841d5857231a401b810d01a60ae4634806f01620b3403241459952327415c8c690002003c64c816d173d05066548145194207540f78cab00de02146518201010e32b40869103193e0034190800f1932074406982b918d236640a08e230de907be0ea800d00020c840078c9903a2043406982b918d207bc65280f3195e3274228816d1c06019a0f7c1d5001a0c840078c99057231a464e83cd0eed07560078c9903a2043406982b918d2016c3d387050e9207bc0ea823f195507be0078c9903a2043415c8c69195e03cc64e8ca5079a2fba0eac00f1932074415c8c69021a034c06180bd00de2c8458f8ca706560cd40ea8c9f006a390c22e877883ab07e46ac4145801e326465481d1021a034c15c8f6918d101ce409800f857231a464e817903aa3934086814500e62c8458f81ef06421aac0fb8ca105da0ba43b6823519460c0400782c1196a1ce42928684801f07dc65081d51c9a07bc190876d194604340a282ed046a01cc355823d193a034c15c8c6900b62dac11b8c9f001e098c3d38f6b0386288a11ec10d028a03cc657807309562d0211ac1f71942075472681ef06421db4651810d028a36ac64f8f55141a32a20fbcfe703df05141f280b100de056c0ea87bd021a051464e80f3195e01cc28e80d301820ae46348529031632c40e485a306ce098c1e3806d193e32a41d383a516d50756382810d028a32740798caf01a60ae463481ab88b63b4a0a2cca50356328415982b918d2043406981ef08b6117c6578cb303aa32741fd874f02f205120f7c2b918d232940d58ca109961d340eac0730a5232c465282b918d204340698c9d02f207242e081ef194e0f2c1e68ca9066241920d5c06f016206ac7f3815a83573294039810d01822c8458f81530a4a14ac6eb824d1b0605263058615196901ce03780b102c6057403981650642043406980c3057231a45908b1f029232bc0798c9d031632941998331066e0cb46508ca912560acc0e385f91e11052603780b102c605740398321021a034c06182b918d22c8458f845b0356329464e818b04ae0cc419b832d194232a449582bf038e17e40a441ab8572132408682db01e90436124810d098638f2086c1ab0492043464c81d11952072c64d808b03a632c458a8cb503ee1842086c1d503ee32bc08681ab046a)) (q (ReplayFast.packedGroup 6 0x1d6a590c68b20fe143c3e94b1f8052278c4db8b6695e73e441524ae38d9a1b541f34ad38dd21742503ccfb0b8a34f2500ca071dc62802503cee908552806774842893df27bc50385311401093e2e1824e8a0b2b2c55d852f154507de6a1851883ab07dc0ea44058a1a010420245038a0a140a549c589046d140e281802c951b071455f4a71a1ee42dc032439987322dda0e6c1d106463d5c0e64a53811a3dc240ec5210395093e25480e5049e2072523c0bf019a13aa522d00b1599290e2ca8593148529063458b2a9473361c6bb4a2b8b8216fc67c4a23824606d250fc3c11a31286660086a70a5928560da81bf0b064262032c03301ba05cc03249f3810a0ac46ff49e781e613aa443c51d2092293c29d888693cb1cf457149e3869e31624ebc68309f213ec7da810c8fdb1fb46de49d5a092229c5208551156927160528fe080ef01dc13b49c387da361a4ddc4f517ce049c1f68512854f081c15349b996b6437a2d5c5ab1741207e0b78c6a868b0f141a245ed80ae17b440f49a7842a088401649a5818e0f124b6c4f5184d0dde1d0837692cb0d6c70849638c623e6a43cc25d06950aee15f82bb19fd1da6158876890e321c443c495d8cee19bc33e868322f504260849196826713445384127824e04cc01647d183861f422b3c1c30acd11ee01b847a839b0afc0e64947838a2e024a2c68b1661215e013885692870e5c7d9493b907e42ba42ac6c510a924e622e916a926f03cc39d45c98dd230d2187c587061d12662e484988ddb0d8c376493381be33aa496c0d522711306018914a85171304145492982d643ea491c355220d1cde0128736924315fc5da491f89ea455a465c1d71c09226e3188b68912b13143618d9b172202ea449c5850a350c761cd831c901b03e4406487f8722429a432c305210d218e1ca90ca90af006c4b648558d9638ba117c589045d01b60bc806c8e6f00647c7448b8e6e122a40cc5871cb1204e181901090170fb485047e59472291c2cb8a4489431bec7a284a08c8f191c13f47df88c228523e9c0531b851f4606b81ea8397072c8a147ad8302280a3cece5d1d36459c5cc4763896a44b234dc04b08de039c24b8811044610a421283f117590f6e0ec8d7c87ab0f541ed86d8862f05bc4e242f1826e04ac2f141bd8dce0c5a0d5c3ed1c5504f60d5893b027a25140de8545126506f61788937125a051c49f413d837a04f442a41bd85e224dc0d5893b0aa2151c34d8928827b0bc449b81bd0d4604f466a41bd85e224dc35181ab127624a42a88855027a1d8c35f413d837a248c1ae813c85e306ac49d853b10aa14bc499853712521eb480a41bd835624ec0de89370a7225140de89370f3a30c449441bd85e224a40de869b92662c4c49641bd835624ec2a2854703790c9e1cb85f285e306ac49d854f0aa206f60de8944827b247c7e1813d1f86251c48f8f7d0fe624fc3cc83cf119624b416d839d014a3e6209ec9470d3606ac49d85910b2e165449b89390d8613f43e887950f2224fc3c18d450d123c044a186a70bba1a141788327027a14b23e8c1ab127617041e847bd932611d23d6c417127d1e760d5853712751e3620c85168eb718c462741bd9c0e21520d5c1ab128a1d6c49481bd180d1d6e0d589450eb61e741b6878d10a91e760d5879d12891d6e0de81ab128a190637286bc837b06ac4a286a3126e06f40d58945128e1a844a1863b0c8a1a8c32089370d4a247c3ad863519ba1b0409f836d10a91d6e30c875b0ce624fc7cd88ca8eb706ac3ad89448f3b1d8c88a41bd8a3a06ac4a281bd0d42318a3c6c53f126d1d8634c83a31cf23b443704641835625140de81df0b12190408380ff0ec216240d589450dca1a1c36c839d11951d8636581b88c8305745e8816285c71ba42c48397187606da15cc633057106ae4a381ab05c512062c485d685c706f42c887eb073e190449083a312461ba403983970b1206f43b088cb125a1b0c17180a5090207940dd46418d8a1d840de85910c8218ec4a187eb0c72248c7e1902f127d06f60de892c8ef310543bbc6331f4106f661a893f1196088c0de87758c6613620dec6e5128a24a40de8549126506f646581bd127d1db65ef867f22b51dae26d8fd08ec324fc34488cb0ec2364a0d5c1ab127e02bc46547638c6224fa3b0c58712590b3610c82cc8eb318a43914745872a0b9c7f5473d8c762b822c0ccf319b205b464544858b02121420784a28e7712ec27547398eba1c4c04947378e6e14f444947378e6e15042a68a2a8e6f21f4299887e860f0c1c4d38a2f112a14fc54647278bba400a38eccff06e6340a36dc2770c9b0b4c126431787260d8418b86770d7918f627a8be70a26187602a83ed0851185601e840122560252308c35d1c2117ce17683e68b4b07140f545a382ea2afa2cfc1751359159e0b990fc89b310542fb44cb9cee055c6d144b38962464a252cb7f0881127e013802b1fe62f14215448d862a3622244c6e91d0111f625785c10b3d11ee22a8403a1ea3a6482e43fb82ea2afc70f89ac87f303ec39543e5837601340dc43d984863e321d7c1051f9d0e9e2d484b70b9d0df61ac81530d56092c2cd83470cfa19bc340843d12ce0d460388188869b2dfc22243378d1a242c8488684830f1a9c1258dd30682054c7a886830cfa19bc340852d141a130c0f0843d01a2) (ReplayFast.packedGroup 6 0x15344be49fb86be27ea530caa90a8a2b3a4f1c95313c527ee09c839b166e0c6420c84091215272e098818a8f7727ec1d089ca842f04d411282170f7504d61cd8b7b063e04d448547bb87362ddc485831886570d9c195431d863a17c434087ba843b187c30d8a59154e02bc530410d8b1a04e4851810d0a2a13ec10e4aa791e2186455389110bba42fa168c22705a12ba63458bb0954f298405788f90a9223aa530c61f14a928962aa8549112d245e2f186168d530e745d9443781860bba197c281065e09ea114c50114d1053e354814f0c3608a421b82290c3e186c354814f0c3228940a7861f0c36298452c4437882e1ddc21b8916944b107420890bd1449298630c8f068453187c30d86a9029e08a45308a58953b13ec10c4a618b1a2ba2402c2830e891aa6354861b150a2a7430d814f0ee31de448b46a9900a053c5308437a05e1864354824b098a2e4444a8809207e1dc421b4a61829e18642ee880514c242ea461c5890dd2369a402c14f0452186c402854d154d20160a782290c36230c0a98359100a053c1148a9d8c36187c52c42298d121774817843d112a2a745944219845208640164b299012186450e9005045200b258fcbb514170f8461c85d0886f177435486890c2e10dc5054ad78182033c2744a0b8d5238c45c88b7517090f4e1e98a0a952f13d42d54a678a8a14cc5334a7f882e4052534c6ab218529861f685ee94af1074608915a947b103c2f74a238bee103c5e24a158bbe28e216bc2d722ca2a3a4f1c8b10a8a225a4dbc409136525062be86d887cb0e5c81840a787ca029c8a048fd8d161a143648514915b1a2c36184f70d09220e1c1802c90db011c28c4813a01e2a5a1ddc3bb077a03423b0c3ed204d049e2c584f91a86049c20f851a8d2316e40ed85788707455428a437d923e10a44b64351896e12920c3c359030d053e1a8861b029e1abc196837d1176153453f43518d5e0d440a7861f06fa0e0c441824b0d22153451846918c3210f435588090d1613d4727891f05e2259c44a8616870710e40a7437d82a60df4836832c86fb20241be42d78a8214cc44b414f829e1abc196861b156e186c1c1835900fa062c09882d68707150445d42d78a662a7a0a7c351121e0d4430f82d7029e1abc5d1835105ae187c0a783830d2215048348a688d23150454743838496187c3548809112e230444188a310ea1a442198813115a16643b0886d07060e7c37087f30f323f023b0c5990cba1d82409c68b0d8613dc47e8813045f04dc4d9414f8c320d6411782e3029d08be1178a3085af153416b490f86a60b8a1c1c30113c60e0a16bc61f06a2202416b8353036e2dac16483b905da034448784371105243e1a8835316d60b9c625890f0c3e285447442d785ae14cc45142d78c3e0d440a785331479053e1ac824b0d52202430c843300fa062c0c4894104fa04b4091814f11f6178c01687710c2e07ec16b8a23086e21cc59380d10b9e069482c435186a230ec30d8ac708720d447fa89b7152d278e84e834a936f3f7453b490f8d5239d41cd82f91012278c58f834f16ce092c4db8343068e10f47dc48fd8d161b0c27b88130a2e1064209840910ae00b21a8c3511cea0e6c30d861f1012278c0fc8b67136e243c2198fd886a30d4430d8c5906a2187c52b435194c223f430d861f0d5e14e456b835506a228f450ac24b0d520e5c1aa861900fa250413e82e7165219fc33c86810cd61794058834712be3dec0a5812d14292ca61aa861900fa2504172824b18850d46125880902a60d4488b4a618c36298462c861b188a36e42a28a9e83ef04ac0fb4a618c3e315430f8a57049623f4594834114c2151429c8bad151d2ca630f86af14462f2c2a14a238496202430c843300fa250413e8a0d05923b341778b291446269a47ec8fd0c360d6462f8c5894ff2a7c5898a7e98bf187c47e8c5586b2295e3578a570aa614e421c88a291fb186c47e8c5518b3154c45d4c558c361abc29c8ad795ae36e455b4c458a722ada47ec8fd0d520c0412586c5101215142a98539112e228c2c6916105e22f9a47ec24b0c3e3d44622824b1ea21aa418083470296202430c843300fa09f44d3853911f9312e1d883531fe1311629c8a3c98871aa430b84370c952196432908e9877187c5244c3586ce0b8a60acdb30279059e0b3903c980f16142e845878b0e175a51dc7e50b2a166451d4bef873a2f5e052858f03752f2e5248539147a36e47ed42c1907e0b02039c6e900e52ed637483e687330d7c3768399043e0b9c09a8281128601fa171ce5305c617225d8c4f51e91295e52b8fdb14911ea617087a885ab030416a807f04f52e8e52b88830a8228f2510c541144108be1178bac97170e745c54b9f81de01fa4ebd09d03710b062c6813913ae1452117c67f058106d62c6822f175a04c482985d70ba2014424b856d03692b161768ac4973b0bec1b18c28973304bc6264b8b814a0aaa4eac3cf05060b6c7394887910e27525c0cf7517ae0a3c2814b7d881a439a5bbc1351eed057607f815c96eb42140ae4b6b8dd20e5c1f3410d82720434341851496d3440433a8cbc96bb393438290ec836b06e45ff81b4885f0e742174b419c46072a59bc1390736145c34183189663089c13b442180aa1082149c68506fe0a4a4aec2cf12b92cae31784170d721b3c60a475b8d46))) (q (q (ReplayFast.packedGroup 6 0x16a42e9413582520d7c88791051cea249c4b8835682530d7c094822504562fe473383ed02690896418812906be0e4c10b821f05ce0e64015831e82530e341af89110252003c11283c3005610f43268b30844b0e341af8911025208941af800f087a0b9411382fc844b0e341af89110252177c1c982671bd208942fa431f87be09dc3058636845300a411441bd9b0e110c0de852c85fb398c13e82fd04990896112904c85ff0bfc22f845308b2323217fc2ff08aa113464a42ff9922116c69d41bd819a38b2007c1bd001e23541328273118d003e1af82e30e420d7c0de8393001e0c7c18c826505fe0f9c1e1806f232e221e0c28eb68e4304bc3b54581a20a1c241e443619eb216020dec88706c21c840de897184ce2352443c35f110e0b8c3b5496789c61bec25b9042910f04bc7fc44eb896e13aa3fac4d1111d0e361c687f48ed7221c824876a91c316146c94133826613447c448db82e233421efc6e71ee60f7a46ac39306c21b9c1f348c786c239ac33b8e62916f015421548a781ae38da451c89b12210a1e57983e084270a1c10947e5896e279a36dca3b0fca290c52843df8db60f7a43bc4b90ba120a62618f348fd7094481446ed8dda1fac22e844f19051fae64484511a451f8e37485f28ed71dac2a88537114d1dae45b853f15691da620e84e28e7307cc39c8baa8e07033c742452f8e0628fc519852f14991c0e3818fab0a622aca381cf9715311bb66948c8508ae347a2edc6350d81167635083652045158e3618583176515865dc88fb1cfd13ce2aa853d114513c64b68b950b4e3ccc2e743cf89ee11c41f785788583178c4b341b5885e2e2c162917a822f045c16084f1079e06d44c184f311aa1dac2a4896e89e7045c4bc44f1822e266416084f1131a36e42a2898289e3045c29c8998836b36e40da43cf822e26821bbcffb12fd045e376813d06ee167427982c1043a1da447083cf11b61a5410e86b10fc61e643ec87811a8a1f6c38182f31b9a044c00a820d0bb616240b283911d9e06e40c68905123623e42788561074a3f344f5905f0a66158c08b808707a20adc794476986ee23c22cec59d0ddb1fac279459d8b3a0ddc09e821d11c20f3c46d459d86ee08ca279c37712210f3e34a86b10fc61e643ed8787002a0bcc6e6803f074235043b483ce86ef1a54160821d0d621f6c3be88c7189a0b043768695043a1ac43ed877d118e1f8c3cc87d91a8a1c0c3c3816510ee2a4c2de818d06ee20ac41489c9034a29cc2798db914ca2a2427883a51f9a3df42b1859d20be0f4407182b7132913ce16088770dda1a5410e86b10fb61df44638a930f0e06341bb89c9034a29cc53684f3151121de16088771b7229e42a28a64918f044c0978c1490ef1bb434a821d0d621f646a28a791512404c53646ed8d2a0b0410e89f917322a4462642998dda2442093caf10532049c8ad4861843228720dac8610da20e440da48619c2e16245d68131037e06e48298c67084610740c18d43217241ac85647eb85a20b02238c4f712e23d4a160c2c110c215042aa854d131a25bc4c18b1312f10b0634a821d058221dc35887e30f321f646a288c71f9a194c82f42c18aa615342aa821d058227fc5198a99155a0e943f585910b9e136c53242c188e21a5410e84f50b1a0b0428a8a91827a044c77844718aa615342aa85410d2a08743578ab3152228fc5d186b10fb61df4160836f027a36cc089816b20a631cc2388cd690a3223429e887a909f213c2a2885093b7105c4ed8c27026e19fc8848c11843617d25efc5db17be04dc0958bb8865302bc11182a51a7e0ca43198278921702a405d44318862242a597cd3f04ed0c76733831c89b318cc11384d887132cbc1c44bed844608be2c685f521c240ac2ef822e86530a941568d3f06512f2e0af8bed02c12e062228b5587ee144a587c0d516a90c6e319831a824b18cc09249fb8c662c3a41fc83f13f528562ee8a14947b39845c04857872a41d224fc023093d18be3748480821b20fc086410f8c5e043a42ac02910ad0ce636488548557177c51e4109867204220f1c6cb055a078c1554b1da18e2c725aac03d16a92e760e7910a901b00cc406449f803a127a23ec1c908f90fe60bb83f8805f0724017472ba1622eb237cc0870df117360bb872a870b0e142e6495da09e3e92094c129026916862aa853d11490d8e1b18c29173a087c17385a112ba0f0a531c2ad14c60aaa5e2cb8b085e298e170829a885b01542164a1b8d0a0fcc28790d0913b15242aa889c844b089402a831e9117175c0ea46258262163411b421d9116189410e8a6314362a025bbd0172095298e531888b0c4a2ddc7ee855311792dde3128a8094c70874445862516ed222e3128aa10c4a08742998f5b08722ae23b8c8bd0a9a2a82312c61b043a18643b886251dd2088c47847718ee22a1242ec88b0a82298a18dc4db10b904961138b0f06c60c6c09282b8977b0d7c1714bb583c230fa587c68105fa0bfc7388b0e976304fc4f542a3854631425bbc5851502136c2098c0f16ed2e8e0af911d09f632f25c8ca4115012bce0c48af3232d2dde6cd849c96cf0bdc1bc485d882a2ef242dc85d0a8a154c42d4b37882e1dda594c4f9184d2bce0c580ff03112b3e460885f074a21d2553c5450a722a42538c55d14e125f6579827a90273fd4409485d90ba) (ReplayFast.packedGroup 6 0x23c400283870342082c15c802710aa0c7c1de8355046f1aac0ab85010f85052e1ac812302960612105c89b034306841898005034208dc05888f1073a082c1ab822f070a104421184f5152e3004534827686af008c0448a6284170c0439b822f084610444d985e1051e082a13bc41106ae158211bca7f1b7204c4384844483431624002810d046e23c41ce83b920b606845458777083618cc2f890ad0cfe132c2d585a908ca1ea44be41a1821a23c41dc8237000a09dc2c4839d20b61ddc2c4839d0572009c0d0831f086a41d41dd43b9800a08dc83783a794da14cc5324237846e001444c83cf0bea0f3c2f883a716bd0ede43b85d6846f29b429e8a26841310c42a48f58816308dc1898237000a18cc1a988f105ce1ddc3a287a5215a082418f80b086ab299c532423787fa08da17dc4f5082229a417bc4230822158211bc005076e0e5c17d82a5055a0bdc046809f045e10444d982371112412427a86ab1bf2382a11bc58d124604c4395823685f716341cb80050d5e0d541f887f920920bec3558be70846104409588fb1772158445686c7212e1bdc05d807f07721d7c2f9435586aa04c41f290b9031511b653c854f11c90f962c683e4814f16241cb80a687fb0b9c47840b19f2217c4856909301610ede002839711e20a941a983c304130edc1d8820887e30d4c5b543cf82a628521d9c15303090e164288555144109de42e82770a6622321bcc39d0e8a0b9c19484dd0c490bde1cb858d0d121b1417b4005800a25e218fc41b081621fa104c209053618cc7f9902a85ef15ac473822f0822108c4d9828f054a0f544ae4005863e23c40028695043a1ac43ec8d45015e29e45398a8520322a22002c8f110aa045c1ce856311ce0c7c1c283b30bea160c00283cf031a087434a86b10fb61e1c3a2828316ce2722002c8f110aa045c1ce856311ce0c7c1c283b30be218cc4788855022e0e742b188e7063e0e141d985f5043a1a5435887db0f0e160c7f98863000a027c2818579031a270417b880506f10e162c18943073a06941c283fd0bea10841e7842707e22c7218fc6890b120c7c08b8d93128617243178679097217d42f8846d09cd15de17380a8863f0c7c08b43b38bc22ee404f8862870b160c42a8577034a0ff42fa841b081639c451e8385208e0a3c0f083b31e810c7e1cb868911860c7c33c90970bea02ec19c8df11c01226e513854f14f1222617380af072a1a24470831f212e1914485486b82a240d2433c4d114f908d62a282349083227451b854d11110c7e374831e8d5b02fc356483f87e60a8a418c9070a8a23da3ffc023004a179a2c3d0250b0d16ce05f85b2854736145c3404f809e0a8a3fac55310cd1c862a6886a8e131614851459d9fd22a622c0cab30a8222d22a1c58f1389149e0288a6286cb40946bc425384a60d9403f443789861ef21c9c0bd00fd0c4e20b8f92844f2a8c2a38aca83f30c4c50d410d844e07e4086434f805a0ebc07f852c85f31fd443d42279222089c086834f05f10d96506834286af051405d42f985f22dea03bc07701a10c761c9895112c1049660089211b0e149c631410d824a10dc113810d06ca045c1ab831d04e210bc54344d982de0f4221bc125021a0d9408b8ada87bf0f7c0bc816f18e90f7e63d817119990eae1c083c7070207646cb424d819e09321d0c0f3170640ec177439b874a2b7a1ccc24504f50c6628a8be70cea3fda17dcb6f0ed504361cd810c85570aac1d583a513610aae4a483a312b108ce7f284a2821b0434384822705f608ca097ccf102de335a086c12f11360434119cc2912210436086812f0cfa35fa097c12f0c8a049408b83c10631085e50185d6825f04341198589042e04bc81b4217821a0aac0928217046604341558589073210cc405848a873308cc08682ab027210cc24542ab8dca1672119c125021a3de421e8217842e045c420421f819e3f5a086c10d05f630a4119410d821a085c70d858f0741043601583df043e04341558910821b0f7c015821f021a1364488410d87be00ac10f839911460432218cfbb1559087e10f8bc4873310cc21e83df0b1e0e641f682d192ce1272086c637021a0b4449343df87be226c54043df824a045c54343a1960e1ffa1ccc08f07ea085a1c9c9df14220e844ce433593a60cd41d5894d13690e362a18a131f3d0d8e4e8895b07460e944a5435f94f628a2115c22b15bd0d5e08b8918864b187c45f431f8d86250218cc9af13ca347217ec0cf086d0a6607782ac844b032c05f82ee824b04946e481f9122104961128363001e08944188125122108ae30d8ad8844b08ac112868d150619f446142778a9a217211ec6450152099c13286f2846b153445c4225844a08ae10f822712210896007883f06be398c33b8e5b03aa003c1af8e63220a20c4112807508610896007835f1cc6441441889fb0726089414082770c5a34fc1924225801e0d7c7319105106227ec76b413583c214b2094c9a90d61003e0948bbd001d04a633e86c702520e4c1af8a83063209948a2400f86be04a400783930d1a04d4882823d05f21aac1298235068e01fc0ab80bd16fe418209ac13505a20a6209ac831042e007c094807f018202fc17683c30b020f2410f82328253003c1c9868d06be04a4882823d026a394c2c486e916d606dc1dc83b71cfa03ac15180d1204a)) (q (ReplayFast.packedGroup 6 0x1ee03d8c7f006215c482e87070e260ef20fdc3651f06342203dc0e9196e0d9468481fb1a0a339c2e280ef1a0201ec2b880d31f061c5c38d874f0f3e134c32c80b70cc2343c55f8d0d02de11ac2f082358a5233420fdc0ef1a0201ec1b28d0901862f645ed83ed08ca110411a86611a1901ee1b28d091a1616fc68581fb00f515de3a790f483f70d9468484ab0ae215dc3d887af1d2e1c4c0fd8d0101d603bc65b8ce718fe00c482e41fb8ae20d946848bd917b60ad415b82b11a06343c67f85d5196e024c67e81fb1f06341402b84c118fe193c1628ce68c9f030c05e83ed08ca00b42218d910c1a41fa2eaccff06ca34240748c7f0baa343449c8cfd054236822eacd0f06ca34241df823f1a0915de2b883651a12034c269407b80f60dfe65b80eb1a020d9468486590cc2343c1bf8d0c80f7339c68581c901020d9468484ab0ae2034c2ea857106ca016c63f807b0b9e208a2b8c3651a12116c226845918fe341468680ef0ad70efc242cd010cb2343a207c05d19a10d9607680f1196e31fc1b2840f1675120e22a845f1a0a10561df8d0c881f1c1c38980f118fe03b465b8031077b034c04a437f8c0e193a1b2c0f118fe0d260bc8ce6858b3c64660428f96a62d4436c41e58446052a0a2c6a10d7102b647d8348801719e436186cb015e088c7cd86450bea002c05d80ad055a09cc054c271032d002e33e86710d8a15dc05481450782002c1388eaa833f1a24052819f1aa219e419c8fa2833f3b7c0f286c7189a0e745eb810101160294344819f045a103c242907d1d460dfc7ea8d64833f31341ce8bd70202022c2178bdf1446067c4928bb90bea103c139802d051e0ef20cfc42f058a0e745eb808b189a04045118bdf03ca1b1c0528689034a067c14d917b0ad613f42b8841506ca18c46a441e5873a2f5c04586751dbe088c21782c50d2a067c0f284830f5107962c78e5703ca15ca34acedf073a2f5c0458c4d020219cc7d482230bea103c016828f085e288c1398bdf077b232c086827103120ef21e4c22314c50ef6626839d17ae0404052858f07920ef42b581a514c519966268113048e1dec3be8e8d0f262754332435386a630ca33fc0dd13290ee6073818500a20224073846f092e20440918131084a2ee47cd4241808a172c5ff81b1092e136c74483b88407090410183aa810b021459946418e96392c3a68e5d01fa072c0ca851d0c5f156c2d84077958a01da312c0fb0be715745ce413f827e42cc6e045a78c56361a293c6e70a4d15f635090328a4f18c46b7450789ea1a8c7b19055037b10440de43938bba188c35087ea803300641c9422d845a086c01641bf85663c120b4c169037d13b602b8526870f07740ae438582de05c463e42358a46362a002c57d000a216c11a814f0fba1f6c3be89e3021a0e1c1a986ab0a0e10e4058820d04463b242768384800b15f419089e30a0e04341c385a70eea00122d3c20d043a00522bec5a70afa2b4a2f0c6071b75172625487cc8b5305dc59d4553806e019c8b180dd19d105ae5fa855302d605d4638455397ea207c63641f98d1a07e2250c447088a030c5044149855a23ba099c13320421daa099c76b026612840a4433b9d6e05a683b912082930c1c35286bd0d9e418c28941338b521dac36e8307049616342a982430ed617841308133025604dc01685c922121a9434383f306760522099c307073a16344eb8bf709c616c42e48169190e1b6c09988668bc31dac36e825b04aa10ba2d4c5a9060d17262d884e305f2227c69345a991de090c20dc58b083502c63ba80b088e319d4238459d8d9e383a2cdc07f1e6e21b22c0c6310db915ae2f08c1089c31aac27045638b1204c45f1455398c63ec422283f70ae5140e35286408a030b343b68a9d22b508661f68218868b18ec56e40c997a2032406380c5011e022c30886c70d9e1b441ee87e1068908ce11984e289c30c145e944a389460ff2210c58d026e108428b44cb85ce244a251c1370f191286352868708e319fc3418864886318d4889441b859a26cc20f81370a35102e37d84a109450f66029823086830c0c1ec41878496054c1a08f510b3616ac4d28186813f0064012842b2191016604f822100ea106409b805887fb26dc88440a1885622dc05043c9814a0e742c78c4d079206ea1f8d11b1a3507de10a822103ee269a1f3caa70b3908d611a8d6287cb38d41f043cfa13614b21dcc3b900fd0f2608090a8877b3f4c8548fe0877303c46e84387909e15342a9892e870b1fd439089cc86af0e5c1b383e686ab1c446bd81b886571ba458f43238e9e169218fc36700fa0b9c1ca82a506562cba189c07d01e2139a16ac57f08e109de00e8276845f0c8c11742cd89f22df2087c10f165508e63618d9b0176130c7ae86c70d92078436586c50592266c1eb8a0b101219f411c8671079237d41a3400b828a033436283c1049621bc00582591c12065a15fc2cb05a90ae6086895e85273afc149427780460b3211bc44b13dd08be15f879c841706fc08090988343160429c85531149066e75a85b880f3138403c80f4829702c405788f08163082c478839d0162105c49d822e816323c4105877704ee23c41ce820b034202c400286af0816106c1ab88fb0c660ae42f890ad10aa19fc33c8a630296075411b84cb0dd6066c6cf81b30d5109de478820b0eee) (q (ReplayFast.packedGroup 6 0xe68480bd0006334403d8c7f19ce07244df40039a1202dc225809703a614840368c7f03da2d6c0a18ce70006100a036c06d1a0a119405b41ed8896025c07087051e5901b668480b7089602f40f68d0b19ce01b4668807b08f631fa036c0e5095616fc0368cdf01fa0c5a036c1ad00da32da0f6cce703da33440ef8290841314a42dc407b81fe011c0bd807a83db02dc0f68c7f03f701f40e28d09017a025c086912102022afc3208cde83db34242e280e5012e458c191870a816f07ec0f680b71a0a31fc22a8037012e01ac3838755080e3e7452640b7816e1c7c68440b7817a07b41c680bd03da07ec6a4892702f6334402e8ce71a0a11342e28825016e35dc88688ab1f1a25ac6858a4f04121a9c5258c011a0e093c1d686430bde18646a34209a21a35dc0238bd917b614b483f8b7f075e0d2413b40b783f634142268ce70b8a07b452780bd1a92082421e8349016d08264558591149e3f2452541ed841207b48108c6283db082435781fb1a0a025c01d851d1ada3424226821918fe458c385877303da156210cc1fb1a0a082401d8d6d1a121134023807f19ce17143ad8a4884131abc0fd803b1a16082470891130d461b3c10c8c7f008e01fc0bd826d19ce14b46bb85f50b82408427f90c514ed086628e8d0b03f6341404b803708aa339c2e0878f20b9082667381fb1a0a025c37d8d0707d612bc1048c7f006e115406e80670db61c142ad879b08fd082605e830703f634140bd871f19a23424290844d147d07ee05e805507da109c407858f105e02f402a880f07da025c01d8bd917b607ec09190d518fe08242f685eb1a1a41fc6c884b71a12117444242098076048c86a80bd00aa203c10485e904f9082602a880f07da2f645ed907f0be218241df84451a1e1a8c10489e483f702f402a880f07da109c0cf802d0432127c318901e820b0154407808b02020fb4213858f035a218437840bd812e02f4684810505260d940fd437f8a3a148422084c31a150d9605e81ed1a110d261398f3f09090a4e01d844d08b2116c6828d0d18fe143c28881310b3507ee0988880820b02f4684810503f60a4c682809708d631fc8b1870f0f3e07b42e48d071f62181c68784ad0f990a4e231810483f707ec0824235839633420fdc4631ec5041609880bd020a342404b888f03db17146734105817a025c6ed8b130826295c33a86bf164604120f4c2650ba904165bb884a81a7186c45f40bd81a6138c098810503d2341c0f6901d017907b62258d0507d6142404b8b6f036632dc01e84010f161c3c49680ee83d3034c0afc03b02bd02f604b85b10179057e25a84e8820b034c01d87de820705ec07340eb8396337a069c1310076339c069841309d5034e5ec8bdb1a0a439c80e86750d0613d4082847102be334406980eb01df11a463f40eb8896142401b905d0e0a1c1c5ad87550802004c3e085210b62342a069cbd917b60d4205ec89f1a15025e04b8ce6809f013c13e40b7843a343204dc45b18fd025e05b809702ea330204bc17918fe059401d8bd917b6011c07f810d00fe44842c684650a263d8c2388bfa80f7043409d407980b6072425589f31d2e3cba01dc37f0076342c67383651a12170c255857101a6134c3d78713012d01b66ee8f82807700ec682807b00da339c05e83651a12034c03c80ef01d2340465b8f830e2e1d3c32c8d0f22a6340c1e685c503d901e603c8cdf0076341403d806d19ce02f42b883651a12034c63f83bd0aa600dc5ab87050e1643a465b833d0e9e03ac0f58d010b7a0f342d98d030ab604240ca80fd19a101e601d8d0500f601b467380bd0d0219dc341857106ca342406980c117b201e463f83bd00b6154c5ab8e97196e03ac04c809b1a020a4c74e8cff1a0e12a44f940798076341403d806d19ce02f4340867706ca342406980bf17b22f6c07780e91a0232dc01e8f830e2e1d3c32c8d0f22a6340c1e682b503da07a40b284cf16ea103c3eb403b80f231fc08183ed0075040e1b28d0903f6339c03d806d017a171403c8c7f01d23e1c65b40bd838e0714681810919a100ee0748cb700f619dc34180bd17b22f6c01d803919fa330408190d883f7339c036807b0d0219dc05f8bd917b605940b78b7519a101e667383651a1201841de807919a2071411a40818ace337a03cc07b00da042468186a919cd01b61b28d0900da341404081fb18fe458c382870b16b61d3c2948cd100f2340c0e88ce70b8a1fa20fdc08100da34141b28d0901a603a465b8ce70a5233442e281fb06461c5a040c08119cd02de0b78cd080db0d94684806d016e12b468783bf0a5234343278c7f11b60d22327c3651a1203bc2eac6611a010d266738c7f06ca342411ac5c50c9e31fc2b88f2e80db01b42ea8c7f069208d22eac07b017a012c1f6904711f637ba11ac06d18fe08d4673857100f2363c3858f2e80f3339c0e2851d00f615c41b28d0901a6251c3e081cb0642000c66f8d7307961752036cce71a061aa463f80ef07861aa463f80ef1a020f3415a81c700da32dc2b883651a12171403c808182de08d203cc081114e206c40b80790fed1aa60e3806d196e15c41b28d090062171434ad05d0c9f1c2c3a787e880db0d9468480e901d631fc6808ce7079a071c03645d58b8a05e4798905c80f70dfc03d8ce6877b31fc05f816511b605dc660852902b9) (ReplayFast.packedGroup 6 0x1ca419e81950ab6121c2488d0907f6339a027c06d1a16024465b84770136040c0278d0880db000c6608091196e01b424a8d050a1a01042488d09089a003466f80fb012e26b4398878b080d01b67d68d0519ce000c660800d19be03ec04b89ad0e5a070c1fd8d09020a077c075400d801a3c0c685400d81b634240488cb70006330404b85bf19ce07241fa80e503d61d3472e892919a2075c0068d05092a3fb2006c0e50b7e025c0e481eb0e9a1cb43a4808f08ee000c660803b0b3e0024006806d03f600ba081cc7f01c2026a06dc091133e32da048c003198200ec048803919ce035c06d80131a16040c66f856f03b6355c37f8d050a1a042466881670b7a3cea084c56f025a232c1c8864915ad040e67380db1a16000c660801301f6070c07581df020a1cb42cf81031a0a1d2c6ab8e4b12e904163a6810881b7000c6608039012e035c0e485c11611013e248811508ce11a463f80df009e340204dcd070006330463f8033012e026c684845b0b7e12ac57780668103000c66081d70102339a04dcc7f012e3fbc248848f196e2c3c6824013802631fc04b809b1efd004e0098d0904da0532009ccfd0006330400980111a12036c01c8757012901b625e8d068027004c0018cc10072025c082806d02be1f2463f415f9a12004c08280030096119437d8c0102863b8c4078627143a05360f48d0c82870fbc78e8d9c820b342406d8003198200e404b80950e2a1cb40908013012e000c66080391a12041463f804b0a1202441f684651006109a082c45b0f91004e6848d05089a34246828097000633047c187150e5a036c28689ad00261852036c44b07de000c37d8c0100da15940a18be718fe012c082842b1a12189c22c8d0c80db112c37d851d18020fbc04780031982025c01d8d0b00da337c0af817b091e124c24a804b1a1232dc03f803901b62f9c04a842b0e2a218472e814d046901b622583ef0df600ec0368d9d0ad2064c3b18d0883271324225800301362f9c025842680db112c37d851d18020fbc0478003091e124c24a8cb70326334404d810717ce012c03641938006330404b81d3212a1cd43898f1919cd05ee63f81430896057c247809a82bf30041f786fb007636746118f530fbe109c2128d0900ae448c0a5835e8287112c37d803b08b634246ab848f0ade308c77f412d9996232a091c0031982437c576873480cb000c0328cc08207000c66080fb012e040c4d68c7f020a3412084c03b0dfe12d40018cc10e86064c0848d011dfa0b2438e41098006330407d81c30e8606542ad809701c607ac2de80eb0b823654685410587de012c2378f208207000c66081c30b46342407580dd21ea0fe468590f91a0903ae0e18003198203ec66880eb18fe037440683f90e8634140ca855b1aad03ae001818519a2330407d809701ce34144d6872916b6072c28e917281ab038c40a40b78076023458a8d0b0006330404b84bb19ce0f6c07181c919be15740f5913521ed00f604b81df016e3342018c03720b9000e0018031196e03ac04b803d1a0a03546848ce7035a337c0e185bd01ca07ac3a8879f089a134c254814281d7025c01e8d0501aa34240188cb719ce06b466f81c3000616f407281eb0e9a3a5c8b18c7f0ea21e7c3a58e4b0b9e2de422684d3095a343c57e828b1a0633fc1b988350ab6366a06ac03d1a0a00c465b8ce7035a337c0e180030b7a025c06a8c7f006e03740f5874d1d2e115403340d5806232dc0d68cdf03620134001803b096e11a403f817b19a2139c07e85bd17b22f6c2488d070b96342c2ae8521095e2e7201ec031196e00ec01e80bd892e035201ec031196e0134044800300760fb401e8c7f08ca173c03f8d870262048c036c861101d00f60188cb700da339a018c03d18fe339c0188d0908b607b2018c0bd19be06bc673803d18fe00c400140d588c236d2018c03101aa2f645ed80950b961c5c2bb8d0a817b339c01e8c7f0062035400185bd012e2c143e8409b8136342201ec0bd000600f4682803b012216242eb86d1037601542328105026201fa05ec003007a341405e85bd012e11bc08180e719a204c467385a50e9a39741f6810506fe03aa01ec03d017b035c673403d87fe000c2c48bd917b602f4668803d021231fc03d817b12da2e8c23885128213337c00185bd012e1154496870b0e9e1f44673403d99ce022c05e8cd101fe00f400185bd012e00ec5ec8bdb012a1c5c3a781eb0392071c6858d030a52130c605838702120cfc1dd812d12562dfc2b682c0817b000c01e85bd012e025405e871682873fbc68340bd8e9e02de2d28ce68007025c05b844b0006050c68280bd02be124465b803d0f9203ba0afc00302be02f60a18d05017a06cc03d8c7f006e02dc2258219017a06cc03d8c7f0e161d3c10481df1a1643d46734209800602f40d9807b028612dc63f8d0519ce11ec1048d0a83f70abc06841b3800602dc2338cd1000602dc0fd851d0a42342c2348c7f0286341405e8097161e32dc0d981ad031207543e28be90d7d07ee00180b708d233440fd8c7e843331fc04b806a83f7050c6828037016e112c04b8b0f196e06b46738cdf168241720a1c00308c202da001c0031a1602dc05e8ce7028601ec0fd8cd0828731fc6848ce7016e112c0f68143196d07b607280971c41050e63f806d9a1206b466f81c3137d))))) (q (q (q (ReplayFast.packedGroup 6 0x214680826519fa02cc055804f1a0a00240e4800d1a0e025c04d8cff057a07d468786f9126e1d3c2de81ea813701b466880851a020abc046809b1a1e0b0c68181dd10e5026e0068d07001212bc088893703ae16f42f98cde810b00ec15a82b1056e340c67f8d0f011a1c92036c0b3055e0034683804f1a0a0fac0018cc1008200240e48087012e03e486f8a7500ca31fc0918cb7010a01b4680408583e2099467e81f519fe0a7c14a406d8012003468382b505620adc6818cff1a1e170405b40659b1e1c2c032404f810a33440018cc100da437c72e874d012e026c05585a50b7a013c2258123196e125c271409b80120214668806d0006330407c800d1a0e12bc0e48087012e358479480d701ba340465b8c7f04e60ee2042c08518fe026c66f808b03ae016c0068d07001212bc0e48087012e00ec2e084b703f619fa04dcc7f000633040068d0714e20022042c00d1a0e002425780031982170403680850c4a337a042c0e70096013c2258bd917b6022c08384b707da44ec6ae8d91005a36e429290d91dda127a036c51d2275013e00481c90006330404b85c1007231fc237804f03d6035c0718cb71a02125c34d881104e644dc036404f8e961c4c02784970006330400481c90b8200e463f80e7096e0c4a036c08904f212dc3d4404f813632da01cc0330d2900260068d07000633046858009095212c46848d0f0072013c63f803320ba1c145ad806d1a0a11845c983ed19a20dfc86f406d9a1600346838009095234242588d0f0072000c660804f18fe00cc82e87070eaa14341f58400809f342c0068d07001212a468484b11a1e00e40018cc108d2013c682850d007a077c2948afb15ce178439180291d66343451a814f02c500f60018cc10a1a025c668818501f23adc57b8cb68073000c01d844b090631fc0278d0508a634342f08f3f0a52007c0c2807e8013342c01c8d0f0012120c63f803d1a12004c0368cb6807b00e46878009090631fc2258d0b000600f4682804f809e039a01ec0391a1e00242418c7f0896021468584531a1a04142f08cb70a3a14a40918cd0801300e468780851a06071c685800d1a0e021c0018cc10076002463f803301ba417409087070e160ad415d87130e9e3404529809b007a076c65b85c519be0a7c68483f910223412004c0391a1e02146818d0b001a341c0018cc10076036c00480bd0576294c0ed81df19be061407d80eb01ce34141f5859f080a1e2c39840eb8006330468580391a1e00ec0428d0301b6002405e82bb14a6076c66f80fb038e342400983fb196e047c68240099a16000c660800901d6004c65b811f1a0a143408440eb80ba33442948003198243e42348ae71a0a3acc286882081b7342c26380031982025c5ec8bdb01ca035c0718d09196e3404044811104e6077c1328185077209042fb8eb71a0a37cc0a0850d112d02f601c8d0f010a340c0e3800d1a0e021c3d387491bfe1e8404b899501aa2afc2de8d011a1224dc23781031a09026e00182c48073021468181c71a16003468380870006330416180eb1a0a02f465b803901ae004c04d80db0243016c0a1409b8006330405e8cb701ae03ac68280851a060b0c0e38d0b001a341c043844b013631fc02d8dff101a2e4c668409b889602f465b8013000603ac6828d0b0076012c04d807e817b03ac6828d0b00762f645ed812d089602f463f806d1a1212e44088497024102f601d845b017a3422096c0851a060b0c0e3800d1a0e021c0018cc1025a31fc02d803301ba050e6fd905c825b03ac6828d0b0006047a090c39d0b96139208fc4651726221a075c0851a060b0c0e3800d1a0e021c0018cc1012e14340488c7f01d6002457b8cb7020a04260068d0707d6000c6608041012e10043d1872f024104161ff844d08a634240828d0c81d700346838087010a340c0e382c3012231fc1ff8003198203ac22684531a1234340828cb701ae2bb477341058896340c685800309323adc139851b20d634041e1852915f60f34315823681d700346838087010a340c0e382c3012231fc0018cc10a1a0ffc68580eb01ca035c0718d09196e3404139846904ca12642fb851b1461040e0068d0707d6000c2028cc081d700346838087038e0b0c1f58003198214340208dff0f421002048c05b08aa03746fd8030810b003468380031982021468280410a1a0fac0488c7f08aa00c43838755080102460018cc1010a34142868d0b012e00ec0488d0f15fa2c5465b808b15ee03ec66f40918006021468581e10076024425c8d7d01d6384c58c40eb801a341c67f8d051a0203ac1368cfd1a9a1dbc1d484b281d7340432b8d0c810b342c0488003010a036e63f80e7013743e40c240859a16078401d8091097235f467f800d1a0e021c0018cc1012e037404284831a1e44ec87c82bd0a3a422c668408581ba000c66080331a16024482e87070e26021404a8cb6810b1c1c70e87050eca3a5c06e8003198200cc02d81e1007612e46be8cff073e025c0448b151c1a2c6468782af1a02069c04282891a9a00440e1811e8123004c65b8d091a1600ec0448b151a1e078426180d105921964680406d8006112c2268eb71a0a013e5c98184808b1a442d8400d8006024465b804f008a0034682849508ca050a006c3f5097a003466f806d1a16073c0018cc101f6024465b8097135a) (ReplayFast.packedGroup 6 0x28c05283388147118c31e40898b1a0d6c02986ab0d16056c1f98e7f17ce13d41c1839d021a04ac01481851c3607fc1038205015a0a9459290e3059206b40ac8b2680a71a040448fa306020c0c18280891502162c8648053005a0fd483e408981460c0c18281a1011200b4206867d05ee2a020d0c30109ea06842d584f11d050686181830503422a041818301073a0f220d0c4f51626162c719808481470c0c180839d09d9014e1ce84f501460a140298a62832b0f0c37541939d6e0a6403f418596e200b20adcb6f0d9e25920a0c325028502761c2809c826323e42a68848825b2b6c543819f123102de57584c316c618a43e3409d98ee05e4667402986d200a200dc09d226627a400d9088813b13d45f889c30a59006e00d801f2102056a014c10d027a00a43738d6f1cda384431a906280531b9c6b786311b8a1b9c70886bd005230c4072898b0a6e265c4bb830f11a500a63738d6f0c6230c40148e1114aa14dc55c4029986239b43738e11026200a404e8dbb19161154692409d8a4e2952014c1311b8a1b9c73686bd025a0bcc186809d0d1e19d4708863b0282000c2ff8029147e29446138a3709de36ca014c09d0dce1af433a8e6d1c22318c22291490052007c6378eb9016e2b420a0c445088e00ac12641318dce35bc04e8273030a05041938130830b1b9c6b78e110bc10506293812d0c760b8c566413199920d5c86a412d8dce35bc31886e71c2239b46b782e30c6a2b1c55b853714a902de3738d6f1c2237142e886d70b3a09cc143409d82261b9c7088e6d0d7a19d46b7863505c6027418390630a2d02761cb86e71ade38446e280b7013a2bca093c131025a06140938ab90ac629b2093c53d025a04c40c2814114aa289c09388ea828341a4540882d13b623c2098c1410a6604c45504141957204c64fe812d030a0c6c1d3412d87ce0614098812d1592153c29c8a3f028229b2096c185175a414c2c68a7f083a11b41ce904509f613e4116812c82f729542a7817a830b06840c98a8b0b4206140ca85410ffa276c42441959066276c48041939572150445e41858286150451f417ba01229520b4c2470165059e086813c81a7034c45d416380ae0ae20afcec9016504ce35291290dba0d6c31881330d8e1af20aac10d06dd05360a786b08287295443d819f108904b63b6814a824b2f9c367873e8247043c7b181050a0d010634e804081ab071c06a412186ba0eca064c35d019103ee34580fa8063115401840b1943a02c208fcaf10a0104261ac8340820f0fd425e8f430f9d01260248252820b105c17d410392a6089a07dc6c3024902de1b580b681df0e3c5f340eb82962a1a072ca5501b6036206ec03516ba06fa06dc58114ba018447540d994aa25a40cf88cc81af0e8c33240bd89ea128a05bc6e707c102ce4ee89c7033e2362055c63314ad026e7d786ea812300540484097a262401a048c84d10a6067c42140878d121c9a042c2cd110502065d482a880db44745e540659d6e05a2030c19f03c9014655085331571013e1ca858f014a06ec1b382e709ba39ca020c5d90c0100f6015801f046100ee06f860480730e9476a402588c6418a009ca2b140d00364d78cec8013030416580d88007339c012803d1a0a00e40048d090b861644001805b18fe173c41184591a1a09cc2b540038012009468485c301ca003468384af0392021c04b8995004a004c65b803d1a0a014401c808900121644001803b17b22f6c157804119a2013c68782b700c23402027c3ed12aa0efc26290270d4e18340688b590a4a0cdc3428ba102aa280482381fd0615010601280091a12170c07281c9012e010468080611a1e3d1c0018cc1007a341401c804e80c30abc0128013196e00f4682805100762f645ed82c3057a340c67f8dcf053e126c1ea82ee8083009468486590082343a027d0df0a3a1d82020c03d1a0a00946848661082900f601280091a12170c0068d07095e072404b844d01ca134c4ec87b2807300240128d090b8603940068d07095e000c660844b0072341402083eb09a61ec43d090f08073112c01280091a12170c0e480031982119401c8c7e804b013c682800d1a0e000c660850d0012018466f8081010e12bc0e48025012231fc01e806500da156c4659053010a12dc2298d0d0b82025c01d827309ce340483e80e310022652042c0090b82025c51f887d145e3d447bc82e3022e28d2040c00d1a0e021c0278d05001212bc0e48025012203ba036c00d1a0e021c0278d05001212bc0e48025012231fc2348003198200346838009009e34140308cdf010e12bc0e48025012231fc1f5803d00ca11f43df8efb08fd01960eb8591001a2f645ed851d18ce12dc573844707ee354c83d81ee80c303ec2ae859f1e2243da012c04f1a0a00242c8800d1a0e000c660803b055e01b428e806118fe11a425b8ae7088e00941fb80d1007a3acc810850d03ae337c2bd855d145a2a52030c2af00120194030844b0006330401d84b708ce3434494880919a202040684061809e018404d4081801a341c0eb8e39010101b6055804f00da31fc042809b98fe341400480031982025c0c585c10a1a1154440889310f902160018cc1009e34140208009012e112c033870b0ee617046ba406d88d201b466880851a020abc0018cc1013603ec66f808b03ae21ca04dc06d19a2)) (q (ReplayFast.packedGroup 6 0x53c3ee89150162051c058800b029e1f7447940eb8a9e2a62058c0fb029a1a4c0a787dd01d62aa42a48a5b01622b62075c0eb029e1f74081843901ea2102081c14f0fba1abc21c88aa81f7053c3ee891a81eb0d640c340eb921e053c0a686930fba1abc455843914c103263458d8502c60f6428b405380a64002017c053005d02f60298e428177014c11d401780a6005a05ac21f021502c611180b0815b001c5a440a98d9a1b541f1894e8147181c31b409b891a0c544de40978206034a044c2c71a7e0eaa043c2d71575021633886790de6225410e861713ca02d2040c11b1531014e403882b033e20e2016c68b124d007e0b4813c801b13d482a801f073a01242c68db9010213d42108089010a002c0168155022e23141e089af190205e4006402d89ea2f041f6800b003e0e2c04084f51782021c09c812b073a1084024868b005a014c3e98207036a1d1404b4053810e163402480531e4a0c3c1be40538a56012402980cd1b21014e27a839d01021084095800b003e0e2c016809b05aa16b405282eb00a5026e00f80490016026c3818d9081371a9c32284f5073a0204210812b0016007c1c5802d178201242c68db90112021428e80a31abe286404d8d908147191427a839d01021084095800b003e0e2c016858d10ae2f040248db90112021c042851d1b0235b41ee809b9cae129c4f490ad0436052c173837913ca0d7c12f8ce5192e336c69b8d1112661f2a00fc4f5178204ac1ce8081084236e42c6800b0136215c58e80a320a2007c41383b51ca6430484f40a389ea0fb45e0409b8e6e0fb400f408980fe03a40dd40879b72012400584f51b621b0c3388d9b017637c441390d50a5a08e458a8ea0810b012400584f50d1600a404286c50d8e19f41e084cd020e02ea042cf631b7216345f3800b09ea1a8c1f6812b0e820e74040842100921a2c0448931030a007c3e982071716025c8918122810313d4345808b1e2a04dc09581ad01021a8c7b1833907da00b43e9808681033c5409c81ad025604dc0458db90092002c27a868b010a026c35385e301022e7c0cb894501520c2c0fe808681030e740058f15035a021404581370256026c2f18081022e028c05686c5135e3072056c08b1e2a04dc09585e30d4e04e40d6800b09ea1a2c4a280a9061607f415340a9811604dc21e904681473a941e0837b1289020604083c28137021478a81ad026e36e4005909b011601241ce8645013602b405180a9173e0ca41968d3119ae32e468a8cf11a4634a402e81c5056e27c2054c09b014602146dc800b2136012405e80a8814725b40428f15035a04ac2c6804900160e7452384e30146379c7398a411752065205ec0490116026c05680850dd902b65f68636815319141b08142814703cc119409b9e2a04dc024809b18020fb46ae8e570851026e78a812b0116051c208822d01d5021678a81ad1b72002c1ce81551f7e02144b686e906722e42042cdb90016055478a81ad05ce0e741548db90016055478a81ad00920b9c09c812b01160e747d78053134e09a421e809b033a0a340428f151b72002c0aa81ad1f5e022c095843b134d0216095858d09ea034407a808509c5026e024800b06160a6c06580fb1bc902261ce8a4100922ecc31e40539dde0ab2006c3c1001901260248f628043008c010818480932c4c20b8a80803f00b4823915e8017007c0248b131ec6102400586c31ace02ec21c8215017a202411e400b8092014c005801f1ec61aac27a868b087220fa024c01f0016014c35584f50d16026c024808916fe0a8a044c6c706a5012604d801f0016022402986ab09ea1a2c024826b0152012400f80890016026c13580a30b1a1aac029801f1b720e740868b71019207da054c83f01470cb40514049803e002c27a858d1ffe1a2c35580531b7201246c2809b107e39fc3ff910880931b140248196814730b413486f28137007c1108053014602a401080ad00a6028c34586ab01360e7452080a90496055c1a5858b09c20f4c0448e4f0dd502a6051839d00a636e4574810d16e1028e36484f5087a10fc2898db9073a028c40480191c8a02a437940a389ea007c3648fff001610a484886c301463d7427a801f0d923ffc33c80530d5623f410a834e814713d436385ab0b0e0b241678e72803f36e400f8b130137002c540401f8b1a13d400f8514809b09c41a1401f8016014c355839d09ea1a2c720809b0146007400f804d055a298c0f1900d0bce183c21f834b05d20eea051c10501460e747208fe28147026c02980a31cfe04142f28a38820b014c05186ab01931a2c5bf40a38136032427a80a281930e74720800b00a613d473b83ed0986361c21480ad0d8e1b0c11c9091054a0b3c7ae81e10b0d02b61788e7e81370e74720800b00a61aac27a868b02ae3d8c02a819301360fcc214802d040e2e2a04dc6c31b36026a051c6c90a25026e0cb8e9f0175021e1038b2480172cdc0058089073a13d411180870846247c0518bb30a32013404d40a38112162c0308a86810f0e741118e4100a6002c73f85df09ea021c11485608113056c044841d0822105c05186c70d861cfc7b6901b01760cc46f040a38112056c029839d09ea39fc04385eb1c820412044c02900a61aac27a868b0b1a02240a9861101920d741a386c71bae26ea044c58d02b61aac04486c70d72) (ReplayFast.packedGroup 6 0x147400340118022087401640378d121a1c34580d3118a10e416b401181c2112c051820d000a1b4c36a86cd0d0e1a2c346846722da2c5c6098037007a0a3c87687050e0e2d6c3898011091a03fc0808b73171205c43b38091118900461b38b5b1c9a00440028c1302fa2dcc1288beb175e1ee419080df02ca3c6c61e81c50566016c03381cb171206b44c88b3e80cf14742908fb118c2314c3f38ba518c900460028c1302fa2dcc1288beb175e1ee419080df02ca3c6c61e82b30cd6199c2fc861705b200443e083670a421f9c630403d81c2119c58b80051826037c8b680370896028c344868d02ee001c033851d0e0a393407b803d04a221a45f585f905660b6400885cc81ef03842258467162e45b401b80051826037c0bb80670e0e1d54003851d0a1a03dc43483e9080103de002846722da2c5c60980df0866173436a80051c8a03dc4d340e1814609ac01c80e101122c5a070c0e101e7114c01c40e1814609ac01c80891615028e0518c1f00af015c06c40db89762fca06cc6890d16118440740a3814600146018c2f01b2195c61540d99606119c058c4550071028e00280a111ae09fa050c6890d0e119c051409588be00e2044c45f08aa3122038c037006a2f0a035c8130a09018e3b888c4800b1a1c002868915b500160028126805b1a243438ada8013191461740058012199c337802d00d620f4031800907ae001409b8b02800b00b400483b107ae018c0ab81531736147436986870d161a3405681790abe2314002810280c701ac016800900c6199c337834707ae2e12035c02d0496018a016c00900c61a2436a868b05da00b4035825704b62c0c6158809087e3cf4038843d087200e489b84570142307a038c0b1087200e2035c063087e002433786d500d60254562406b80c610e401c802d00120314035816506ce052c5238c2501c202c2035c0630872433c035402d80120bb4031868704de09cc21c8c2b087e2024562807121aa00b475b90b480e3202401c86890d16052c0388a47101e30942278c1e809b001c5a1400980121a2433786d5009a022413880db01e60e845c180d881c3099c2fc8b0300062eec07086f50e0a181c7268ec1185d036e03180890c5a00e41398271184a116c581408980c610e402680630112031e08e86890d0e1a2c1c640b19856309422e8b02811308943ea866b0cce03cc088908d05dd01360268009011207840ee86670cda14b2044c2e1078d0136026800900c609c4131826f129e10f421c80db087e1ea48678a4702a200e4344868b05fe22dc0c1404d8012013460d81170d121a1c1cd8a16809b045c34389aa801300240ac80630cce19bc336824b026a2e12004c0630cd6199c3378089018e033c16482c7009a0022044c66f00c6092c7d384390da61a24366868b00d60edc2e885d701e6139c04f883680d71a1c016406380d6018c343827100ef1914095406b8d0e1a24031826700ee036c139825b04e218dc04486df0d0e1a2431b851d0cde01ac7c6810680d71a2c22586190d122eec0018b03016200d40f987db0efa001c4a9837700d636cc10940898cce19bc164812280ef018c34386890c6e1b4c36a868b0d1a0b940448077020e416c36f41078d121a2c4f140778d0e1a2403182e504e6096c13882670c6e19bc7d3886b020e10d403b41078cde1b5404ad09f07150226173814c80c71a24343813f099604fc03186870c8a0252031c0630d0e04fc57081390d12199c33786d50cda0cb411581070112095c4a784351ad205343d481510a5a3ad42d78f5d12ae2f742fe8c4081131a1c570866f0daa057c6b58c1b135e022400185fd185e13146b4415f8d0e03346b4812b93ca30ba083c10705c20ba403181390cce19bc336812b01a205642ab8ba11eba1ccc1a5412b8d121a1c21a832c820f1a24343813f1225018e09f81390d121a1c3368063065a08ac083812b0b56053417482e10a1505363448687122504ae09f868702aa10d46b4873d185d041e343813f15c21a24031822b0d2e0cb409c82db0cde1b54867906f115e10d46b58efd0f520e0439e89571daa238a031c51d0da61b543668c2b0256095c5f581f300c605941ac90cf1ad6001c61e828f039a05f45b94063827e1a1c0318435020d018e615826f04ae04ac09f8062820f35a404ac9e518c9018e34388c5162e00e40318107064200d45f5851d0da6199c33786d50d9a053461e834b1eaa055c3ae8713012a056e003828e812b1a2c346855f012a2cfa0a6c687020e0cc45b9816d175d052e36986d50655050e2a48038827f08743228c650d122b54344834482731a2441d41378a3a1a2c03d80ac82572f341318c2a81cb316c58b80e50071048e1a1811681cb25542288c4881b71b5472087d481b321c460d403994aa036c09180391ee6295406c88dd033e27b206cca5f01b200e409180e511d2448c106812b021a2322095c29d0ca62b02072c039015e295201cca5900720c84072403994be1a5c47585f912de043409e81231eb200e401489f480730a7401c820d05b610bc5134129874a04fa091c8eb14aa018452e4015802a25da075c54901d5041e0aa8c2a802f3c8c00b41059212151447c4103872e082c8a040fb944a3f7c72784f2816302c409440f582be04f206acab711fe067c53540bb838e0ad406a874f017502c609380b10016))) (q (q (ReplayFast.packedGroup 6 0xbe018802f000201f401d8c2b0d121a1c34581d50872025a01dc46b000100de03e8000805f00c40008037185600ec0178c24807703c439d4037806200e40008035183e113c38f8c24806b0004344868b134500c608e800108d202840008031183e012c06c403181e630aa017c001077e11ac60f802d889a00e2008c6870d1600b46a440098a62001a000c0110cbe00240188037000200bc002803b02320594796870d0dde00445f282b305bd00be0188039000a002401e827b0c5a00dc000803b0232059479687070dfa1c1402d8011005e00d410881f30cbe2f92017c2dd171e2f1c1e68659005e013201ec03d00020044135865d0cbe316a01bc0010076004434486870d1600dc32f8ba702e6018a01bc03d000a000401d8119006200e400880090d161a34021826b00aa2e9c5a68c5b1b1203fc5b6816d006d015636986890daa1b34345868d0cc219645d7828f17d631946c4809b20b642ac07f82a101322dcc5fe8f0b02da01e461e8b1518c1010e01e8001007600c400880090cbe001436986d50d0e2f945d38bc7006a0374190815501520f2c1aa913f16d900f600080110cbe309201dc0110002197c58840318022002400286890d0e112c0188af900762c2c01e827b15ea18dc2fc873910b22b9201ec44b0d121a2c018803b16160fb47fe403b800200c42268b1080630004331845b08961a243458425000200245f280110da60fb442c8ffd0de22ce45e385f90e7100460008005181a2bfc08c80110e161d3c36986cd0d0e00c401d8c03007a23142eb8106807b00140be8b61151a2e5a01dc005168e000434486cd0d0e1a2c24080070a3a01aa019c02d213900c600887070e2600140188177168d00c600280310f6e2cb2018c1650d161a34002855f01fe019a008c0050d121a2c346823f1812116c5c684c100d23cb45db8b2d006605945a38c0301363f4c052842c80130014000803d023200ec34486870012010c62d832d089601540088b8d0e1a1bbc1288c0d0daa00c41528d3f065e30dc23c8ba680ab00040048c248087097c61240098012097c0218005007a00ec344868700aa34fc19783590666015c0698661000a019e5b0816d172d015e00280010232304c5e68c3d16e600d415a81d10cb2319414b80e518a6112c25480bc80ab002412f800500761b5402182a50062001460986590c8a3192004c0050076300c32c8008808700ec1288255185608743438076807b024458b800515fe00043308b10807700f401d80010c16184c62d865918c900f601d80050c16304a01dc0050076000432d8c0c8077000432b86610c263172008cbc704a23092000c0050022000430c803b15fe09ec01e86130cae2c6a01ec011000a000430c803b15fe09ec32b80db163500ee000861900760154008803d000a015c021870d0f0a09ec0338687043a2b84002868904561c6431d8c1680cf112c2fc821d0c41015e32e800080ab118401d404d979e2efc5808bc8807700040088039009a114c02a84970075015622f8b0a809b000400884b709ce03b401dc0050daa0ab4018c6890d0e087448940018062000434484d5150100c602a804d0002112c0188011000a119c2308c13179a00f406f80690e0a1c1c5ad8e4d0e26315c5f5805700762ff202bc2d3179a0014609805701da024c59f4057811a38345ac83db18c22dcc04e881d171101560268001089600c400880050da61b5436685f908ce11848b68c13007a037c03487070e161d543a780551f6211241f4805721e20a3a02bc6d30d161a343368fd302ca2c3c59f81ad175e2e242bc847b038631843f481e116790156000844b0022118401e804d08ce001460980df00d21c1c37e870516b61d942fc80310a3a1b4c36a86cd000e0a3c5e6800518260e7c197828104f634fc326871117fa07c45b982b11d7605c40e5877f041d013658b8467000300c400880050d121a1c02b86370bf2000457f8af5009a2c2c303860b16362be462b87390eba2b9477d81150111013657a800515fe1b4c34486d50d16109424b809f055a2b94033809309ae137c38a90cd1d36034462b82d315f100060088039096e000422a8bc31e6a036428e805500990006344868700ae001431b85f90c1612dc0388f3501b2216428e8055000e00045a3407180721a2434380570c6e17e4305845501c22f8462b8e4d0e0a01c202bc057162d024612f8b028087112c002905d172d00c600886890d1612dc0218467007200c457a845517863cd41f688b70a3a0132018c0310022010c34484670072182c30384b70bf21a2c04884e7084a03b405180e1800a2bfc22a8c08812300e401885f9000a1a24345809115fe305c5ea84551d823024726849707da22dc3828b2d0b522d1a048c031007217e436986890d160244205851d087a001c00088b70147028c22a8af90e722b92000cb450e720002051cbe10e722cd2048c039022a21640488be108aa2be2048c5f903e62eac3ae8e4d1df61c140388b0b163602262598b0c80e31a1c345915d0aaa152c555406780721a2c07588ec8087001458b8c13179a30f401a8043175d015e25b86d30daa1b3401c80891e6a036428e805502b500c602b8b171aba31245d780310e1a1bbc0028c1308f230f202bc6890d0e119c31b4043838e0f340bc8668807b01c4585804315e9004602b8010805b) (ReplayFast.packedGroup 6 0x12fc03440b1802202ac2ed8431015a00bc00886350862408435f8d6f086e19d47d886cf00a502b600880ab0c6a10c403e875922521ef40668f60815700448108011015a3a1c69580ab20c6347c0798d290c620142055c011015a3a1c69580ab0eb60142056c0110156033c223875b0c8a014469540ab802202a408680a10156321475b84a11c221b3c368833b00dd02ae00880a9014a02c468f85b520c6130c7bc8d2719de170445a40a9a0420042017c0a500fe00ba053c079000e2a62052c0a5190a05e467740a580220434677816502de05d46698cc501fe4484004858d02ba447489280c502650166004882900b1028e566890d033e29f2050c58d0012418c5c0409f80221b940a2409b8dc619442e3409986b6004204bc6350021021631880108103020409e407ba086138a01cc07b00720214647407b992601ec69c402980520042049ccd90a4234ba048c5c11a5d01fe03f88a9117101fe2cc807e811f163488e8bfb0a29022e29d8535153101fe2ca88a080c318ac00840598df60082024c6990dc216442cc804c805f18bc6934021809e018200dc0cb1b8d003e0eb8188801b1bec168400b805e138a004c011001204941b6800917ce1b3c077893d0c56006a004c02100923d8c30e84f50b160e0c16690e700121a8c6dc8049004200a4005852d104e38b406280cb017e033400689b305de01fc2da9091001e0914315827a80170b3402c84f50b160e0c3518db9009200842618d87001618ac35c86c7001a26cc178800f048a41c415f864a80b31a8c02486e52202169c603400b8116023c005401b9dc62fc401086a30012006a010c0210eb6043c351800909ea01640de8bc080b318c407740218eb6051c08786a30afa3db431185dd087a1b1c36880ef1d1617bc2f881f900422c82004c0910b020022005c0c500b1002600580088123002c488408d8c32357400886a1220202340088091012e18646ae86a101264404404913b08c206ac2668741001a106c3f286c701920e6204bc4f52275024e62780e6812318640088d5d0d42440420c841f09c501860308052811b105c3b440898226021e02780610a2900e622e8038810b113c01c407b88ae00e203cc54b007101de268803880e7116c01c40718a7e00e2035c537007100162ba800480d315e4002406783520012032c1a50009018e2c1800480c315fc002405b89fa001201dc201007501662dc8e290b6d00ee1218202806b00d409e40159ede0012004c009123100460968009802a0044004858d00760034052840a807700ec488405783460012028c34515a9013e27b80048077005408f8008802b2a0403088f0802300240188011166e2a02008c009006223c2004c00900c20042004c7710022018401d80090a9200e483781268013045c004801102ce013c18f820d043a005201dc01100c22a82008c10511f2004447881310636050a008c8f710621624008803b00a2045a008c051022e20c402880090dd22064028883100ae01cc6f780a71d86004202bc83100a2002402b86af04e2095c13780850021015e3748397036e2dac3f183e5176a07642e984db014d01462a688470a9200e4837805080ab038c05d40538ae60012026cf530009012e19082ab0f7501165a7869e800300041a8404380020d3201ec001094900ee0008488806f00046a740358efe02ca019c4c3008900c60558031181e0012018c58b082643242ad89110a86016401583fc805f102c25b9040801f00047ff82b88013045c00780090d5e00e42aa80fb10be044c0a08ef280230004461400f801e36e461a817a801f00e461a80ea8013003c49f40078aa200e2002cac3120a067c53940018002001c2348007000201f436986cd0d0e1a2c0028439111500160088009000a00bc60b8c5d0cc23192017c0070002004403e80050d0e27942fd802e8023000423580078062002400086890cd6199c3438011000e00cc19640078062000406387ad00121b4c33586670daa1b3414780070a3a4524019c25d0c2d00460088031800200cc61280f1000a300c0048c2f006200e4343868b006a12dc60f8453185609b41308bbb000600dc8a486fb088235242fc8c2107d2315c258875d1df611fc2ad800518061b4c3668b9b0ba2014c0e085ba806f00145dd800108a630ac130800303e6059434486670cde1b54343866d0a3a3e3409b8b650a5a07345718c1b03c235f41528117122500ce01c844d006a307a018c0010da61b34343868b124e122c28e8217015900be609865918b5004613a800080131a1c0188011118a0024344868b154614d404384390c89004601b8009805e000436986d50d9a00e4021818104ea00241478453006a2d2a004c043005e000401d80050daa00cc156836706b20a9414180e9006218e4369866f0d9a1a1c345868d001224d44c289ff05e600442e8859114a63ad45578375139d00260048038807709a40004033829a00c636986d5006200f4089804b037200cc01d404b806e00f401c853d000d00f601780010da61b54366803d0072010c0c0861f04ea0a3a021c0010da61b54345868d00c900f60178001007a05fc0c08f94807b00c40009153005e001436986d50d9a1a2c01d80a904ea053c03d828e807700bc00080050cce19bc8a98879015100c6018803b006e041a01dc68b1f8900c636986cd0ba1)) (q (ReplayFast.packedGroup 6 0x44c003400d8006435a005c0090c5e164418680a30d321b843f7877d0112007a001c00300620414540400799ea00d2001c015000e006475b802d00121b3c01580a10816000c18c80470c3a435400e9108800f005405080030016001c0048013011e1b1c06f80250df6003417c8021105200f2010c02b01be0024010807f1a7a0254649400d8d9e1b1c01580df004a00240b5809d0c3a144c01e804f0072008c0334007802602840018009002a023c36886cf01be0b34006841f1e6a102c08b88bd02d60f7c0d69051000e0452006c6cf01be0032005c0090d9e037c0054003805600240828ee90ff6000a019c2f30fde1fc43f9877d0f061e6418890e513d5000e0928002805f447c001402d84ba000a015c0e1000500a606e8002804b036c001401580ba000a009c0990005003e4c0811b1239000e00180250026043c08c8029117a142404585471561000e00980bb023201f47b08003002a004c08786ad017e032c05d8097015201f4007864717de02aa012c013012e01d433a80e50d9e04640018015005202a40128a8f1aba144a012c013012e01d433b80e50da202ec0878119000600540148025153200ac0168d2d097202d40cd80ff1a3500b655280c71db225fa015c59715490096009809700ea19d407286cf0006005401480310a260e0c0d54013800600540548d5d002603ac3678003002a03bc05484b7180201ea00dc0df0ba1004e001801501524522001c029004a000c07780130036028c05683a5132d006e001811900ed004e00180ef00521324054801b00262a6c5634013800602a408c8025022e03ac36784c90052004c540401b8006046401280290152006c08b886f0b6a01440168d248037000c08c80290152006c2da864500a200b4699401b800603bc26484c5098633d473780a2802730042da849c800700a4015810f000602b4012802b012e13240178033021a00a408780031162004c09e899715620bcc330804480270fc40974003804a00ac04b84c90066010c00d80e50da202a40098cf5022e21bc01d80030bfa0244679403b816200ec326401b804a00ac054810f003602d4019809700a5010e019802b012e039436886cf021e0094264802f015201b402180b50036014e68d86551a39010e054802b01aa010c322809280870094264802f012e043c05480430caa04ba021c4c9116619540094033804a00a4080802b00660e7c04b80750cee0394368802501520e0469f8465132609fc6618064806700ac04b80750cea0394367810f01523ec4021803300a5010e01580970992039436780a91f621274322810f005218bc021801314f1010e317865519e634bc2e28a448037006c602402b8152418c01284c9015200b42238c63022e173c01540258152036405d80ed023a1b1c02a8025005a111c02180cf019a00ac18080bc804b03f4054802500ab00a407e800900aa311c076807300dd01560398121005202ec07686d101fa132402a827304da03ec124814880e702ec05482290012043403990a922420152039c009017602a4114802901da1b3c26491190212011c75883f5101e12745404055805a01cc641402b898a130c6908d170b7e028a014c0a9005204140504029810a01d4339812701ce01d433981230a5e306447840278052042c4bd40238b261664051401d818603040158027004600742218d9100c209143258916805f00bc02a403d8b1a144c26186830a4600f2025c4c30b1a0024224899316a900a6014804a8023415c00840b5805202d205bc0b70021049e4b18010807700a401d412587260042090c1210021048e8898010823f00a4567411d8a06004208cc4310021045e014821e822b00a418e411180520cd2087c5db0021042e01482aa820f2da40084105821e0042081c93d002104060148870810700a404140ff80520d8a07ec6dd002103ee893801081ef445400840f39baa0042078d02d002103be7bc801081db39ec00840eb9c220042074c7470021039e360801081cb35bc00840e38d720042070c6b70021037e372801081bb1ad400840db8d66004206cc6a50021034e351801081a31a8400840c980522812063c02913fd031601489f6817b00a41e240b180520f02056c029141d02ae01482ee814b00a443a40758d7e0042034c02911bd019e55e85951561019601482fc80c7067c448405d86da004202bc97f12e6067c4674055802210c401480110eb236b403e86350ce611d43de8fb107da033c061864705de258c72b842d031500be03e89ca802b004405580152252015200ac011002a02ac2ed8431015a00bc0324055805202b40528083143d005600880150156176c2188635015a00bc086804d00ae018c31f80050da219d435d4015802200a46778015016202ac2ed84310c6a02b401780a51a52042c2dc8d190382076c0ef8ce119a603f402a808306e206643a1822f0006096432e8d1280ab004489480aa802b004405591290052004405585db086202b401780a5043e3464041801500ca338200ac029002202ac05680a5043e34640418371002a331421880cd02c2334c07c805d038e129c05885db005e06643a18055045e344c12c8002802b004401480ab016201d42ed8431015a00bc052810d0176087c68c808300ce04ec0318065009e01a400a4067819e009c0338309071102ee894801080d3) (q (ReplayFast.packedGroup 5 0x18400140058006025c09e800b00f2001400380151181001604b800b00f218640038013002a18ec052811f10be1fb4002829c801700040038aa50002031c0038013002a225c4bf83a500663c02004c0970005001e0428002800b0e9431d86031b7a017c0f987ef0fe21df43c187b51b6627ac01f80f90422005c3a980411371000e00a8003109200140018062800b22f4001c10d0026000c09e811b0012000c0ba8001000604f408d80c70016001400380f70fda0f443ca8783013e000408d80c7001e2ec406a40058002002c0b2813d0006046c0638011010236fc0f387910f2e1fb46a287ab1d96026c2c88595000a003406a80af11e90046000800b027a000c08d80c701be03dc079801105e600cc78080d50b1204a2008c001018e003c0ba87ec8017000409e80030236031c07f83a50022000400580808007000c0b3400d800214ec54740078002029a001c003003203dc06480010a6a031a001c0030036003400e8007002614d44c44007800e007400d8003002614d4468400781be001c00f803701ae067c4f0401f803a14d400d8a6c803b000c00980011305006e07b8019801a000c0098998801b000c005c0010026151c02b40078002000c00380f70026261c2a3899c800f000400180070026261a003c5350006004c4c7400580b6040c36780048007000400180c70a6a01e42a380c901ee02b4062877900d1000e6d9877b0efa1e043c98007001614d42a380a301ee000a005cdb30ef61e043be8793000e00260008aac800f27ac1d284d8800b034c1e78004800729bc55e819f120500060008003017100060098001000e000c074804a800f000400380b1001200340b2808f003233d400583de803300040188026801b000400380b10042007c67a400b8b1a000c239846f20ce038a000c0030036000400385bd003a02c400480590c5e006467a40018052163400385bd01620024289867b0d06013c317800100d60442000c00119e9001e00480070016001c08a800d0006002404b80e3020e19d40178c27011a11bc04e8021802a020a00ec0090017005408880710105001e00e80070b0a002a00ec00d000f00245598007003a007e233858d0006038c33a84610a25007600380190006006e07180d10141006600480290b1a0064289867b0d06000200cc0092275002e00d8003001244ec59480b6800f059c00680b301621424186907900160064003801d031e06440518599009233dc69a87ef0efa03d400f803f02ea42942d1401d99c60bd42cc851f0a421e24380899c800f163400680030012063400381131016146c28a80f12162118c0668440803300340268087031a) (ReplayFast.packedGroup 0 0x9021a001c0018005000200540028079117500060008a9e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33215 : (runProg 6 (evenMask 217) (s33215,get4 s33215 0) p33215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h80 h84 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s33215 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4213 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z5615,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u38 38),Z6492,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2634 u35 35)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4842,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1022 84),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1898,(R Z6839 u28 28),Z1898,Z1898⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5988,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),(R Z7578 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3333⟩,⟨⟨Z586,Z5468,Z586,Z586⟩,⟨Z1495,(R Z6254 u28 28),Z1495,Z1495⟩,(R u126 Z2382 126),Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4473,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z5654 u38 38),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1757,(R Z6546 u28 28),Z1757,Z1757⟩,(R (R Z2690 u20 20) u50 50)⟩,⟨⟨(R u78 Z291 78),Z4869,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1108,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1108,Z1108⟩,⟨(R Z1974 u118 118),Z6888,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z462 u14 14),(R (R Z5336 u53 53) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1341,Z6032,Z1341,Z1341⟩,⟨(R u44 Z2196 44),(R Z7745 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3385⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1554,(R Z6318 u80 80),Z1554,Z1554⟩,Z2425,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4716 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z944 84),Z5678,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6598,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2842⟩,⟨⟨(R u71 Z321 71),(R (R Z4893 u50 50) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5822 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z7097 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3123 u108 108)⟩,⟨⟨Z514,(R Z5406 u50 50),Z514,Z514⟩,⟨Z1388,Z6100,Z1388,Z1388⟩,(R u44 Z2252 44),Z3443⟩,⟨⟨Z705,Z5522,Z705,Z705⟩,⟨(R Z1601 u127 127),Z6368,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u44 Z2461 44),Z3754⟩⟩,⟨⟨⟨Z141,(R (R Z4809 u53 53) u117 117),Z141,Z141⟩,⟨(R u84 Z1006 84),(R Z5707 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u99 Z1845 99),Z6702,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u56 Z2897 56)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),(R (R Z5864 u53 53) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2074,(R Z7357 u28 28),Z2074,Z2074⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z544 u67 67),Z5436,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1433,Z6190,Z1433,Z1433⟩,(R (R Z2320 u46 46) u61 61),Z3503⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5573 u50 50) u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1655 u80 80),Z6418,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u121 Z2542 121),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z856 65),(R Z5624 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,Z6502,Z1740,Z1740⟩,(R u99 Z2647 99)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4848 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z1920 u117 117),(R Z6846 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5996,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,(R Z7592 u28 28),Z2136,Z2136⟩,Z3353⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5474,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1499,Z6286,Z1499,Z1499⟩,(R u126 (R u78 Z2390 78) 126),Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4537 u38 38) u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R Z5661 u38 38),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1761,(R Z6560 u28 28),Z1761,Z1761⟩,Z2700⟩,⟨⟨(R u7 Z303 7),(R Z4875 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1126 u118 118),(R Z5782 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1981 7),Z6892,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z472 78),(R (R Z5359 u53 53) u117 117),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1365 u28 28),Z6052,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u99 Z2233 99),(R Z7761 u28 28),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3412⟩,⟨⟨Z644,(R Z5502 u127 127),Z644,Z644⟩,⟨Z1564,(R Z6332 u80 80),Z1564,Z1564⟩,Z2432,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4780 u22 22) u53 53) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R Z5687 u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6622,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R u71 Z326 71),(R Z5196 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z7136 u28 28),Z2030,Z2030⟩,(R u126 Z3198 126)⟩,⟨⟨Z519,(R Z5420 u38 38),Z519,Z519⟩,⟨Z1392,(R Z6130 u28 28),Z1392,Z1392⟩,(R u44 Z2256 44),Z3469⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u127 127),Z6390,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2482,Z3787⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4818,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),(R (R Z5719 u38 38) u50 50),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1851 99),Z6713,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5252 u22 22) u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),Z5962,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2080 u120 120),(R Z7418 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3306 126)⟩,⟨⟨Z548,(R Z5443 u38 38),Z548,Z548⟩,⟨(R u84 Z1438 84),Z6200,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2330,Z3521⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5583 u53 53) u117 117) u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1659,Z6440,Z1659,Z1659⟩,Z2589,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4405 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5637 u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1746,Z6524,Z1746,Z1746⟩,(R u99 Z2656 99)⟩,⟨⟨Z247,(R (R (R Z4855 u38 38) u53 53) u117 117),Z247,Z247⟩,⟨Z1060,(R (R Z5757 u53 53) u117 117),Z1060,Z1060⟩,⟨Z1954,Z6861,Z1954,Z1954⟩,(R u57 Z3019 57)⟩,⟨⟨Z436,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6010,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2180,Z7626,Z2180,Z2180⟩,Z3372⟩,⟨⟨Z618,Z5481,Z618,Z618⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z6296 u80 80),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,Z2401,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4567 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,(R Z5666 u50 50),Z915,Z915⟩,⟨(R u99 Z1793 99),(R Z6568 u28 28),(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u84 Z2707 84)⟩,⟨⟨(R u7 Z309 7),(R Z4883 u50 50),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R Z5796 u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z6898,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z479 78),(R Z5376 u50 50),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1373,(R Z6062 u28 28),Z1373,Z1373⟩,⟨(R u44 Z2244 44),(R Z7768 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3420⟩,⟨⟨(R u78 Z695 78),(R Z5510 u38 38),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1580,(R Z6344 u80 80),Z1580,Z1580⟩,(R Z2448 u127 127),Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4792,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R Z5692 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,Z6664,Z1831,Z1831⟩,(R u56 (R u54 Z2881 54) 56)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5213 u22 22),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5849 u53 53) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2047 56),(R Z7217 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3203 126)⟩,⟨⟨Z526,Z5424,Z526,Z526⟩,⟨Z1423,Z6162,Z1423,Z1423⟩,(R u44 Z2260 44),Z3475⟩,⟨⟨(R u7 Z722 7),(R Z5550 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6400,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2503 u80 80) u108 108),Z3830⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4825 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1014 84),(R Z5725 u38 38),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1860,(R Z6749 u80 80),Z1860,Z1860⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5970 u80 80),Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R (R Z7451 u28 28) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R u44 Z555 44),Z5452,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1447,Z6224,Z1447,Z1447⟩,Z2339,Z3545⟩,⟨⟨Z811,Z5589,Z811,Z811⟩,⟨(R u65 Z1694 65),Z6452,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2608 u118 118),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4437,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),(R (R Z5642 u50 50) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1753,Z6532,Z1753,Z1753⟩,Z2666⟩,⟨⟨(R u78 Z287 78),(R (R Z4864 u53 53) u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1074 u117 117),(R (R Z5770 u53 53) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1965,Z6884,Z1965,Z1965⟩,(R u57 Z3030 57)⟩,⟨⟨Z454,(R (R (R Z5308 u22 22) u53 53) u117 117),Z454,Z454⟩,⟨Z1337,Z6024,Z1337,Z1337⟩,⟨Z2187,(R Z7736 u28 28),Z2187,Z2187⟩,Z3378⟩,⟨⟨Z625,(R (R Z5490 u53 53) u117 117),Z625,Z625⟩,⟨(R u126 Z1544 126),(R Z6308 u80 80),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2413,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5672,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1799 99),Z6584,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2825⟩,⟨⟨(R u7 Z316 7),(R Z4888 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5803 u50 50) u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z6999 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u78 Z485 78),(R (R Z5393 u53 53) u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1379,Z6082,Z1379,Z1379⟩,⟨(R u44 Z2248 44),Z7809,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3427⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z5514,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1585,Z6360,Z1585,Z1585⟩,(R Z2452 u127 127),Z3732⟩⟩,⟨⟨⟨Z87,Z4800,Z87,Z87⟩,⟨(R u84 Z1002 84),(R (R Z5698 u53 53) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 Z1835 44),Z6680,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z337 7),(R Z5228 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R (R Z5856 u50 50) u127 127),Z1177,Z1177⟩,⟨Z2061,(R Z7256 u28 28),Z2061,Z2061⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨Z538,(R Z5432 u38 38),Z538,Z538⟩,⟨(R u84 Z1428 84),(R Z6176 u80 80),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u44 Z2267 44),Z3495⟩,⟨⟨(R u71 Z745 71),(R (R Z5562 u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1639,(R Z6410 u28 28),Z1639,Z1639⟩,(R u57 Z2521 57),Z3858⟩⟩,⟨⟨⟨Z185,(R Z4837 u127 127),Z185,Z185⟩,⟨(R u84 Z1018 84),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1893 u38 38),(R (R Z6783 u28 28) u80 80),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5978,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),(R Z7481 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3323⟩,⟨⟨(R u44 Z564 44),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6240,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2346,Z3550⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6476,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2613,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4216 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z5616 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z6494 u28 28),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,Z2635⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4843 u50 50),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5741 u38 38) u50 50),Z1023,Z1023⟩,⟨Z1899,(R Z6840 u28 28),Z1899,Z1899⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5284 u22 22) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5990 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R Z7588 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3341⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5469 u53 53) u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1496,(R Z6256 u28 28),Z1496,Z1496⟩,(R u126 (R u78 Z2384 78) 126),Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4485,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R Z5655 u38 38),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1758,(R Z6548 u28 28),Z1758,Z1758⟩,Z2694⟩,⟨⟨Z292,(R Z4870 u50 50),Z292,Z292⟩,⟨Z1114,(R Z5777 u50 50),Z1114,Z1114⟩,⟨(R Z1975 u118 118),Z6889,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u78 Z467 78),(R (R Z5348 u53 53) u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1358,Z6036,Z1358,Z1358⟩,⟨(R u99 Z2226 99),(R Z7746 u28 28),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3386⟩,⟨⟨(R u78 Z632 78),(R Z5497 u50 50),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1557,(R Z6320 u80 80),Z1557,Z1557⟩,Z2426,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4768 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R Z5679 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6600,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2843⟩,⟨⟨(R u71 Z322 71),(R (R Z4894 u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7129 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z515,(R (R Z5408 u53 53) u117 117),Z515,Z515⟩,⟨Z1389,Z6114,Z1389,Z1389⟩,(R u44 Z2253 44),Z3445⟩,⟨⟨(R u7 Z707 7),Z5525,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1602 u127 127),Z6370,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2463,Z3756⟩⟩,⟨⟨⟨Z159,(R Z4812 u127 127),Z159,Z159⟩,⟨(R u84 Z1007 84),(R Z5708 u38 38),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 Z1847 99),Z6708,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z342 7),(R Z5245 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R (R (R Z5871 u53 53) u117 117) u127 127),Z1210,Z1210⟩,⟨(R Z2077 u120 120),Z7367,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z545 u67 67),(R Z5437 u50 50),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u84 Z1434 84),Z6192,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2321 u61 61),Z3505⟩,⟨⟨(R Z754 u80 80),(R (R Z5576 u50 50) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1656 u80 80),Z6428,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u121 Z2547 121),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4248 u22 22),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z859,Z5625,Z859,Z859⟩,⟨Z1741,Z6512,Z1741,Z1741⟩,(R u99 Z2649 99)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4849 u38 38),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),Z5753,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1921 u117 117),(R Z6847 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z428 65),(R Z5296 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,Z5998,Z1282,Z1282⟩,⟨(R u44 Z2140 44),(R Z7594 u28 28),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3355⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5475 u50 50),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u126 Z1530 126),Z6288,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2391 126),Z3609⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,Z5663,Z908,Z908⟩,⟨Z1762,(R Z6562 u28 28),Z1762,Z1762⟩,(R u84 Z2701 84)⟩,⟨⟨(R u7 Z305 7),Z4876,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1127 u118 118),(R (R Z5784 u53 53) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),Z6893,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u78 Z473 78),Z5361,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1369,Z6056,Z1369,Z1369⟩,⟨(R u99 Z2235 99),(R Z7762 u28 28),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3413⟩,⟨⟨Z651,(R (R Z5504 u53 53) u117 117),Z651,Z651⟩,⟨Z1566,(R Z6338 u80 80),Z1566,Z1566⟩,Z2434,Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4782 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),Z5688,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z6626,Z1818,Z1818⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5841 u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,(R (R Z7192 u28 28) u80 80),Z2035,Z2035⟩,(R u126 Z3199 126)⟩,⟨⟨Z522,Z5421,Z522,Z522⟩,⟨Z1393,Z6138,Z1393,Z1393⟩,(R u44 Z2257 44),Z3470⟩,⟨⟨(R u7 Z716 7),(R (R Z5541 u38 38) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z6392,Z1606,Z1606⟩,Z2488,Z3789⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4819,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1011 84),(R Z5720 u38 38),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 Z1854 99),Z6731,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z5964,Z1222,Z1222⟩,⟨(R Z2081 u120 120),(R Z7439 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u44 Z550 44),Z5444,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1439,Z6212,Z1439,Z1439⟩,Z2332,Z3522⟩,⟨⟨(R Z780 u14 14),(R Z5586 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1666 1),Z6442,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2596,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4408 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z5638 u50 50),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1749,Z6526,Z1749,Z1749⟩,(R u99 Z2658 99)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4859,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1070,Z5759,Z1070,Z1070⟩,⟨Z1955,Z6875,Z1955,Z1955⟩,(R u57 Z3020 57)⟩,⟨⟨Z440,(R (R Z5301 u22 22) u50 50),Z440,Z440⟩,⟨Z1317,Z6012,Z1317,Z1317⟩,⟨(R Z2183 u108 108),(R Z7692 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3373⟩,⟨⟨(R Z620 u14 14),(R (R Z5484 u53 53) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1539 126),(R Z6300 u80 80),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2402,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4608 u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5668 u53 53) u117 117),Z917,Z917⟩,⟨(R u99 Z1794 99),Z6572,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u84 Z2708 84)⟩,⟨⟨(R u7 Z312 7),Z4884,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R (R Z5798 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6899,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3104⟩,⟨⟨Z481,(R (R Z5378 u53 53) u117 117),Z481,Z481⟩,⟨Z1375,Z6068,Z1375,Z1375⟩,⟨(R u44 Z2245 44),Z7775,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3422⟩,⟨⟨(R u78 Z696 78),Z5511,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1581,(R Z6348 u80 80),Z1581,Z1581⟩,Z2449,Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4793 u50 50),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R Z5693 u50 50),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 Z1832 44),Z6666,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u56 (R u54 Z2882 54) 56)⟩,⟨⟨Z334,(R (R Z5216 u22 22) u50 50),Z334,Z334⟩,⟨(R u71 Z1172 71),(R Z5852 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u38 38),(R Z7252 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3205 126)⟩,⟨⟨Z529,(R Z5425 u50 50),Z529,Z529⟩,⟨(R u84 Z1425 84),Z6164,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u44 Z2261 44),Z3488⟩,⟨⟨(R u7 Z723 7),(R Z5558 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,Z6404,Z1633,Z1633⟩,(R Z2504 u80 80),Z3833⟩⟩,⟨⟨⟨Z182,Z4830,Z182,Z182⟩,⟨(R u84 Z1015 84),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1863,(R Z6754 u28 28),Z1863,Z1863⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R Z5972 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),(R (R Z7452 u28 28) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3320⟩,⟨⟨Z557,(R Z5454 u38 38),Z557,Z557⟩,⟨Z1461,Z6226,Z1461,Z1461⟩,Z2342,Z3546⟩,⟨⟨(R u1 Z814 1),(R Z5592 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z6456 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2610,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R (R Z5643 u53 53) u117 117),Z897,Z897⟩,⟨Z1754,(R Z6534 u28 28),Z1754,Z1754⟩,(R u56 Z2671 56)⟩,⟨⟨(R u78 Z288 78),Z4866,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1075 u117 117),Z5772,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1968,Z6885,Z1968,Z1968⟩,(R u57 Z3031 57)⟩,⟨⟨Z456,(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),Z456,Z456⟩,⟨Z1338,Z6026,Z1338,Z1338⟩,⟨(R Z2188 u108 108),(R Z7739 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3380⟩,⟨⟨(R u78 Z626 78),Z5492,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z6310 u28 28) u80 80),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2415,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),Z5673,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1802 99),Z6592,(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R u56 Z2830 56)⟩,⟨⟨(R u7 Z317 7),(R Z4889 u50 50),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5805 u50 50),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R Z7038 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3119⟩,⟨⟨Z490,(R (R Z5399 u53 53) u117 117),Z490,Z490⟩,⟨Z1381,Z6084,Z1381,Z1381⟩,⟨(R u44 Z2249 44),Z7810,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3428⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5515 u50 50),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1590,(R Z6362 u28 28),Z1590,Z1590⟩,(R Z2453 u127 127),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5701 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u44 Z1836 44),Z6682,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1182,Z1182⟩,⟨Z2067,Z7286,Z2067,Z2067⟩,Z3231⟩,⟨⟨(R Z540 u67 67),Z5433,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u84 Z1429 84),Z6180,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2295,Z3498⟩,⟨⟨(R u71 Z746 71),(R Z5565 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,(R Z6412 u28 28),Z1641,Z1641⟩,(R u57 Z2522 57),Z3859⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4838 u38 38),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1019 84),(R Z5736 u38 38),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6784 u80 80),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u1 Z392 1),(R Z5275 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5980,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z7486 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3324⟩,⟨⟨Z574,(R (R Z5463 u38 38) u127 127),Z574,Z574⟩,⟨Z1485,Z6244,Z1485,Z1485⟩,Z2347,Z3563⟩,⟨⟨(R u65 Z843 65),(R (R Z5607 u38 38) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6484,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2617,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4228 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z5621 u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1736 u50 50),(R Z6496 u28 28),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u99 Z2642 99)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4845 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u22 22),(R (R (R Z5743 u38 38) u53 53) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1902,(R Z6843 u28 28),Z1902,Z1902⟩,(R u121 Z2964 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5992 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z7589 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5471,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1497,Z6260,Z1497,Z1497⟩,(R u126 Z2386 126),Z3589⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4488,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R Z5658 u38 38),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1759,(R Z6550 u28 28),Z1759,Z1759⟩,Z2695⟩,⟨⟨(R u78 Z293 78),(R (R Z4872 u53 53) u117 117),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1124 u118 118),(R (R Z5778 u50 50) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1976 u118 118),Z6890,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3048 121)⟩,⟨⟨Z469,Z5353,Z469,Z469⟩,⟨(R Z1363 u28 28),(R Z6044 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u99 Z2230 99),(R Z7747 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3388⟩,⟨⟨(R u78 Z635 78),(R (R Z5498 u50 50) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1560,(R Z6328 u80 80),Z1560,Z1560⟩,Z2427,Z3641⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4772 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),Z5680,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6610,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R u71 Z324 71),(R (R Z4899 u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5834 u53 53) u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7132 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z517,(R (R Z5413 u53 53) u117 117),Z517,Z517⟩,⟨Z1390,Z6118,Z1390,Z1390⟩,(R u44 Z2254 44),Z3446⟩,⟨⟨(R u7 Z710 7),(R Z5534 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1603 u127 127),Z6380,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u44 Z2472 44),Z3762⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4813,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1848 99),Z6710,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z343 7),(R (R Z5247 u22 22) u38 38),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1213 84),Z5954,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2078,Z7391,Z2078,Z2078⟩,(R u126 Z3302 126)⟩,⟨⟨Z546,(R (R Z5439 u53 53) u117 117),Z546,Z546⟩,⟨(R u84 Z1435 84),(R Z6194 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2323,Z3517⟩,⟨⟨Z775,(R (R Z5577 u53 53) u117 117),Z775,Z775⟩,⟨(R Z1657 u80 80),Z6430,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u121 Z2548 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4356 u53 53) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5631 u127 127),Z864,Z864⟩,⟨Z1743,Z6514,Z1743,Z1743⟩,(R u99 Z2651 99)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4850 u38 38),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z5754,Z1051,Z1051⟩,⟨(R Z1923 u117 117),Z6858,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5297 u22 22) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨(R u44 Z2151 44),(R Z7595 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3357⟩,⟨⟨Z599,(R (R Z5477 u53 53) u117 117),Z599,Z599⟩,⟨(R u126 Z1533 126),Z6292,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 (R u78 Z2393 78) 126),Z3610⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4540 u38 38) u53 53) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z909,Z5664,Z909,Z909⟩,⟨Z1763,(R Z6564 u28 28),Z1763,Z1763⟩,(R u84 Z2702 84)⟩,⟨⟨(R u7 Z306 7),(R Z4877 u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z5785 u53 53) u117 117) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),Z6895,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u78 Z477 78),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1370,Z6058,Z1370,Z1370⟩,⟨(R Z2238 u108 108),(R Z7766 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3415⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5505 u53 53) u117 117) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1571,(R Z6340 u80 80),Z1571,Z1571⟩,Z2438,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4788 u38 38),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u67 67),(R (R Z5689 u53 53) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u44 Z1829 44),Z6628,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z5210 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R (R Z5842 u50 50) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2036 56),(R Z7193 u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u126 Z3200 126)⟩,⟨⟨Z523,Z5422,Z523,Z523⟩,⟨Z1421,Z6150,Z1421,Z1421⟩,(R u44 Z2258 44),Z3471⟩,⟨⟨(R u7 Z719 7),Z5544,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z6394,Z1614,Z1614⟩,(R Z2501 u108 108),Z3799⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4820 u50 50),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1012 84),(R (R (R Z5721 u38 38) u53 53) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1856,(R Z6733 u80 80),Z1856,Z1856⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z364 71),(R Z5256 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),Z5966,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2082 u120 120),(R (R Z7444 u28 28) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3317⟩,⟨⟨Z551,Z5447,Z551,Z551⟩,⟨(R u84 Z1440 84),Z6214,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2334,Z3524⟩,⟨⟨(R Z782 u14 14),(R Z5587 u38 38),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6444,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2602,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4420 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1750,Z6528,Z1750,Z1750⟩,(R u99 Z2659 99)⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4861,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1072 u117 117),Z5766,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,Z6876,Z1957,Z1957⟩,(R u57 Z3022 57)⟩,⟨⟨Z443,(R (R (R Z5302 u22 22) u50 50) u127 127),Z443,Z443⟩,⟨Z1328,Z6020,Z1328,Z1328⟩,⟨(R Z2185 u108 108),(R Z7695 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3375⟩,⟨⟨(R Z621 u14 14),(R Z5487 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 Z1541 126),(R Z6304 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2404,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4636 u53 53) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z5670,Z935,Z935⟩,⟨(R u99 Z1796 99),Z6580,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u84 Z2712 84)⟩,⟨⟨(R u7 Z313 7),(R (R Z4885 u53 53) u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1137 7),Z5800,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z6900,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3106⟩,⟨⟨(R u78 Z483 78),Z5380,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1376,Z6070,Z1376,Z1376⟩,⟨(R u44 Z2246 44),Z7788,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3424⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5512,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1582,Z6356,Z1582,Z1582⟩,(R Z2450 u127 127),Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4795 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u44 Z1833 44),Z6672,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u56 Z2884 56)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,(R Z7254 u28 28),Z2057,Z2057⟩,(R u126 Z3206 126)⟩,⟨⟨Z532,(R (R Z5427 u53 53) u117 117),Z532,Z532⟩,⟨Z1426,Z6168,Z1426,Z1426⟩,(R u44 Z2262 44),Z3489⟩,⟨⟨(R u7 Z725 7),Z5559,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,Z6406,Z1634,Z1634⟩,(R (R Z2505 u80 80) u108 108),Z3835⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4832 u50 50),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1016 84),(R (R Z5731 u38 38) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1870 u108 108),Z6755,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z386 u80 80),(R Z5268 u22 22),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1242 57),Z5974,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2112 121),(R Z7456 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3321⟩,⟨⟨(R u44 Z559 44),(R Z5456 u38 38),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6232,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2344,Z3547⟩,⟨⟨(R u1 Z817 1),(R (R Z5594 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6460,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R Z2611 u118 118),(R Z3984 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4455 u53 53) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R (R (R Z5649 u53 53) u117 117) u127 127),Z899,Z899⟩,⟨Z1755,(R Z6536 u28 28),Z1755,Z1755⟩,(R u56 Z2672 56)⟩,⟨⟨Z289,(R Z4867 u127 127),Z289,Z289⟩,⟨Z1103,(R Z5773 u127 127),Z1103,Z1103⟩,⟨(R Z1971 u118 118),(R Z6886 u80 80),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3032 57)⟩,⟨⟨Z460,Z5322,Z460,Z460⟩,⟨Z1339,Z6028,Z1339,Z1339⟩,⟨Z2189,(R Z7740 u28 28),Z2189,Z2189⟩,Z3382⟩,⟨⟨(R u78 Z628 78),(R Z5493 u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z6312 u28 28) u80 80),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2417,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4687 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z5674 u50 50),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1805 99),Z6594,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u56 Z2831 56)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4890 u50 50) u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5806 u50 50) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7043 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R Z3120 u108 108)⟩,⟨⟨Z493,Z5401,Z493,Z493⟩,⟨Z1384,Z6092,Z1384,Z1384⟩,⟨(R u44 Z2250 44),Z7846,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3430⟩,⟨⟨(R u78 Z703 78),(R (R Z5517 u53 53) u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1591,(R Z6364 u28 28),Z1591,Z1591⟩,Z2454,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5703 u53 53) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1837,Z6686,Z1837,Z1837⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨(R u7 Z339 7),(R Z5235 u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1191 56),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2069,Z7292,Z2069,Z2069⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z541 u67 67),Z5434,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1430,Z6184,Z1430,Z1430⟩,Z2310,Z3500⟩,⟨⟨(R u71 Z748 71),(R Z5566 u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1653 u80 80),Z6414,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u121 Z2535 121),Z3860⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4839,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1020 84),(R (R Z5737 u38 38) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z6791 u80 80),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5279 u22 22) u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5984,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R Z7491 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3325⟩,⟨⟨Z575,Z5466,Z575,Z575⟩,⟨Z1487,Z6248,Z1487,Z1487⟩,(R u126 Z2377 126),Z3564⟩,⟨⟨(R u65 Z845 65),Z5608,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z6486,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2620,(R (R Z4036 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4239 u22 22) u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z5623,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1738 u38 38) u50 50),Z6500,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R u99 Z2645 99)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4847,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5748 u38 38) u53 53) u117 117),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1919,(R Z6845 u28 28),Z1919,Z1919⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5292 u22 22) u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5994,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,(R Z7591 u28 28),Z2131,Z2131⟩,Z3352⟩,⟨⟨(R Z596 u108 108),(R Z5472 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1498,Z6284,Z1498,Z1498⟩,(R u126 Z2388 126),Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4524 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1760,(R Z6552 u28 28),Z1760,Z1760⟩,(R u84 Z2696 84)⟩,⟨⟨Z296,Z4874,Z296,Z296⟩,⟨(R Z1125 u118 118),(R (R Z5779 u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1977,(R Z6891 u28 28),Z1977,Z1977⟩,(R u121 Z3058 121)⟩,⟨⟨Z470,Z5356,Z470,Z470⟩,⟨(R Z1364 u28 28),Z6048,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u99 Z2232 99),(R Z7760 u28 28),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3390⟩,⟨⟨Z641,(R (R Z5499 u53 53) u117 117),Z641,Z641⟩,⟨Z1562,(R Z6330 u80 80),Z1562,Z1562⟩,Z2428,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4778 u22 22) u50 50),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R Z5686 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6618,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z5838 u50 50),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z7134 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3195 126)⟩,⟨⟨Z518,(R (R (R Z5414 u53 53) u117 117) u127 127),Z518,Z518⟩,⟨Z1391,Z6126,Z1391,Z1391⟩,(R u44 Z2255 44),Z3447⟩,⟨⟨(R u7 Z713 7),(R Z5535 u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1604 u127 127),Z6382,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2478 u46 46) u64 64),Z3763⟩⟩,⟨⟨⟨Z163,Z4816,Z163,Z163⟩,⟨(R u84 Z1009 84),(R Z5718 u38 38),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 Z1850 99),Z6712,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z344 7),(R Z5248 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1219 84),Z5956,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2079 u120 120),(R (R Z7413 u28 28) u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3303 126)⟩,⟨⟨Z547,Z5441,Z547,Z547⟩,⟨(R u84 Z1437 84),(R Z6196 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2325,Z3519⟩,⟨⟨Z777,(R Z5580 u127 127),Z777,Z777⟩,⟨(R Z1658 u80 80),Z6432,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2556 u117 117),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4392,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5632 u50 50),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1744,Z6516,Z1744,Z1744⟩,(R u99 Z2655 99)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4852 u38 38),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5755 u50 50),Z1054,Z1054⟩,⟨Z1951,Z6860,Z1951,Z1951⟩,Z3018⟩,⟨⟨(R u65 Z431 65),(R (R Z5298 u22 22) u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6008,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2171,(R Z7596 u28 28),Z2171,Z2171⟩,Z3359⟩,⟨⟨Z615,(R Z5480 u127 127),Z615,Z615⟩,⟨(R u126 Z1535 126),(R Z6294 u80 80),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 (R u78 Z2394 78) 126),Z3613⟩⟩,⟨⟨⟨Z35,(R Z4565 u50 50),Z35,Z35⟩,⟨Z910,Z5665,Z910,Z910⟩,⟨Z1764,(R Z6566 u28 28),Z1764,Z1764⟩,Z2706⟩,⟨⟨(R u7 Z308 7),(R Z4882 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z5788 u127 127),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z6896,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071⟩,⟨⟨(R u78 Z478 78),Z5375,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1372,Z6060,Z1372,Z1372⟩,⟨(R u44 Z2243 44),(R Z7767 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3417⟩,⟨⟨(R u78 Z684 78),(R Z5508 u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1579,(R Z6342 u80 80),Z1579,Z1579⟩,Z2440,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z5691,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1830,Z6656,Z1830,Z1830⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u71 Z332 71),(R Z5212 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5846 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2038 56),(R Z7200 u80 80),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u126 Z3202 126)⟩,⟨⟨Z525,Z5423,Z525,Z525⟩,⟨(R u84 Z1422 84),Z6160,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u44 Z2259 44),Z3472⟩,⟨⟨(R u7 Z720 7),Z5549,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6398,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2502 u80 80) u108 108),Z3823⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4822 u53 53) u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1013 84),(R (R Z5724 u38 38) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1857,(R Z6738 u28 28),Z1857,Z1857⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u120 120),Z5968,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2086 57),(R (R Z7448 u28 28) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨(R u44 Z553 44),(R (R Z5450 u53 53) u117 117),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1443,Z6216,Z1443,Z1443⟩,Z2336,Z3525⟩,⟨⟨Z783,Z5588,Z783,Z783⟩,⟨(R u65 Z1692 65),Z6448,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2607 u118 118),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4421,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),(R Z5641 u50 50),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1752,Z6530,Z1752,Z1752⟩,Z2661⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R Z4862 u50 50),(R (R (R Z271 u14 14) u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨(R Z1073 u117 117),(R Z5768 u50 50),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1963,Z6877,Z1963,Z1963⟩,(R u57 Z3029 57)⟩,⟨⟨Z450,(R (R (R Z5303 u22 22) u53 53) u117 117),Z450,Z450⟩,⟨Z1336,Z6022,Z1336,Z1336⟩,⟨(R Z2186 u108 108),(R Z7733 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3376⟩,⟨⟨(R Z623 u14 14),(R Z5488 u50 50),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z6306 u80 80),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2407,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4648 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z5671 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1797 99),Z6582,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R Z2713 u120 120)⟩,⟨⟨(R u7 Z315 7),Z4887,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5802 u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6961 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3115⟩,⟨⟨(R u78 Z484 78),(R (R Z5386 u53 53) u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1377,Z6080,Z1377,Z1377⟩,⟨(R u44 Z2247 44),Z7790,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3425⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z5513,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1584,Z6358,Z1584,Z1584⟩,(R Z2451 u127 127),Z3729⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z5696 u50 50),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1834,Z6678,Z1834,Z1834⟩,(R u56 Z2885 56)⟩,⟨⟨(R u7 Z336 7),(R Z5222 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5855 u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,(R Z7255 u28 28),Z2058,Z2058⟩,(R u126 Z3209 126)⟩,⟨⟨Z535,Z5429,Z535,Z535⟩,⟨Z1427,Z6172,Z1427,Z1427⟩,(R u44 Z2264 44),Z3491⟩,⟨⟨(R u71 Z742 71),(R Z5560 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z6408,Z1637,Z1637⟩,(R (R Z2506 u80 80) u108 108),Z3854⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4834 u53 53) u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1017 84),(R (R Z5732 u38 38) u50 50),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,Z6762,Z1871,Z1871⟩,(R u121 Z2957 121)⟩,⟨⟨Z387,(R (R Z5271 u22 22) u50 50),Z387,Z387⟩,⟨(R u57 Z1248 57),Z5976,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),(R Z7458 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3322⟩,⟨⟨(R u44 Z561 44),(R (R Z5458 u38 38) u50 50),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6236 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2345,Z3548⟩,⟨⟨(R u1 Z823 1),(R Z5601 u38 38),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6472,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R Z2612 u118 118),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4467 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z5652 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1756,(R Z6538 u28 28),Z1756,Z1756⟩,(R u56 Z2683 56)⟩,⟨⟨(R u78 Z290 78),Z4868,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1105,(R Z5774 u50 50),Z1105,Z1105⟩,⟨(R Z1973 u118 118),Z6887,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z461 u14 14),(R (R Z5323 u53 53) u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1340,Z6030,Z1340,Z1340⟩,⟨(R u44 Z2195 44),(R Z7743 u28 28),(R u44 Z2195 44),(R u44 Z2195 44)⟩,Z3384⟩,⟨⟨(R u78 Z629 78),(R Z5494 u50 50),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1553,(R Z6316 u80 80),Z1553,Z1553⟩,Z2423,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4696 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,(R (R Z5676 u53 53) u117 117),Z943,Z943⟩,⟨(R u99 Z1808 99),Z6596,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u56 Z2833 56)⟩,⟨⟨(R u71 Z320 71),(R Z4892 u50 50),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R Z5819 u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R (R Z7072 u28 28) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3121 u108 108)⟩,⟨⟨Z503,(R (R (R Z5404 u50 50) u53 53) u117 117),Z503,Z503⟩,⟨Z1386,Z6094,Z1386,Z1386⟩,(R u44 Z2251 44),Z3441⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5519,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1600,Z6366,Z1600,Z1600⟩,(R u44 Z2459 44),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4807 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1005 84),(R (R (R Z5704 u53 53) u117 117) u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u44 Z1838 44),Z6688,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨(R u7 Z340 7),(R Z5240 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5862 u50 50) u127 127),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2071,(R Z7322 u28 28),Z2071,Z2071⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z543 u67 67),Z5435,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1431 84),Z6188,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2318 u46 46) u61 61),Z3501⟩,⟨⟨(R u71 Z749 71),(R Z5571 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1654,Z6416,Z1654,Z1654⟩,(R u121 Z2541 121),Z3861⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4840,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z1021 84),(R (R Z5738 u38 38) u50 50),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1897 u53 53),(R Z6808 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z415 65),(R Z5280 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5986,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z7568 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3326⟩,⟨⟨Z580,(R Z5467 u50 50),Z580,Z580⟩,⟨Z1490,Z6252,Z1490,Z1490⟩,(R u126 Z2380 126),Z3566⟩,⟨⟨(R u65 Z847 65),(R (R Z5613 u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z6488,Z1712,Z1712⟩,Z2626,(R (R Z4212 u22 22) u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33215 ok33215)
