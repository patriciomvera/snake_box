import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s29050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144008871808172060) (lf 57349) (lf 57349)) (node (lf 1369121227842879504) (lf 8043744286519220420662) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6376054855) (lf 134706147819630) (lf 6376054855) (lf 6376054855)) (node (lf 3383707) (lf 855768598575562778) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 1117010363385823260) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371814629418) (lf 9371972912422530613306) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701903) (lf 7674611221371986198536) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522875) (lf 936849888703545382) (lf 3522875) (lf 3522875))) (node (node (lf 10477894764999764770828) (lf 7896161321232462676012) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235342531) (lf 9371927884122838220872) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 8191075021639542636556) (lf 131407143526567) (lf 131407143526567)) (lf 3383707)) (node (node (lf 10847144912192639614982) (lf 1116991671688069172) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 9150611998930776129622) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023543) (lf 855785094202769428) (lf 2023543) (lf 2023543)) (lf 963872580610506763))) (node (node (node (lf 1089541) (lf 100060658843676) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 9371972910223507357750) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553853078) (lf 5534689829625983565832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211543) (lf 7305676353091263610912) (lf 3211543) (lf 3211543))) (node (node (lf 14161191059) (lf 810742496027377708) (lf 14161191059) (lf 14161191059)) (node (lf 12953559221) (lf 1026926274868248640) (lf 12953559221) (lf 12953559221)) (node (lf 6510338129) (lf 855758702970912776) (lf 6510338129) (lf 6510338129)) (node (lf 3342667) (lf 8191291210914331230250) (lf 3342667) (lf 3342667))) (node (node (lf 1318945) (lf 9150593961442522431532) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 1008923970718318668) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040878283) (lf 7010555458514021908492) (lf 16040878283) (lf 16040878283)) (lf 125351036682251)) (node (node (lf 12416589961) (lf 9371927873127721943092) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 9150621011627589025888) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783959) (lf 7010483406417541988374) (lf 17114783959) (lf 17114783959)) (lf 109956263641099))) (node (node (node (lf 13221798021) (lf 105558217064476) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759956) (lf 8412616119798322495546) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 696393) (lf 6493929528659879837704) (lf 696393) (lf 696393)) (node (lf 3277089) (lf 101165808025632) (lf 3277089) (lf 3277089))) (node (node (lf 116560313360516) (lf 9371765739143089799212) (lf 116560313360516) (lf 116560313360516)) (node (lf 140200686117047) (lf 9150566950839874437184) (lf 140200686117047) (lf 140200686117047)) (node (lf 1859683) (lf 6124985642184786214924) (lf 1859683) (lf 1859683)) (node (lf 3244383) (lf 999903583229689918) (lf 3244383) (lf 3244383))) (node (node (lf 12013838499) (lf 9371765743541136310324) (lf 12013838499) (lf 12013838499)) (node (lf 127007083520195) (lf 1117019159478976588) (lf 127007083520195) (lf 127007083520195)) (node (lf 17114718439) (lf 5682272796012252938260) (lf 17114718439) (lf 17114718439)) (lf 1116987273641295883)) (node (node (lf 3288703019) (lf 8264979114614571089974) (lf 3288703019) (lf 3288703019)) (node (lf 12396576851988690042896) (lf 134699302060040) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007229) (lf 7305703369191469744150) (lf 2007229) (lf 2007229)) (lf 1026937269984591883))) (node (node (node (lf 80999653353768227677749252) (lf 119852807847964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925142) (lf 9150539925943575281722) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 7010483398720960593928) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 7010528450110397169700) (lf 3309873) (lf 3309873))) (node (node (lf 270357) (lf 900814488574951468) (lf 270357) (lf 270357)) (node (lf 106115288670369) (lf 1117002666804346952) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778560549) (lf 7305586270103599759372) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 891817186803892286) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565667) (lf 9371810779537410097204) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 9371954912317672259668) (lf 7047028807) (lf 7047028807)) (node (lf 1666396739890462770) (lf 6272613642368306118676) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1144013269854748683)) (node (node (lf 792728653582860428) (lf 8412616117599299239990) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 1103473178908606496) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 6493974574551758274586) (lf 17249067257) (lf 17249067257)) (lf 1035953265466703883)))) (node (node (node (node (lf 286727) (lf 900818886352863260) (lf 286727) (lf 286727)) (node (lf 12953460909) (lf 9150548930943806783542) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 134703328591940) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 6493992592248802672672) (lf 3326217) (lf 3326217))) (node (node (lf 5435957257) (lf 1117012562409111580) (lf 5435957257) (lf 5435957257)) (node (lf 105016045559979) (lf 7822320312737077985344) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025195735) (lf 7453277314084833198088) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408193) (lf 7305766428382346068006) (lf 3408193) (lf 3408193))) (node (node (lf 1279039888305586188) (lf 9150539918246993887276) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 8486529204579442917448) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 6272640659568023879692) (lf 131407143297191) (lf 131407143297191)) (lf 3539327)) (node (node (lf 15503646887) (lf 8265096207105371308084) (lf 15503646887) (lf 15503646887)) (node (lf 114362699792520) (lf 8486511200076538052698) (lf 114362699792520) (lf 114362699792520)) (node (lf 8121147447) (lf 999900282278887444) (lf 8121147447) (lf 8121147447)) (lf 1144016568389681163))) (node (node (node (lf 2483134469) (lf 1008906378532012060) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 864793388137316410) (lf 1482805) (lf 1482805)) (node (lf 8120885333) (lf 6272559592575707807752) (lf 8120885333) (lf 8120885333)) (node (lf 3195163) (lf 7231916398394055458848) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 8264952087519248678956) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 7896161332227578953792) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 882780300735184904) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342673) (lf 999900284157935664) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293661) (lf 9150620983040286703660) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026930679425286276) (lf 1144031961552699468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15973761194) (lf 101164465848332) (lf 15973761194) (lf 15973761194)) (lf 819749693805658123)) (node (node (lf 101166882275464) (lf 9371954894725486215220) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167947789) (lf 9371981942711529554020) (lf 5167947789) (lf 5167947789)) (node (lf 16577650871) (lf 6493992586751244533782) (lf 16577650871) (lf 16577650871)) (lf 1144024264971190283))) (node (node (node (lf 319495) (lf 1026926274868150300) (lf 319495) (lf 319495)) (node (lf 1499191) (lf 963872580610654266) (lf 1499191) (lf 1499191)) (node (lf 991329) (lf 7453160220494521352200) (lf 991329) (lf 991329)) (node (lf 3211559) (lf 855771897110446112) (lf 3211559) (lf 3211559))) (node (node (lf 12282159251) (lf 8043618180232095678508) (lf 12282159251) (lf 12282159251)) (node (lf 17114325179) (lf 9371954901322555981888) (lf 17114325179) (lf 17114325179)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635)) (node (lf 3490145) (lf 999906881764573252) (lf 3490145) (lf 3490145))) (node (node (lf 15235080355) (lf 7822257255745224917044) (lf 15235080355) (lf 15235080355)) (node (lf 126457260597442) (lf 8265105231896812109908) (lf 126457260597442) (lf 126457260597442)) (node (lf 16040730801) (lf 828744804740546580) (lf 16040730801) (lf 16040730801)) (lf 864790088797028363)) (node (node (lf 3288703013) (lf 9371783759039157452854) (lf 3288703013) (lf 3288703013)) (node (lf 1728595) (lf 1103473178103300116) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 855785094336987158) (lf 69826438225983) (lf 69826438225983)) (lf 1026938369496236043))) (node (node (node (lf 1155204) (lf 136347495530524) (lf 1155204) (lf 1155204)) (node (lf 106115288719541) (lf 8412679170193105797178) (lf 106115288719541) (lf 106115288719541)) (node (lf 999920078253867162) (lf 7674566185375712411656) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3473717) (lf 792723701350400036) (lf 3473717) (lf 3473717))) (node (node (lf 50031738724379) (lf 8265042159511796252716) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933327044768) (lf 8412670170690432434248) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134155788370084) (lf 7010456379322219577356) (lf 134155788370084) (lf 134155788370084)) (node (lf 3539315) (lf 891820485338775620) (lf 3539315) (lf 3539315))) (node (node (lf 15369347237) (lf 8043681235024925491252) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874309) (lf 9371981933915436531796) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007219) (lf 7231844334202947633172) (lf 2007219) (lf 2007219)) (lf 900819985864507403)) (node (node (lf 3288719403) (lf 981884780365316150) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 1103489671583268896) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105593) (lf 7305631313796454940698) (lf 2105593) (lf 2105593)) (lf 1144050653250650123)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883680853491740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959857203) (lf 9150566945342316298294) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 5682227753418909384712) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260685) (lf 7453223284083444187168) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 1117015860944044060) (lf 1204243) (lf 1204243)) (node (lf 855787295844221098) (lf 8412616123096857378880) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321431) (lf 891813890416492552) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 792726999885283370) (lf 3547567) (lf 3547567))) (node (node (lf 1826977) (lf 9150548925446248644652) (lf 1826977) (lf 1826977)) (node (lf 55531042086981) (lf 9372062992111659581512) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108012517094375590) (lf 7453232280287582666764) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 102258473926667)) (node (node (lf 12416508069) (lf 8043744285419708792884) (lf 12416508069) (lf 12416508069)) (node (lf 12175202411205714526218) (lf 9150612001129799385178) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7986798679) (lf 882786897804951572) (lf 7986798679) (lf 7986798679)) (lf 963875879145439243))) (node (node (node (lf 10000343173) (lf 864793387331960860) (lf 10000343173) (lf 10000343173)) (node (lf 1387137825643986964) (lf 8412580091001303466042) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794711) (lf 7305577260705321746440) (lf 794711) (lf 794711)) (node (lf 3326235) (lf 8191147090228696973344) (lf 3326235) (lf 3326235))) (node (node (lf 46732801187861) (lf 6863008545114027376684) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956079) (lf 9371900858127027437632) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709890896033) (lf 891787499989942280) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539285) (lf 855780693203468336) (lf 3539285) (lf 3539285))) (node (node (lf 15101075617) (lf 7084369478396991160372) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 1144034160575987788) (lf 1630279) (lf 1630279)) (node (lf 827437) (lf 7305793435686459179020) (lf 827437) (lf 827437)) (lf 94563100622859)) (node (node (lf 10994520702000933650442) (lf 9150620987438333214772) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 1103464381204840456) (lf 7449747535) (lf 7449747535)) (node (lf 140754200477940) (lf 828753600967917590) (lf 140754200477940) (lf 140754200477940)) (lf 123151745384459))) (node (node (node (lf 13490004101) (lf 109956263641116) (lf 13490004101) (lf 13490004101)) (node (lf 11437512784544503578646) (lf 1035930175722324026) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 6493947543058389352456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 7674737335355692335136) (lf 3162411) (lf 3162411))) (node (node (lf 117659959222418) (lf 9371783753541599313964) (lf 117659959222418) (lf 117659959222418)) (node (lf 35738356162593) (lf 9371981922920320254016) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 7674512144379207122956) (lf 15504007331) (lf 15504007331)) (node (lf 3178857) (lf 108864000032838) (lf 3178857) (lf 3178857))) (node (node (lf 55528894275619) (lf 9371783757939645825076) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 9371909876321398472788) (lf 1646665) (lf 1646665)) (node (lf 15973613744) (lf 828747003763834900) (lf 15973613744) (lf 15973613744)) (lf 954862082686615563)) (node (node (lf 97318390292645) (lf 7896071254737473241142) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1103489670777962516) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884026638398) (lf 855766399552307222) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1026940568519524363))) (node (node (node (lf 139275) (lf 1008922871206674460) (lf 139275) (lf 139275)) (node (lf 16711622839) (lf 9150566947541339553850) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 7231862342004387381256) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 7453376408669798318116) (lf 3408183) (lf 3408183))) (node (node (lf 14698111123) (lf 954857684640301100) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 8265105225299742343240) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616163) (lf 693631315408535564) (lf 61029942616163) (lf 61029942616163)) (node (lf 3424633) (lf 936857581124190278) (lf 3424633) (lf 3424633))) (node (node (lf 125906229502117) (lf 9150485879449511854132) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 8486484176279750525014) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859795) (lf 8781370836397368541204) (lf 1859795) (lf 1859795)) (lf 1008906378532012043)) (node (node (lf 3154468903) (lf 1116992771199696950) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364932) (lf 1103486373450989606) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105537) (lf 7010510430214329516058) (lf 2105537) (lf 2105537)) (lf 900814488306286620)))) (node (node (node (node (lf 1335443) (lf 1144013269854748700) (lf 1335443) (lf 1335443)) (node (lf 12148170915) (lf 9150593966940080570422) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951430) (lf 6493884492663606050824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260687) (lf 747685506053357600) (lf 3260687) (lf 3260687))) (node (node (lf 5570256915) (lf 1144039658134208540) (lf 5570256915) (lf 5570256915)) (node (lf 855786745484361882) (lf 954868679756578880) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17114587355) (lf 101164197412872) (lf 17114587355) (lf 17114587355)) (node (lf 3293511) (lf 101166479114282) (lf 3293511) (lf 3293511))) (node (node (lf 1564823) (lf 9150566939844758159404) (lf 1564823) (lf 1564823)) (node (lf 125907571876035) (lf 1026937269984591948) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 828755799320117260) (lf 66527500755017) (lf 66527500755017)) (lf 117653515763723)) (node (node (lf 12416508041) (lf 9371909858729212428340) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921925) (lf 9372063002007264231514) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 6051252714582900473878) (lf 16712130791) (lf 16712130791)) (lf 1026926274868150283))) (node (node (node (lf 11074117765) (lf 1026922976333217820) (lf 11074117765) (lf 11074117765)) (node (lf 103916265447573) (lf 7822320309438543102010) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510256201) (lf 5682272789415183171592) (lf 6510256201) (lf 6510256201)) (node (lf 3490077) (lf 891813892027105312) (lf 3490077) (lf 3490077))) (node (node (lf 116558232961156) (lf 8043600165833586163756) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405495) (lf 9150548936441364922432) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564941984) (lf 5534689831825006821388) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440987) (lf 8191291214212866113584) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 8043600170231632674868) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 1144037459110920268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438291503) (lf 8781541968785162420236) (lf 69826438291503) (lf 69826438291503)) (lf 1008900880973791243)) (node (node (lf 102266125508770) (lf 837769591349788726) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731143) (lf 1103478674856214536) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 7231889371298733047830) (lf 2105589) (lf 2105589)) (lf 139646433067019))) (node (node (node (lf 352267) (lf 1026930672914726940) (lf 352267) (lf 352267)) (node (lf 100617327796375) (lf 8043735281518988918842) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 6051252706886319079432) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 936836690403262496) (lf 3457325) (lf 3457325))) (node (node (lf 2214780937) (lf 8265006130714777223212) (lf 2214780937) (lf 2214780937)) (node (lf 175926222913568) (lf 981894675969966152) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047258211) (lf 5903633720499123699724) (lf 7047258211) (lf 7047258211)) (node (lf 3244399) (lf 1071978769453793374) (lf 3244399) (lf 3244399))) (node (node (lf 10773348923200854310916) (lf 8043645206227906461748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 9371927890719907987540) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 693635713455046676) (lf 974931) (lf 974931)) (lf 1008905279020367883)) (node (node (lf 103915460059277) (lf 9150449851752004452406) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698602707) (lf 134702523662358) (lf 14698602707) (lf 14698602707)) (node (lf 1153061708850118878) (lf 8191264178321450680342) (lf 1153061708850118878) (lf 1153061708850118878)) (lf 1026943867054456843))) (node (node (node (lf 647215) (lf 1144030862041055260) (lf 647215) (lf 647215)) (node (lf 1116998273120780468) (lf 9150593969139103825978) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332690034775) (lf 6494019600652427411464) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 855785095410728998) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236565) (lf 1026915279751970860) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 9371909869724328706120) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 828750301761896460) (lf 61029808365607) (lf 61029808365607)) (lf 3187075)) (node (node (lf 1368103) (lf 981883680853688372) (lf 1368103) (lf 1368103)) (node (lf 7047028745) (lf 8486511197877514797142) (lf 7047028745) (lf 7047028745)) (node (lf 2040053) (lf 828753600833699860) (lf 2040053) (lf 2040053)) (lf 864793387331960843)) (node (node (lf 7449468967) (lf 8265096208204882935862) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653250196) (lf 134703463465030) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3318163) (lf 891813891624452122) (lf 3318163) (lf 3318163)) (lf 981879282806915100))))) (node (node (node (node (node (lf 155653) (lf 819754091852234780) (lf 155653) (lf 155653)) (node (lf 1369129474381430800) (lf 8265105215404137693238) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6376054807) (lf 1103503967247908926) (lf 6376054807) (lf 6376054807)) (node (lf 3178761) (lf 882790196339834906) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 1144031961552699420) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629402) (lf 9371981919621785370682) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451415) (lf 7010555456314998652936) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 999900283486847014) (lf 3244351) (lf 3244351))) (node (node (lf 1279039888305635348) (lf 8043735273822407524396) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161633475) (lf 8412724213885960978504) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 720652913172807692) (lf 127008828350631) (lf 127008828350631)) (lf 3408255)) (node (node (lf 10847144912193109417990) (lf 1144013269854945332) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114362699792580) (lf 9371972927815693402198) (lf 114362699792580) (lf 114362699792580)) (node (lf 8523817079) (lf 882806691967041556) (lf 8523817079) (lf 8523817079)) (lf 981886979388424203))) (node (node (node (lf 872488965) (lf 954863182198259740) (lf 872488965) (lf 872488965)) (node (lf 12550824099) (lf 9371981917422762115126) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 5682263782215928414216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227927) (lf 7453250305681208459296) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 7822230229749414133804) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 1035933474257207360) (lf 12953559213) (lf 12953559213)) (node (lf 6510338081) (lf 7305793433487435923464) (lf 6510338081) (lf 6510338081)) (node (lf 3178833) (lf 855785096081817648) (lf 3178833) (lf 3178833))) (node (node (lf 4362346525) (lf 9371954890327439704108) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182341) (lf 1026938369496236108) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040878251) (lf 7674638245168773726220) (lf 16040878251) (lf 16040878251)) (lf 136347495137291)) (node (node (lf 101166882275492) (lf 8412724202890844700724) (lf 101166882275492) (lf 101166882275492)) (node (lf 5167996941) (lf 9371981940512506298464) (lf 5167996941) (lf 5167996941)) (node (lf 17114783927) (lf 8191075027137100775446) (lf 17114783927) (lf 17114783927)) (lf 963880277192015879))) (node (node (node (lf 7231862348606289805445) (lf 963875879145439260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9002839869819446395028) (lf 9150485882748046737466) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 991317) (lf 828744803935240200) (lf 991317) (lf 991317)) (node (lf 3195173) (lf 7305766425083811184672) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 7084387488397454164012) (lf 1237015) (lf 1237015)) (node (lf 17114341567) (lf 8412724209487914467392) (lf 17114341567) (lf 17114341567)) (node (lf 6913040483) (lf 6272559594774731063308) (lf 6913040483) (lf 6913040483)) (node (lf 3277151) (lf 104465953521726) (lf 3277151) (lf 3277151))) (node (node (lf 15235063971) (lf 7084387492795500675124) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 1144040757645852748) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114718439) (lf 5903633724897170210836) (lf 17114718439) (lf 17114718439)) (lf 1144008871808172043)) (node (node (lf 24741897609229) (lf 8412553067204515938358) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 1103475376589717516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1810621) (lf 7453277321781414592534) (lf 1810621) (lf 1810621)) (lf 1117009263874179083))) (node (node (node (lf 81000833945388945089052676) (lf 123151745384476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076626847213796245654) (lf 9371900854828492554298) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 7231844327605877866504) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 765702103586127908) (lf 3375413) (lf 3375413))) (node (node (lf 172041) (lf 7822320301741961707564) (lf 172041) (lf 172041)) (node (lf 7121298999747529801888) (lf 1144024264971223112) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13134550210374361710628) (lf 8191029985643268849676) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359091) (lf 8191291221909447508030) (lf 3359091) (lf 3359091))) (node (node (lf 125906229436579) (lf 900818886621462580) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528713) (lf 8486529211176512684116) (lf 4899528713) (lf 4899528713)) (node (lf 2023669) (lf 6493974571253223391252) (lf 2023669) (lf 2023669)) (lf 837769590141796359)) (node (node (lf 846773498580123788) (lf 9371846809433940754486) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8043744303020015894674) (lf 1103478676466827296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105599) (lf 828750302701420570) (lf 2105599) (lf 2105599)) (lf 1117018059967332359)))) (node (node (node (node (lf 286731) (lf 98961147199516) (lf 286731) (lf 286731)) (node (lf 1581233) (lf 9371909859828724056118) (lf 1581233) (lf 1581233)) (node (lf 103367511432038389123694614) (lf 134703462809670) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178765) (lf 828752502127362080) (lf 3178765) (lf 3178765))) (node (node (lf 3288604689) (lf 1144034160575987740) (lf 3288604689) (lf 3288604689)) (node (lf 103916399648939) (lf 7896107289032050409536) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202833862875) (lf 792708308187611144) (lf 140202833862875) (lf 140202833862875)) (node (lf 3440961) (lf 855775195645329446) (lf 3440961) (lf 3440961))) (node (node (lf 1319067) (lf 8265105209906579554348) (lf 1319067) (lf 1319067)) (node (lf 46734412161093) (lf 9150611991234194735176) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846534) (lf 828753600296828940) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 94560953008139)) (node (node (lf 127005875298467) (lf 8412670159695316156468) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362699776136) (lf 9150593986731289870426) (lf 114362699776136) (lf 114362699776136)) (node (lf 8523800679) (lf 101165002719252) (lf 8523800679) (lf 8523800679)) (lf 900825483422728203))) (node (node (node (lf 4630618117) (lf 1026920777309929500) (lf 4630618117) (lf 4630618117)) (node (lf 29140480991253) (lf 7822284280641524072506) (lf 29140480991253) (lf 29140480991253)) (node (lf 712789) (lf 6493920521460625080328) (lf 712789) (lf 712789)) (node (lf 3244315) (lf 7305703374689027883040) (lf 3244315) (lf 3244315))) (node (node (lf 3557007381) (lf 8412526040109193527340) (lf 3557007381) (lf 3557007381)) (node (lf 35738356244535) (lf 8265096213702441074752) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212113) (lf 7453376393276635529224) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391829) (lf 101166881767472) (lf 3391829) (lf 3391829))) (node (node (lf 4362346513) (lf 9371981911925203976236) (lf 4362346513) (lf 4362346513)) (node (lf 8412670170696942895236) (lf 1008926169741606988) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15973564586) (lf 7305766414088694906892) (lf 15973564586) (lf 15973564586)) (lf 837764092583575563)) (node (node (lf 101166882259080) (lf 8486529193584326639668) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465227) (lf 9372063007504822370404) (lf 5436465227) (lf 5436465227)) (node (lf 9372063017957162926262) (lf 7010501420816051503126) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 116553870311435))) (node (node (node (lf 581639) (lf 1035933474257109020) (lf 581639) (lf 581639)) (node (lf 34638307581975) (lf 981886979388571706) (lf 34638307581975) (lf 34638307581975)) (node (lf 991305) (lf 7674521149379438624776) (lf 991305) (lf 991305)) (node (lf 3227943) (lf 7305793446681575456800) (lf 3227943) (lf 3227943))) (node (node (lf 14429642899) (lf 8264979109117012951084) (lf 14429642899) (lf 14429642899)) (node (lf 17114325175) (lf 8486529200181396406336) (lf 17114325175) (lf 17114325175)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 107764488405060) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 8264979113515059462196) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575462789314) (lf 8412679184486756958292) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17248690353) (lf 7010438369321756573716) (lf 17248690353) (lf 17248690353)) (lf 900818886352863243)) (node (node (lf 3288702989) (lf 7379562420672666271798) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 1103475377126588436) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 101165136936982) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1117010363385823243))) (node (node (node (lf 11543879812) (lf 139646433067036) (lf 11543879812) (lf 11543879812)) (node (lf 12416639157) (lf 8486466146488078221370) (lf 12416639157) (lf 12416639157)) (node (lf 999920078253801626) (lf 720650714149552136) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3506485) (lf 101166076461092) (lf 3506485) (lf 3506485))) (node (node (lf 10404224881745549475850) (lf 8412616112101741101100) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9445602263833815416992) (lf 9150539933640156676168) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099004218327990436) (lf 7231817308207136849932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3252619) (lf 909834883848290372) (lf 3252619) (lf 3252619))) (node (node (lf 12148056197) (lf 8265042163909842763828) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 9372062998708729348180) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 7305631310497920057364) (lf 2023651) (lf 2023651)) (lf 100060658843659)) (node (node (lf 3288719399) (lf 1008906378532192310) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785941) (lf 1103503965234642976) (lf 121510330785941) (lf 121510330785941)) (node (lf 17249018081) (lf 720660609754202138) (lf 17249018081) (lf 17249018081)) (lf 810742494416699420)))) (node (node (node (node (lf 1204357) (lf 1008905279020367900) (lf 1204357) (lf 1204357)) (node (lf 3959873587) (lf 9371927874227233570870) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 5903588682303826657288) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 8191093047033168429088) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 1144037459110920220) (lf 1543675923) (lf 1543675923)) (node (lf 855787295844221082) (lf 8486403099391829803072) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114603743) (lf 909828288926007304) (lf 17114603743) (lf 17114603743)) (node (lf 3227973) (lf 855785095679164458) (lf 3227973) (lf 3227973))) (node (node (lf 1269911) (lf 9371909854331165917228) (lf 1269911) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 963886874261880908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720617126) (lf 747674510937079820) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 105557411463179)) (node (node (lf 11208532105) (lf 8265105214304626065460) (lf 11208532105) (lf 11208532105)) (node (lf 12175256455500754599946) (lf 9371972930014716657754) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798647) (lf 7674755343157132083220) (lf 7986798647) (lf 7986798647)) (lf 981890277923356683))) (node (node (node (lf 11074084997) (lf 102259682131996) (lf 11074084997) (lf 11074084997)) (node (lf 169328347742228) (lf 8486367067296275890234) (lf 169328347742228) (lf 169328347742228)) (node (lf 8120885321) (lf 7453151213295266594824) (lf 8120885321) (lf 8120885321)) (node (lf 3375389) (lf 792721502327144480) (lf 3375389) (lf 3375389))) (node (node (lf 117110136283283) (lf 7084369473998944649260) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576148527) (lf 8043744292016778559552) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345375905) (lf 909801898499457032) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408215) (lf 7674728336952530599984) (lf 3408215) (lf 3408215))) (node (node (lf 15033958561) (lf 7379517383576880857140) (lf 15033958561) (lf 15033958561)) (node (lf 56630687899719) (lf 1026943867054456908) (lf 56630687899719) (lf 56630687899719)) (node (lf 630829) (lf 7453376395475658784780) (lf 630829) (lf 630829)) (lf 954857684640038923)) (node (node (lf 11611234467) (lf 9371981916323250487348) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 1103469878763061256) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284664) (lf 8191102048734865047574) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 125351037075467))) (node (node (node (lf 13422895236) (lf 954873077803057180) (lf 13422895236) (lf 13422895236)) (node (lf 11437512780695877238806) (lf 1116994970222952506) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 828747002958528520) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 8191246169420499304480) (lf 3195179) (lf 3195179))) (node (node (lf 2214780949) (lf 864785691555921964) (lf 2214780949) (lf 2214780949)) (node (lf 175926223028272) (lf 9372062987713613070400) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859779) (lf 8191020978444014092300) (lf 1859779) (lf 1859779)) (node (lf 3228009) (lf 999910180299456586) (lf 3228009) (lf 3228009))) (node (node (lf 55528894341157) (lf 7379562419573154644020) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 8265123246295321624660) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753461969072) (lf 7010456383720266088468) (lf 140753461969072) (lf 140753461969072)) (lf 963869282075574283)) (node (node (lf 103915728511147) (lf 8265006136212335362102) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698586323) (lf 134700107366420) (lf 14698586323) (lf 14698586323)) (node (lf 14093884494345342271550) (lf 7453376400973216923670) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 1117012562409111563))) (node (node (node (lf 139271) (lf 1026937269984591900) (lf 139271) (lf 139271)) (node (lf 12953526453) (lf 9371927876426256826426) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 7453223270889304653832) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 8191246171619522560036) (lf 3424567) (lf 3424567))) (node (node (lf 14698373275) (lf 963864884029259820) (lf 14698373275) (lf 14698373275)) (node (lf 5033746499) (lf 8412679177889687191624) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 6051252709085342334988) (lf 61029942616135) (lf 61029942616135)) (node (lf 3449251) (lf 999907975907491910) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565637) (lf 9371846808334429126708) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047094345) (lf 9150566962934502342742) (lf 7047094345) (lf 7047094345)) (node (lf 1859763) (lf 6272631656766815633428) (lf 1859763) (lf 1859763)) (lf 1026920777309929483)) (node (node (lf 4228243499) (lf 1144014369366573110) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364884) (lf 1103503966308384816) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248821441) (lf 828759098794573850) (lf 17248821441) (lf 17248821441)) (lf 94563100622876)))) (node (node (node (node (lf 1597587) (lf 837769590141796380) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 9371954895824997842998) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 7305541231908302716936) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293455) (lf 6494019613846566944800) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 1144040757645852700) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 963875879145537600) (lf 12953559227) (lf 12953559227)) (node (lf 17114587351) (lf 7231979435594699227144) (lf 17114587351) (lf 17114587351)) (node (lf 3342663) (lf 7231979454286396899370) (lf 3342663) (lf 3342663))) (node (node (lf 1826967) (lf 9371927868729675431980) (lf 1826967) (lf 1826967)) (node (lf 125908377182403) (lf 1035944469373550668) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738633) (lf 7010528436916257636364) (lf 66527500738633) (lf 66527500738633)) (lf 119852807454727)) (node (node (lf 12416589989) (lf 8265123228703135580212) (lf 12416589989) (lf 12416589989)) (node (lf 5436448843) (lf 8486529217773582450784) (lf 5436448843) (lf 5436448843)) (node (lf 16712130775) (lf 6272613643467817746454) (lf 16712130775) (lf 16712130775)) (lf 1116998268757737483))) (node (node (node (lf 13221601413) (lf 1116994970222805020) (lf 13221601413) (lf 13221601413)) (node (lf 101716973625493) (lf 7896107285733515526202) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967253) (lf 5903633718300100444168) (lf 8120967253) (lf 8120967253)) (node (lf 3522845) (lf 909828290536620064) (lf 3522845) (lf 3522845))) (node (node (lf 116560313360530) (lf 8264961094718503436332) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953575611) (lf 9371909865326282195008) (lf 12953575611) (lf 12953575611)) (node (lf 9445746397716005126304) (lf 5682263784414951669772) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490139) (lf 882809992917844030) (lf 3490139) (lf 3490139))) (node (node (lf 2886000675) (lf 8264961099116549947444) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1035953265466703948) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1648378493358686254) (lf 909804097522712588) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 1026915279751708679)) (node (node (lf 1417261) (lf 7822257256844736544822) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 134702523547656) (lf 7449862223) (lf 7449862223)) (node (lf 2105565) (lf 7453250300183650320406) (lf 2105565) (lf 2105565)) (lf 981901273039798283))) (node (node (node (lf 614411) (lf 1035937872303685660) (lf 614411) (lf 614411)) (node (lf 135801968320663) (lf 8265096210403906191418) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287405265141786) (lf 6272613635771236352008) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178801) (lf 999887085186564128) (lf 3178801) (lf 3178801))) (node (node (lf 270359) (lf 8412580083304722071596) (lf 270359) (lf 270359)) (node (lf 106115691421881) (lf 1008916274136842312) (lf 106115691421881) (lf 106115691421881)) (node (lf 6778806309) (lf 6051207673089068548108) (lf 6778806309) (lf 6778806309)) (node (lf 3285391) (lf 7305793463174249873470) (lf 3285391) (lf 3285391))) (node (node (lf 11611185315) (lf 8265006135112823734324) (lf 11611185315) (lf 11611185315)) (node (lf 5436416071) (lf 8412724220483030745172) (lf 5436416071) (lf 5436416071)) (node (lf 974899) (lf 8781343814799604269076) (lf 974899) (lf 974899)) (lf 1026919677798285319)) (node (node (lf 103915728511141) (lf 900819986133090358) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134467) (lf 1103486372377247766) (lf 14430134467) (lf 14430134467)) (node (lf 1153061708850118846) (lf 999881587628425238) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 1117015860944044039))) (node (node (node (lf 9961593105863934033926) (lf 981902372551442460) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1531963) (lf 9371954898024021098554) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 828755799051681800) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391803) (lf 882806693175001126) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236557) (lf 1035922479140929580) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 8265123239698251857992) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 7010483400919983849484) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 56628540203047) (lf 1008905279020564532) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614661) (lf 9150593984532266614870) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007269) (lf 6494019607249497178132) (lf 2007269) (lf 2007269)) (lf 102259682131975)) (node (node (lf 1450033) (lf 8412670160794827784246) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 134704134553680) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 999900282681540634) (lf 3350935) (lf 3350935)) (lf 1008900880973791260))))) (node (node (node (node (node (lf 286725) (lf 837768490630152220) (lf 286725) (lf 286725)) (node (lf 12953460909) (lf 8412679167994082541622) (lf 12953460909) (lf 12953460909)) (node (lf 5839052823) (lf 1103490773510832196) (lf 5839052823) (lf 5839052823)) (node (lf 3227913) (lf 891797395594592282) (lf 3227913) (lf 3227913))) (node (node (lf 2214731785) (lf 1008926169741606940) (lf 2214731785) (lf 2214731785)) (node (lf 1414164371814563866) (lf 9372062984415078187066) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451407) (lf 7231916385199915925512) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 101166210678822) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635340) (lf 8265096202707324796972) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235375299) (lf 9150593976835685220424) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 7231862344203410636812) (lf 135805726941383) (lf 135805726941383)) (lf 3441023)) (node (node (lf 12282290339) (lf 7896161325630509187124) (lf 12282290339) (lf 12282290339)) (node (lf 936859236700815496) (lf 9371981935014948159574) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147495) (lf 891813891221798932) (lf 8121147495) (lf 8121147495)) (lf 1026922976333217803))) (node (node (node (lf 2483101701) (lf 963870381587218460) (lf 2483101701) (lf 2483101701)) (node (lf 12550824083) (lf 9372062982216054931510) (lf 12550824083) (lf 12550824083)) (node (lf 6510272597) (lf 5903624711100845686792) (lf 6510272597) (lf 6510272597)) (node (lf 3277079) (lf 8191120068630932701216) (lf 3277079) (lf 3277079))) (node (node (lf 14161207443) (lf 7896017206044386557996) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 1116998268757835840) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 7453367386077380771848) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211601) (lf 882806693846089776) (lf 3211601) (lf 3211601))) (node (node (lf 6509830173) (lf 9150611975841031946284) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276696404162) (lf 1035945568885194828) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040681643) (lf 792710507210866700) (lf 16040681643) (lf 16040681643)) (lf 139646432673803)) (node (node (lf 96768164659336) (lf 8486511179185817124916) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 9372063005305799114848) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781975) (lf 720658410730946582) (lf 16577781975) (lf 16577781975)) (lf 963880277192015883))) (node (node (node (lf 73735) (lf 981890277923356700) (lf 73735) (lf 73735)) (node (lf 9002857884217955877012) (lf 9371846811632964010042) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967241) (lf 7010438362724686807048) (lf 8120967241) (lf 8120967241)) (node (lf 3227941) (lf 7674701306558673305632) (lf 3227941) (lf 3227941))) (node (node (lf 5838921751) (lf 7379535393577343860780) (lf 5838921751) (lf 5838921751)) (node (lf 12819325111) (lf 8486511185782886891584) (lf 12819325111) (lf 12819325111)) (node (lf 15504023779) (lf 6493920523659648335884) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 891820490707484740) (lf 3318163) (lf 3318163))) (node (node (lf 11476983971) (lf 7379535397975390371892) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1144050653250650188) (lf 127008023044291) (lf 127008023044291)) (node (lf 17248936145) (lf 6051207677487115059220) (lf 17248936145) (lf 17248936145)) (lf 819754091852234763)) (node (node (lf 3020251149) (lf 8486340043499488362550) (lf 3020251149) (lf 3020251149)) (node (lf 15101206729) (lf 1103469879568367636) (lf 15101206729) (lf 15101206729)) (node (lf 140753864720572) (lf 8191147084731138834454) (lf 140753864720572) (lf 140753864720572)) (lf 1144030862041055243))) (node (node (node (lf 81000834017446539126980612) (lf 125351037075484) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651826838) (lf 8043744288718243676218) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 7305631303900850290696) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 7010555471708161441828) (lf 3391797) (lf 3391797))) (node (node (lf 270345) (lf 7896107278036934131756) (lf 270345) (lf 270345)) (node (lf 9445602264933595545776) (lf 7896161336625625464904) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 6272586616372495335436) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391859) (lf 936853183077679166) (lf 3391859) (lf 3391859))) (node (node (lf 12148121765) (lf 7822320306140008218676) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 9150611997831264501844) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007267) (lf 828750302298767380) (lf 2007267) (lf 2007267)) (lf 837769590141796363)) (node (node (lf 846771849111306380) (lf 954863182198439990) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 134702523744288) (lf 1744981) (lf 1744981)) (node (lf 17249067233) (lf 7010483408616565243930) (lf 17249067233) (lf 17249067233)) (lf 1117018059967332363)))) (node (node (node (node (lf 548875) (lf 954862082686615580) (lf 548875) (lf 548875)) (node (lf 1466419) (lf 8265123229802647207990) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 134705073422430) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195149) (lf 7231862355198526914592) (lf 3195149) (lf 3195149))) (node (node (lf 5436088337) (lf 1026943867054456860) (lf 5436088337) (lf 5436088337)) (node (lf 103916399583387) (lf 8043681241621995257920) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321435) (lf 855785093397463048) (lf 15101321435) (lf 15101321435)) (node (lf 3506497) (lf 7231916403891613597738) (lf 3506497) (lf 3506497))) (node (node (lf 1319063) (lf 8412679162496524402732) (lf 1319063) (lf 1319063)) (node (lf 55530505183301) (lf 9371972920119112007752) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 7010510422517748121612) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 98959536390155)) (node (node (lf 126456052375714) (lf 9150539922645040398388) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 9371954915616207143002) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 7453367392674450538516) (lf 8523800663) (lf 8523800663)) (lf 105558217064459))) (node (node (node (lf 4630814725) (lf 1116992771199516700) (lf 4630814725) (lf 4630814725)) (node (lf 169328347856932) (lf 7896071256936496496698) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510272585) (lf 828743704423596040) (lf 6510272585) (lf 6510272585)) (node (lf 3277083) (lf 7453277327278972731424) (lf 3277083) (lf 3277083))) (node (node (lf 5704491029) (lf 9150395803058917769260) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956091) (lf 8412670166292385923136) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345490641) (lf 7674737322161552801800) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424597) (lf 7231979457584931782704) (lf 3424597) (lf 3424597))) (node (node (lf 6510092321) (lf 9372062976718496792620) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 1026940568519524428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15168258218) (lf 7674701295563557027852) (lf 15168258218) (lf 15168258218)) (lf 864785690750451723)) (node (node (lf 1400875) (lf 9150611980239078457396) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1103458883646619656) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 7453223278585886048278) (lf 2039929) (lf 2039929)) (lf 117653516156939))) (node (node (node (lf 1122313) (lf 1116998268757737500) (lf 1122313) (lf 1122313)) (node (lf 11437260579116744491030) (lf 1008908577555447866) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 675614717875765256) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7453367399271520305184) (lf 3309863) (lf 3309863))) (node (node (lf 118209782145171) (lf 8412553061706957799468) (lf 118209782145171) (lf 118209782145171)) (node (lf 1144019871287689398) (lf 9150611986836148224064) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1892579) (lf 7305577262904345001996) (lf 1892579) (lf 1892579)) (node (lf 3391845) (lf 936857586492899398) (lf 3391845) (lf 3391845))) (node (node (lf 15235113123) (lf 8412553066105004310580) (lf 15235113123) (lf 15235113123)) (node (lf 126458200129735) (lf 8486466160781729382484) (lf 126458200129735) (lf 126458200129735)) (node (lf 17181819088) (lf 675621314945531924) (lf 17181819088) (lf 17181819088)) (lf 98961147199495)) (node (node (lf 3020201997) (lf 864791189114060854) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 1103478675661520916) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 7305766419586253045782) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1144031961552699403))) (node (node (node (lf 1409165) (lf 963886874261880860) (lf 1409165) (lf 1409165)) (node (lf 12953526455) (lf 9371909862027747311674) (lf 12953526455) (lf 12953526455)) (node (lf 990912328639266970) (lf 6272631650169745866760) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522869) (lf 7305793448880598712356) (lf 3522869) (lf 3522869))) (node (node (lf 10404368996933625331722) (lf 9150485875051465343020) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1597507) (lf 9371900862525073948744) (lf 1597507) (lf 1597507)) (node (lf 134155788124324) (lf 7305604284502109274124) (lf 134155788124324) (lf 134155788124324)) (node (lf 3375481) (lf 936856481612562500) (lf 3375481) (lf 3375481))) (node (node (lf 15369412773) (lf 8412616116499787612212) (lf 15369412773) (lf 15369412773)) (node (lf 7047028805) (lf 8265123247394833252438) (lf 7047028805) (lf 7047028805)) (node (lf 2023635) (lf 7453205263087864905748) (lf 2023635) (lf 2023635)) (lf 954863182198259723)) (node (node (lf 4228259887) (lf 1026920777310109750) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 134700912672800) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018049) (lf 7305649328194964455450) (lf 17249018049) (lf 17249018049)) (lf 819749693805658140)))) (node (node (node (node (lf 1335429) (lf 1026919677798285340) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 8412724203990356328502) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068439) (lf 6051162634893771505672) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211535) (lf 828753601639006240) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 1035953265466703900) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844155546) (lf 9150485886046581620800) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202699612375) (lf 936849886690279432) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211591) (lf 891813892698193962) (lf 3211591) (lf 3211591))) (node (node (lf 1564827) (lf 8265123224305089069100) (lf 1564827) (lf 1564827)) (node (lf 97926681115943860034904068) (lf 981901273039798348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 8781397853597086302220) (lf 66527500755045) (lf 66527500755045)) (lf 5100503051)) (node (node (lf 12416589991) (lf 8412679166894570913844) (lf 12416589991) (lf 12416589991)) (node (lf 14698504387) (lf 9150621008329054142554) (lf 14698504387) (lf 14698504387)) (node (lf 7986667575) (lf 909808495569223700) (lf 7986667575) (lf 7986667575)) (lf 1008911876090232839))) (node (node (node (lf 13221568645) (lf 954865381221548060) (lf 13221568645) (lf 13221568645)) (node (lf 99517816152213) (lf 9150449853951027707962) (lf 99517816152213) (lf 99517816152213)) (node (lf 712777) (lf 8191020976244990836744) (lf 712777) (lf 712777)) (node (lf 3391773) (lf 855785095008075808) (lf 3391773) (lf 3391773))) (node (node (lf 117110136283269) (lf 819749695282135084) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705591) (lf 8265105220901695832128) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564942032) (lf 936823496263729160) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359067) (lf 8191246178216592326704) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 819754093328646196) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1035951066443415628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 8191246158425383026700) (lf 1957999) (lf 1957999)) (lf 963864884028997643)) (node (node (lf 12550774955) (lf 9372062981116543303732) (lf 12550774955) (lf 12550774955)) (node (lf 6375989323) (lf 1103472077786349576) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284664) (lf 6494019608349008805910) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 126450682920971))) (node (node (node (lf 106507) (lf 963880277192015900) (lf 106507) (lf 106507)) (node (lf 11437512784544503480342) (lf 1144016568389828666) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275482) (lf 7674539163777948139528) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260715) (lf 891800694129475616) (lf 3260715) (lf 3260715))) (node (node (lf 1543675913) (lf 7822284272944942678060) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028256) (lf 954873077803089992) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859747) (lf 666609717644263436) (lf 1859747) (lf 1859747)) (node (lf 3309929) (lf 114361558171728) (lf 3309929) (lf 3309929))) (node (node (lf 55528894275589) (lf 864790089602433076) (lf 55528894275589) (lf 55528894275589)) (node (lf 4899528773) (lf 8412697198885266473044) (lf 4899528773) (lf 4899528773)) (node (lf 17181573296) (lf 7231817312605183361044) (lf 17181573296) (lf 17181573296)) (lf 981883680853491723)) (node (node (lf 97318390292621) (lf 8412580088802280210486) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1103472078725873686) (lf 14295916739) (lf 14295916739)) (node (lf 141304358953199) (lf 8191246163922941165590) (lf 141304358953199) (lf 141304358953199)) (lf 1144034160575987723))) (node (node (node (lf 385035) (lf 1035944469373550620) (lf 385035) (lf 385035)) (node (lf 16711622837) (lf 8412724206189379584058) (lf 16711622837) (lf 16711622837)) (node (lf 123160135155924) (lf 7674584199774221926408) (lf 123160135155924) (lf 123160135155924)) (node (lf 3473719) (lf 828755801064947750) (lf 3473719) (lf 3473719))) (node (node (lf 120409073868947) (lf 981879282807177260) (lf 120409073868947) (lf 120409073868947)) (node (lf 13356277955) (lf 8486466154184659615816) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 6272613637970259607564) (lf 61029942616103) (lf 61029942616103)) (lf 3506553)) (node (node (lf 125906229436549) (lf 954862082686812212) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436416009) (lf 9371927891819419615318) (lf 5436416009) (lf 5436416009)) (node (lf 1728691) (lf 6493992585651732906004) (lf 1728691) (lf 1728691)) (lf 1116992771199516683)) (node (node (lf 7449468971) (lf 7896161326730020814902) (lf 7449468971) (lf 7449468971)) (node (lf 1098995421161226388) (lf 134702926594110) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 7674638252865355120666) (lf 3187075) (lf 3187075)) (lf 954857684640038940)))) (node (node (node (node (lf 1597603) (lf 864791188308672540) (lf 1597603) (lf 1597603)) (node (lf 12550856883) (lf 8486529194683838267446) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553951382) (lf 8190984947447971807240) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326223) (lf 828755800662294560) (lf 3326223) (lf 3326223))) (node (node (lf 10403094675) (lf 1144050653250650140) (lf 10403094675) (lf 10403094675)) (node (lf 12685107381) (lf 981890277923455040) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621479638) (lf 7305766411889671651336) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195211) (lf 7674701312056231444522) (lf 3195211) (lf 3195211))) (node (node (lf 1827007) (lf 8412724198492798189612) (lf 1827007) (lf 1827007)) (node (lf 125908377215173) (lf 1117009263874179148) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353597059760200) (lf 7305676342096147333132) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 119852807454731)) (node (node (lf 11879620745) (lf 8412697181293080428596) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921869) (lf 9150612004428334268512) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 6493974572352735019030) (lf 16712130743) (lf 16712130743)) (lf 1144019866924613643))) (node (node (node (lf 11074183301) (lf 1144016568389681180) (lf 11074183301) (lf 11074183301)) (node (lf 103915996881045) (lf 8043681238323460374586) (lf 103915996881045) (lf 103915996881045)) (node (lf 794709) (lf 6051207670890045292552) (lf 794709) (lf 794709)) (node (lf 3211553) (lf 936849888300892192) (lf 3211553) (lf 3211553))) (node (node (lf 954862087049461892) (lf 8412535047308448284716) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200686117051) (lf 8265123235300205346880) (lf 140200686117051) (lf 140200686117051)) (node (lf 1153045214564843680) (lf 5903624713299868942348) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3539291) (lf 891817192172601406) (lf 3539291) (lf 3539291))) (node (node (lf 11208532131) (lf 8412535051706494795828) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 1117018059967332428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958119) (lf 999876090070286348) (lf 1958119) (lf 1958119)) (lf 1026915279751708683)) (node (node (lf 26941055131685) (lf 7896044233139708969014) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1103486371437723656) (lf 1712209) (lf 1712209)) (node (lf 2105533) (lf 7674611229068567592982) (lf 2105533) (lf 2105533)) (lf 1008922871206674439))) (node (node (node (lf 1155085) (lf 1117002666804314140) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 8412670162993851039802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 6493974564656153624584) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211569) (lf 828753601907441700) (lf 3211569) (lf 3211569))) (node (node (lf 188425) (lf 9150449846254446313516) (lf 188425) (lf 188425)) (node (lf 141300197744825) (lf 1026930672914759752) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 6272568601973985820684) (lf 7047258149) (lf 7047258149)) (node (lf 3309935) (lf 7674737351848366751806) (lf 3309935) (lf 3309935))) (node (node (lf 12148056227) (lf 8412580087702768582708) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874311) (lf 8486511196778003169364) (lf 57729796874311) (lf 57729796874311)) (node (lf 811059) (lf 6051252713483388846100) (lf 811059) (lf 811059)) (lf 1026919677798285323)) (node (node (lf 97318390243469) (lf 7822320307239519846454) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1103489670912180246) (lf 14430134419) (lf 14430134419)) (node (lf 1153061708849987774) (lf 6051252716781923729434) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 1117015860944044043))) (node (node (node (lf 1140957193) (lf 1008923970718318620) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 8486529196882861523002) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 7010528434717234380808) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440955) (lf 891813892429758502) (lf 3440955) (lf 3440955))) (node (node (lf 15944730714125) (lf 1116987273641558060) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8412697192288196706376) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 7231844329804901122060) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3416479)) (node (node (lf 10846928735012479320070) (lf 1026919677798481972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 9371954913417183887446) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007253) (lf 828755799856988180) (lf 2007253) (lf 2007253)) (lf 102259682131979)) (node (node (lf 35737416622125) (lf 9150539923744552026166) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151175) (lf 134705074077790) (lf 5839151175) (lf 5839151175)) (node (lf 3449251) (lf 101165405372442) (lf 3449251) (lf 3449251)) (lf 1026915279751708700))))) (node (node (node (node (node (lf 548869) (lf 864790088797028380) (lf 548869) (lf 548869)) (node (lf 1450157) (lf 8486466144289054965814) (lf 1450157) (lf 1450157)) (node (lf 52232641470487) (lf 1103503967650562116) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293449) (lf 6272631663363885400096) (lf 3293449) (lf 3293449))) (node (node (lf 3288473609) (lf 1026940568519524380) (lf 3288473609) (lf 3288473609)) (node (lf 1414162721943142426) (lf 900825483691229248) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393756520526) (lf 7305703361494888349704) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3375425) (lf 1071957877524906022) (lf 3375425) (lf 3375425))) (node (node (lf 1279038238836817932) (lf 8412670155297269645356) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8338874188302428700867) (lf 9371954905720602493000) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 738667311682322444) (lf 135805726941351) (lf 135805726941351)) (lf 3506559)) (node (node (lf 15503515811) (lf 8043735278220454035508) (lf 15503515811) (lf 15503515811)) (node (lf 110514207752328) (lf 8412724223781565628506) (lf 110514207752328) (lf 110514207752328)) (node (lf 8121147479) (lf 909828289731313684) (lf 8121147479) (lf 8121147479)) (lf 1116994970222805003))) (node (node (node (lf 4630585349) (lf 981884780365135900) (lf 4630585349) (lf 4630585349)) (node (lf 6863008549520194945170) (lf 7379562422871689527354) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839167561) (lf 6051198663690790535176) (lf 5839167561) (lf 5839167561)) (node (lf 3293463) (lf 828759099197227040) (lf 3293463) (lf 3293463))) (node (node (lf 7748434236364146507923) (lf 8043591158634331406380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864795044787683500) (lf 1144019866924712000) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6510223393) (lf 7674728314962298044424) (lf 6510223393) (lf 6510223393)) (node (lf 3244369) (lf 891813893100847152) (lf 3244369) (lf 3244369))) (node (node (lf 35736342732817) (lf 9371972904725949218860) (lf 35736342732817) (lf 35736342732817)) (node (lf 954873085387358340) (lf 1117010363385823308) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15973761226) (lf 855785093665898508) (lf 15973761226) (lf 15973761226)) (lf 810742494416699403)) (node (node (lf 101166211170440) (lf 9150593965840568942644) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436448781) (lf 9150621013826612281444) (lf 5436448781) (lf 5436448781)) (node (lf 16577781943) (lf 6272631657866327261206) (lf 16577781943) (lf 16577781943)) (lf 1026930672914726923))) (node (node (node (lf 188423) (lf 1008911876090232860) (lf 188423) (lf 188423)) (node (lf 9002857885867424645268) (lf 954865381221695546) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794697) (lf 7305586267904576503816) (lf 794697) (lf 794697)) (node (lf 3162407) (lf 8191210140623480274976) (lf 3162407) (lf 3162407))) (node (node (lf 10256777044238822162438) (lf 837764093791649836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 140200551866551) (lf 9150593972437638709312) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 828743704692031500) (lf 1876195) (lf 1876195)) (node (lf 3408225) (lf 936856486981271620) (lf 3408225) (lf 3408225))) (node (node (lf 12013854883) (lf 837768491838160948) (lf 12013854883) (lf 12013854883)) (node (lf 117661167575234) (lf 8043744303011894837332) (lf 117661167575234) (lf 117661167575234)) (node (lf 17248936113) (lf 6493929535256949604372) (lf 17248936113) (lf 17248936113)) (lf 837768490630152203)) (node (node (lf 26941055082509) (lf 9150422830154240180278) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034097864) (lf 1103472078591655956) (lf 15034097864) (lf 15034097864)) (node (lf 2089087) (lf 792716004769005590) (lf 2089087) (lf 2089087)) (lf 1008923970718318603))) (node (node (node (lf 11543879812) (lf 126450682920988) (lf 11543879812) (lf 11543879812)) (node (lf 9076653868811560468630) (lf 8265105217603160948794) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867210) (lf 7453205256490795139080) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3424565) (lf 7674638258362913259556) (lf 3424565) (lf 3424565))) (node (node (lf 1269787) (lf 8043681230626878980140) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595480224) (lf 8265096218100487585864) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134155788370116) (lf 828747003226963980) (lf 134155788370116) (lf 134155788370116)) (node (lf 3424627) (lf 7674737355146901635140) (lf 3424627) (lf 3424627))) (node (node (lf 11611185285) (lf 7896107282434980642868) (lf 11611185285) (lf 11611185285)) (node (lf 5436416069) (lf 9371972926716181774420) (lf 5436416069) (lf 5436416069)) (node (lf 2007251) (lf 7010483405318030360596) (lf 2007251) (lf 2007251)) (lf 864791188308672523)) (node (node (lf 846773498580074636) (lf 963870381587398710) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5704818709) (lf 1103486373048336416) (lf 5704818709) (lf 5704818709)) (node (lf 17249067201) (lf 7231844337501482516506) (lf 17249067201) (lf 17249067201)) (lf 1144039658134208523)))) (node (node (node (node (lf 548899) (lf 963869282075574300) (lf 548899) (lf 548899)) (node (lf 3691421747) (lf 8412697182392592056374) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 5460866824533992112136) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 7305649331493499338784) (lf 3244301) (lf 3244301))) (node (node (lf 5436219409) (lf 1035951066443415580) (lf 5436219409) (lf 5436219409)) (node (lf 105015911211163) (lf 8265042170506912530496) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862871) (lf 882806691161735176) (lf 140202833862871) (lf 140202833862871)) (node (lf 3522881) (lf 7674638261661448142890) (lf 3522881) (lf 3522881))) (node (node (lf 1564833) (lf 8486466138791496826924) (lf 1564833) (lf 1564833)) (node (lf 55531042054213) (lf 9371981927318366765128) (lf 55531042054213) (lf 55531042054213)) (node (lf 1071983720075411622) (lf 7305658327697637818380) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 100059182235659)) (node (node (lf 11879637157) (lf 9371900851529957670964) (lf 11879637157) (lf 11879637157)) (node (lf 99739700883462732043010058) (lf 8486529214475047567450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800631) (lf 7674728321559367811092) (lf 8523800631) (lf 8523800631)) (lf 954868679756480523))) (node (node (node (lf 9463472261) (lf 1144014369366392860) (lf 9463472261) (lf 9463472261)) (node (lf 169328347856916) (lf 8265006138411358617658) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120967255) (lf 7010429355525432049672) (lf 8120967255) (lf 8120967255)) (node (lf 3293467) (lf 7674638256163890004000) (lf 3293467) (lf 3293467))) (node (node (lf 5704687637) (lf 9371756731943835041836) (lf 5704687637) (lf 5704687637)) (node (lf 69823350956087) (lf 9150539929242110165056) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025113761) (lf 8191246156226359771144) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490133) (lf 7674701315354766327856) (lf 3490133) (lf 3490133))) (node (node (lf 10625756967207516209168) (lf 6863008549512073887796) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026937276696404100) (lf 1117012562409111628) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 827469) (lf 855760901994168332) (lf 827469) (lf 827469)) (lf 900814488306286603)) (node (node (lf 10994466657705893576714) (lf 9371972909123995729972) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 1103463281693196296) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 7674584207470803320854) (lf 206716307161192) (lf 206716307161192)) (lf 119852807847947))) (node (node (node (lf 9740205138888510980100) (lf 1144019866924613660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512784544503578662) (lf 1026922976333365306) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 5903651732698609958920) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326247) (lf 882793494874718240) (lf 3326247) (lf 3326247))) (node (node (lf 14429905047) (lf 9150422824656682041388) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 9371972915721065496640) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 7453151215494289850380) (lf 15504007363) (lf 15504007363)) (node (lf 3457383) (lf 999907981276201030) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 9150422829054728552500) (lf 1351717) (lf 1351717)) (node (lf 126458200121538) (lf 9150548947436481200212) (lf 126458200121538) (lf 126458200121538)) (node (lf 17181819056) (lf 6125012668180596998164) (lf 17181819056) (lf 17181819056)) (lf 98961147199499)) (node (node (lf 11068262641749675245580) (lf 7822284278442500816950) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107619411) (lf 134702523645972) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 8191210135125922136086) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1008926169741606923))) (node (node (node (lf 11543879812) (lf 981901273039798300) (lf 11543879812) (lf 11543879812)) (node (lf 136902151184567) (lf 8412697184591615311930) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 6493992579054663139336) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 7453367401470543560740) (lf 3359031) (lf 3359031))) (node (node (lf 12550627475) (lf 9371846803936382615596) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 8043744296414825070664) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455)) (node (lf 3408249) (lf 999906876395864132) (lf 3408249) (lf 3408249))) (node (node (lf 15369281669) (lf 8486403092794760036404) (lf 15369281669) (lf 15369281669)) (node (lf 4899512329) (lf 8412697199984778100822) (lf 4899512329) (lf 4899512329)) (node (lf 2023603) (lf 720657311219318804) (lf 2023603) (lf 2023603)) (lf 981884780365135883)) (node (node (lf 7449485359) (lf 1035927976699068470) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 134702523777060) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105569) (lf 828753601236353050) (lf 2105569) (lf 2105569)) (lf 864785690750451740)))) (node (node (node (node (lf 1597573) (lf 1116991671687872540) (lf 1597573) (lf 1597573)) (node (lf 12550840499) (lf 8486511180285328752694) (lf 12550840499) (lf 12550840499)) (node (lf 135804116066455) (lf 6272523563778688778248) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244303) (lf 7010510433512864399392) (lf 3244303) (lf 3244303))) (node (node (lf 1812127763) (lf 1117018059967332380) (lf 1812127763) (lf 1812127763)) (node (lf 846779546229620890) (lf 9371846814931498893376) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070935) (lf 999900281473581064) (lf 14967070935) (lf 14967070935)) (node (lf 3227975) (lf 999900283755282474) (lf 3227975) (lf 3227975))) (node (node (lf 1826971) (lf 8412697176895033917484) (lf 1826971) (lf 1826971)) (node (lf 117111478853827) (lf 1008922871206674508) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 6494019602851450667020) (lf 57731273498697) (lf 57731273498697)) (lf 116553869918219)) (node (node (lf 11879637129) (lf 8486466143189543338036) (lf 11879637129) (lf 11879637129)) (node (lf 14631395522) (lf 9371981937213971415130) (lf 14631395522) (lf 14631395522)) (node (lf 17114800375) (lf 999880488116797460) (lf 17114800375) (lf 17114800375)) (lf 1008911876090232843))) (node (node (node (lf 10000375941) (lf 1008908577555300380) (lf 10000375941) (lf 10000375941)) (node (lf 103916265447589) (lf 900822185156345914) (lf 103916265447589) (lf 103916265447589)) (node (lf 991319) (lf 666607518621007880) (lf 991319) (lf 991319)) (node (lf 3440925) (lf 882806692772347936) (lf 3440925) (lf 3440925))) (node (node (lf 98966046916740) (lf 7896026213243641315372) (lf 98966046916740) (lf 98966046916740)) (node (lf 11732417495893935570990) (lf 8412679173491640680512) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1013431976714698912) (lf 999873891047030792) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391835) (lf 7674755358550294872112) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 7822239241346715402292) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1117015860944044108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 891789699013197836) (lf 69826438291535) (lf 69826438291535)) (lf 981879282806915083)) (node (node (lf 12550758563) (lf 7379535399074901999670) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 1103473177297993736) (lf 6375989319) (lf 6375989319)) (node (lf 140754200461496) (lf 7010528442413815775254) (lf 140754200461496) (lf 140754200461496)) (lf 136347495530507))) (node (node (node (lf 221195) (lf 1008916274136809500) (lf 221195) (lf 221195)) (node (lf 101717107957927) (lf 7896161328929044070458) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224209946) (lf 693629116385280008) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326251) (lf 909815092638990368) (lf 3326251) (lf 3326251))) (node (node (lf 188437) (lf 8043645201829859950636) (lf 188437) (lf 188437)) (node (lf 1441187619047604256) (lf 963880277192048712) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 8781316788803793485836) (lf 1876069) (lf 1876069)) (node (lf 3342697) (lf 122058139566174) (lf 3342697) (lf 3342697))) (node (node (lf 10773132750418740527108) (lf 7896071253637961613364) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259987013) (lf 9150566961834990714964) (lf 57729259987013) (lf 57729259987013)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947)) (lf 1008905279020367879)) (node (node (lf 103915460059301) (lf 8486367065097252634678) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1103478675795738646) (lf 14295916691) (lf 14295916691)) (node (lf 140204310388927) (lf 891795196571336726) (lf 140204310388927) (lf 140204310388927)) (lf 1026943867054456839))) (node (node (node (lf 647179) (lf 1117009263874179100) (lf 647179) (lf 647179)) (node (lf 16711688377) (lf 8486511182484352008250) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 828759099599880230) (lf 3522871) (lf 3522871))) (node (node (lf 119859250946194) (lf 1008900880974053420) (lf 119859250946194) (lf 119859250946194)) (node (lf 13624713411) (lf 9150548940839411433544) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 6493974566855176880140) (lf 57731273252903) (lf 57731273252903)) (lf 3539321)) (node (node (lf 8412526040113556504708) (lf 963869282075770932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 8412724221582542372950) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108019663920054450) (lf 828752501322055700) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1144014369366392843)) (node (node (lf 4228243495) (lf 8043735279319965663286) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 134703329247300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 855785094605422618) (lf 3260675) (lf 3260675)) (lf 963864884028997660)))) (node (node (node (node (lf 106663500726404) (lf 900819985864507420) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282388643) (lf 9150611981338590085174) (lf 12282388643) (lf 12282388643)) (node (lf 1108003719927611542) (lf 630578721601978376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162391) (lf 7231889376796291186720) (lf 3162391) (lf 3162391))) (node (node (lf 12013707411) (lf 7379508371979579588652) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 1008911876090331200) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 7674701293364533772296) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 855777394668585002) (lf 3244363) (lf 3244363))) (node (node (lf 999903581619568790) (lf 8486511174787770613804) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 117111478853765) (lf 1144030862041055308) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843598295112) (lf 765688909446594572) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 123151744991243)) (node (node (lf 12416491657) (lf 9150566944242804670516) (lf 12416491657) (lf 12416491657)) (node (lf 5167996997) (lf 9371972933313251541088) (lf 5167996997) (lf 5167996997)) (node (lf 17114783975) (lf 828750302432985110) (lf 17114783975) (lf 17114783975)) (lf 109956263641095))) (node (node (node (lf 13221666949) (lf 900825483422728220) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759972) (lf 8265042167208377647162) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120868937) (lf 6272568599774962565128) (lf 8120868937) (lf 8120868937)) (node (lf 3244321) (lf 999900283084193824) (lf 3244321) (lf 3244321))) (node (node (lf 954862087049461892) (lf 9150404810258172526636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575607) (lf 8412697187890150195264) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214430625952) (lf 6051198665889813790732) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3211615) (lf 936853188446388286) (lf 3211615) (lf 3211615))) (node (node (lf 11476967587) (lf 9150404814656219037748) (lf 11476967587) (lf 11476967587)) (node (lf 118210990497987) (lf 1144039658134208588) (lf 118210990497987) (lf 118210990497987)) (node (lf 2089199) (lf 1071933684510949388) (lf 2089199) (lf 2089199)) (lf 1035922479140667403)) (node (node (lf 26941055131661) (lf 8043618185729653817398) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 1103489669972656136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007261) (lf 7231916392896497319958) (lf 2007261) (lf 2007261)) (lf 1008922871206674443))) (node (node (node (lf 42334217805837) (lf 1144024264971190300) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 8486457139288823463994) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 828750301493461000) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244337) (lf 6494019616045590200356) (lf 3244337) (lf 3244337))) (node (node (lf 2214764553) (lf 9371810775139363586092) (lf 2214764553) (lf 2214764553)) (node (lf 106115557171377) (lf 1035937872303718472) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 6493929530858903093260) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342703) (lf 8191246185913173721150) (lf 3342703) (lf 3342703))) (node (node (lf 15369281699) (lf 9150449850652492824628) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 9150593983432754987092) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 6125039689778361270292) (lf 679987) (lf 679987)) (lf 1116991671687872523)) (node (node (lf 846773498580123812) (lf 7896107283534492270646) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569923) (lf 1103472079396962336) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708313116862) (lf 6272613645666841002010) (lf 1153061708313116862) (lf 1153061708313116862)) (lf 1144037459110920203))) (node (node (node (lf 2214731789) (lf 1026938369496236060) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 9150611983537613340730) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 7453250292487068925960) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506491) (lf 909828290939273254) (lf 3506491) (lf 3506491))) (node (node (lf 18143888187405) (lf 1144008871808434220) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 9150566955237920948296) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 7305631306099873546252) (lf 131407143526599) (lf 131407143526599)) (lf 3359103)) (node (node (lf 10847144907794593103878) (lf 1035926877187440692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 8486529212276024311894) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007221) (lf 828759098391920660) (lf 2007221) (lf 2007221)) (lf 954865381221548043)) (node (node (lf 11215908654132681342992) (lf 9371900852629469298742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151127) (lf 16443179112) (lf 5839151127) (lf 5839151127)) (node (lf 3547567) (lf 7305766421785276301338) (lf 3547567) (lf 3547567)) (lf 1116987273641295900))))))
set_option maxRecDepth 524288 in
private def p29050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bce2f48f1684cb3f2c0be425d84ba15bc13246eb83061ba632683368ca307a4328460b80aa182a373c0491f411b8e2c48fc88dc307b47f546df83ee3fd236ec5791e4919260f886488db700f478e404f808a013a075c05701d505f6024817c80cb015403241af80b206ba076c05701d90ce60258338866f012c19b406180aa01821c8c05b07210cd60258334867b012c19e433b80960cea0c0c0490301060e0248182818f011c063438f80b60e3a031c05500c506c602c81b08727016c1c945b18af216c2369c6f30dcd19ce37986728c6b1bf431a46cb8dd61b4a322c6eb0c891a4637c8fec8d1f1a4434746818d221a02336c6910cd918ee348863a8d931b2c36446bb8d961aea357c6cb0d5d18e636586388d9f1b8436745f78e0217da342c6850dbd1b5e34286d68d531a1435446c58d8a1b7236ac6c50da91b0e36d86c28c831b6c32046438df6190a2b0c6e90ac117de3718560802317dc0084fff8b323d4a7ccc59b1f3116de2bc85b69e8300f47a04f218af23c82274c57b09d1090e2bf8242848b15fc12243f38afa0fca276c57b09d913ae2bd84ea87f315f41fc43f58afa0fd21f8c57d07e10fde2be83f6848315fc12042478afe091a11fc57f047d16d62bc85b49ffb16647bf4f2b8afe3caa7cfc2fd068d194632881ae8cd3134c00f46598cd21b8432c46838bde155232ac2a303bd16c62cd85b08c5b14fc2efc5e30bbd0ba632a862c856f07dc02482b705d23e7a325c5bb0b860b92174c64b0dd61a0a171c2e90b7a0b8a350c6850d413fee02a8081038e00a40304ff980360cb2782c343083d186601a8f0482ff01240bf407b8c3201ea305c60b00c920c640d82af10611a8e1e285548c2701ec35186128d2b1a5434ec6fb0d393fde022807b0c261be4301804f000a3e827fac057012e092c330461d8c3a01ea7f9c07b0c261be4301804e9fe312942104fef8c0a1a9a7f6c61300f53e867d0817e8dcb1bf43728560856f09f415b4feb85a2080a7f4c11904bd1a4e37586928d371a1434d460b8c1601ea210c07b078610843094fe7879e11e422a4fe5855a0b4a7f1c7030cf71bf433d46558db619520eec1dd1f513f86378868a9fbf160c2d74f718e061ade37e86b68cf33dc433c46f18de61bc230dc61b00f51aae37e86aa9fbb034c1174f37842208ba328c6511e6e07fa7edc2d31ef33de433c4fd99f1608b27ebc58d08fe173a7eac21104593f4e10582e69fa3082c1724fcf84260ad414146ff8e021bfc7c74fc984220a0c33c87010dda16ba329c2111f9118560d7807b0c2a194a7e6c6f90ca13f2e375864a8c0b1bac3024661808e01ec33080c69f9308b47b182829f8f1c0433c4fc5845a3eb67c585ae8c1b3eb43064fc38ca63eb67d682009f833e342d74fbf811617d27dec6fb0c193ec60f785f48c930164024813b1f6206bc3248fbb8df6194a7dcc0491f61182e30986f90c153ede04081c704013ed601780668bf71a6c03d85fb0c39185e30b807a8d2f1bac34b464d8c9a1b1434c4fb38bf208027d8c13b02fd17d603d86130bea196c1004faf8c1a3eb637d865c8c471bac31146618c461bac30b45f98bf2198230fc6f90c3d3eae36d862c8c531bec31446158df618527d4c03900cd3e9e1bf84189f4b082c1754fa38bf219327d0c64d00f617e430d4f9f827605f27cec1ff00f6196c37c86129f3700dc0334f018b063c0233bc5e30a82176a2ffc5ff0ced3d8e7b186789f3315f42da4f97828e05242bb4f6f84161ad62f885548c033dbc30086790d6a3e561418f938abe11527c8c0e902053e3e2c185ce9eab3d5433c4f8d845e3e2e37786658dfa19927c3c57f1f0d17f637885fd0d160b4a7c4c1fb05a51a8e2fa86a307813e1e10a82409f0b17a47c1c59d1ea509be2ce85790bda09bc2da45b38af217a42d94f818b523dfe2bc85e90b613df62af822e9ef73ca400f4f798c021a1a7bbc3cd08a93dd62c785ce9ee704b416a4f718c023dbe34382d49edb0b541288f6b8d0e19be380866e9ed304a416a4f67879e1152333c66705aa17f43454f658dfe3d8e38086629ec3083c1174f5f818a0942373c6e70ac13d7631b86ad8de61ab27adc6b50e0218ca7acc6bb0d9619fa7abc7010d693d5638086ec9ea715e42d84f518bfa19cc1284f4f8c6e3d36379866689cf15ec2734f4b8b1e0abc1274f498026006c1934f47827e075c0dc4f45857a0a4a7a1c5bb0b8611cc099810f05c93d0611a8f3f813e02da79ec2fd072d3cee2bf8273054208fa79cc09b016d16de2f585b69e5f3cbc65a83611959191e10086471e6f1be432d4f35853e0a5a799c5e71e630a8c2e24f2f86e60d6c6584f2d869216941a346258db61892795c29d042e08fa794c141028615da793c5970b361272792c5b10b32166c1a743e381420f8a791c56b0ae21072790c5ed0b6d3c7e23e84a89e3b08ec0604f1b813602e278cc8dd053e28d278bc5790b6d3c562bc85970b69108637c86a2883710842b6841a9e2712cc25885c4895b12b425585c49e2315fc0b684ec9e1f107420d85a51e153c3617b83969e170dec784c2f506913c1e1bf83489e0b0e04029417582ea058c00f4145828a06e2366c6fd0d993c0e2848ef69e0316bc2e686ed1dff1c0437f4efd87aa0f5c00f4efb8ab608b277cc21305560a0277bc14503193bd623c83cf08a5) (ReplayFast.packedGroup 6 0x3d1a8bcc56d0aea099a8bbc69d072144be0cd84e8867b13dc0f5808b0c2e0cf4006800f225d32b665683691961455e8ab8ca906a632d28bac05503d6020430e515786ba455a8b9c1c700c912ee2f784ba82fb04dc0be46b18d6219b4119517186c20db4651516f86de0de47744fb983e23ee237fc1ad1df1197637f8fde8c87190c32e516d838e17d28b5ccb106aa32a2643cc8b06c2321a8b4c58922cf3eb47b05165837e071c6365163847217128b0c37506f23bc28afc59b22bb17ac7a9515b86c230da8acc5f70dd9455e1ab8ca6a2ab131427451538ae215ac20f4ec78be2443a289c6650465143e289856b0a1d37a61ac8ec699db33b46f480fd19fd33b607f80f919d945462f185c4a29f160c2e5514d855a3e3a8a5c2f3071d304e6088c25181e03ec6114c119822304c07e8c4e982303fc07c8c10a2933b1464851478cce3cda762c35f06d63b1280bc20f202d45161e8841ea287165c2f08f529b6710146d9514181b6310a89fc0d3188544f689e80d901be352289ecd6501aa367a89dc2af1eea44e616991378d1e1c2289ac29d0b8944ce14d82e6a2631314288512f83d61b9a896c29f052544ae1778355066944a643f842f1119449e0fc817e805f00bc0295125802e0074891cefd07e91a7e349869ea243168c2ed511f812e031a88ec0470c35446e1ed83050aed446601f83890651445e191803d09d543ae2f290d7021a43aa889d1130cfd429e14d90a6a22b445405580af10e5445640a80ad1315444e35d8454a22311547adcf5b02093d7602f8f5ca21f0a6c2e2510d8a82442e2cf85d8a2130f44883c5a90aed44162f98f30a2070d3c1c351018b5210727a8c5a305823d4287fcf47203d43f626284e6a12f13a42738041212d43ee2d48418a1f3086c0598244a1ef11f422950f586320c8400f4f5d82123d741f44ff980263fe2879c2af05a943c674c8d29037e3aaa877c2a90cef167c33b50ed8cfa0a0a875c3d1091e168420e50e984161552873c5350b99439629e854ea1c705b427450e19aca354407d8cc6a1bf083c055822e9e0b169478250dd856a3c0286dc6ef0cca3f526a0cd41197203ec6a14f5f8b2a3d7a86cc66d0d61433e06182509ea3179c2ee4d6784a243642d74ce999d2433c6b380fd19f537967a8870499d333a46f250d98bfe1bda83ac57f20e9435e24784b8a1ab11f422a50d38b12084c1178f1d04a13db62c4821305563db2868c6d30e09354e2e182ea99d3354c07f8ce8a19f03e407d8cc8a19b16842ee50cb807601aa864c665039a08ca0a5c14b029a15da863c05b076a1a42207c40f05fe0d3a733c0870112399a862c58b0b99430e0e890c1827e06e213fc27f0dc942fe0198052a17b17bc2a746ff8dfe1bb285dc33f003d42e61ce8399199542de06e8cb884ab3dc422a424d849a156c12a46578d0a195a85ac03d017942ce284818ca16317ac2e24fef9fde0f02049c093012e32ea857c68905a942b62f285d8a15707a409c81bd035d42a67a6868aa14f0ae410e8290a14b1b2438350a384ee3c82850c165047d427e23985c4a13b11cc1f840c187b211a205dc0c1002602ea840d08120f9426e1f887e18ae2139a3dac2fd06911cfe3da85330a5e1cfc3f0832f82d24122192c325002e0cba84cc5790bd2171284bc2f7064d42567a9856b09d1424e23883d307e5116e241845aa1230f4c1fb508f855a0a12211c5a9084542362d48260a11717c4105854ea113082c171508787a20fd2842c31d07f1420e2f984b4a10317bc1e2907f822212d283ec5ef078a12fa83dc20f055e094217cc57109d2139c02082f9064d41e6239907787a20fca83ac2a10b8941ce10a8242a0e319f47a68f36a0df06d479a506d8bde1712835c4c70a4d41a62639067863a139a832c5bd0a99418e23e8456a0c3157c1434fa58be23e9282fc5f10b89417626584c9003d416e2bd85c4a0b30a7c2e250578a7e176282acfe105a9414e0588106a0a314fc2ed504f9f8e18ca826c1b50a51412e35d8456a093131c2745047836a0a42822c211050d410e10282e4a083015c02a903f8252041234bc3cd08b1185e02486990d2e3e8c30b800b02fd40f601d80689a47022403e80871a4540ee013808706e2013a81cc4cd0a4d182e1d0802b0c1512f60178068896f12f42dd84b6a06f0f64237848908cd19a620180c68a0b135433444ff8036027c050834f09fe14142bb503587a20fc235cc6d30d72114a19dc0610a66018a0c0c33b030140ce10a823ea0630b7c2e2502f8b42179424785dca05b151c2e2502b898e139a814c53f0a55152e2a585c4a04f02e4060809f047d4096342864ea0470104193502183d613d429d501f898e14b219dc64d067540761088280a0373f547b18280a0330e940314d339a6613dc69d5017845a199434482d285bb0b742e2501585ea0c9a809c01d065140462de85548c8f191c0bf500f803205da806c52d098e13540bb500b85ea0d3a804cf2902ed1816302804ea00f15fc2bc8278a00b17dc33150038b421762800c29705993fd600c80a3048205da37cc1e90df13fb62ff85609fd70bd41954fb39f66181a328c059037a04e432846fb83d21bea7e4c68f05a93f0e17d82f90aed3e861d883c09e2b178478a4f258bca168424785d89e3b19bc3314701810e1bf60f481bd0df704e437ccfc3035d)) (q (ReplayFast.packedGroup 6 0x4cc69988aaea667110c999533788562a2a99ac42b15f14cce21b8aa8a6534ca4220842b15ed4cc62158ab891c7110c22588e2a65f10dc22588e49203110c21b8900845708ac1f4532d88822c42995c5a50a194ca65a7843515d54c9e20f811b08314c962b683f0a64717ac7c1532185ea0d2a98fc2731f494c762f99074a63711dc8d95319a5fa08fa98bc2af05a54c36188930ca62b123c8d8531392ea0c344b25311a26e1732915c2af2456480a987c59922b909562c68483079e09542e5530d861e2b82985c53112314c2621b8b76a60f10bc5a553058a5e23d2981c52f12f14b3e29788fea32316942bb84cf2321134626892cea603120c48552ff84da3f462f88fd0a5fb05740b5801ea5f749244ec52f9823a46c297bcf571eed4bd62c7859516f9436686c83e8a5ab4b5433152f39e3a08ba978c58d079e120c12a85cea5df120c59052ed841e02bc11752eb841e165436952e981c208ca973c2750b654b968d98f6524914b8e7b992e1a15208ba78ac2751e294b7e2aa819d07094b7601b80bca5b7111c57552d9888225aa052c0a501a14b5e1ed8576a5ab3d5c22a52d3a1ea139a968c58b15e94b3e0c38510a59b0d0c91652cb88aa4b2623b85dca58f169c1a18510a58b04b416c52c3802a007419352c1806a069286ac3cd21a94afe0b784eca57b10f42208b04a5772d842228aeca57311245b052b5841e162412752b3821a3c3a4d9c585136547965c583cd16bd46f695a91bd23ca4aca95bc22305214ad695c92b725694ae65a48b5f08662b9a95bc429087e2bc295acb05084e2dea959cb4f085a2baa958c5830b12161451152af888e10c44b352ad84460a4a771c43708962bc2722ce451dc6129c7234e458946128472242238446089400f4f459e8a179c15e85dc9f1b3e347ef4f7d9efa1152955c5a70312131428652a9841a08b289cd1390b994a9e2628348a54b120c8a752a3868e1442950c31d21f94a7e0c9850ea53b053c7e2529b8d120b6294cc1c924914a5e0558232a52b049408152938a6a153a948c0ab024647d2947ca1115820abc5cc528d843a44228eec12923b94a2e1b9836d06c23b9a944c57305214a1e23883d307e2424c942c2f7250700fc194528181523d8293fc4cb02be13a293ec3d308e20fc293dcaa700be237a93cc5830b0a2d0a93bc4cb02c213a293ac5a50aed49ce0549092a4e304a4879526f88e20f4c020926d807a0fda935c579043a16742bb45fd8bfa16ba934c21d0531499e0a99265855e405a904d2090831498e10391b6a4c304a48fa525f8bde153292ec6ef0156144a92dc3c5096d496623f85caa4af083c2c985f69f130aa47c45255a49207241695253898249460a784e8a49f166c7bf524d87b243ea919c5852465492e0a99249841e08b2923c42908762dda922c1950a9d490e14d821d05720a4a920c03900d148e61079238a47f0eec2fa523d83f6077a8fac2af23e940fe31d868f02520a7c79a829101ce0aa481f82d700ba07ec0f1523b83be078c0b38068a473053c1165237835635c625e81e69ab7356c6b880fb19ad48d61f080f508d13d162b78f44a46714542d75231816248be7be83e8a45b1694285522b9f921c22914c5830b1e2862913c21d058a0a42912c5830b162e9a911cf35022a0a42910c05d207d487e38890530efd4876829904f2355486e2f882090aa9486679b822f041e270a8e9c2a323a5485e0748858a42b049442452138ab2173a8dfc3f105ee46fc00f521185ee0fc2907c26d04b9483608584b8a37f02741f945e18bc246fa905c12105a942c62bc90b0a41315c4285520787b6007a902c20703cd480e2c782af0b9948060588f8aa3ff3d8c80e51fd855a3f7c7aa901c9f173cdc7c58fde860b0c1417b84e6a3af05348eb51cda39a1c12802c20f200a3d828fdc5710ad610628fccf650b9947de18484e6a3eb199c7b051f3825204228f8c0b1046547be2cd8418a3db06a40e881a6a3d7166428551e98342079a8f3c953055e24ca8f2c42f088a2b928f1c3dd0aed1ac635883e896f3120c5bc51e188fa19728efc08f0c25477616c8fe10b5d476e2dd8554a3b341147b18fd4a3af04fc27451d5855a29fa8e9c20503cd47463448f68a39f05cc27551cd8de23f7a8e5c2ad0ca547260b484eca38f10e421d8b0aa38b05a427451c38252040a8e0c439084a2a2a8dfc5970bb946f621c843b084a2bda8ddc2070aa946e67f185cc9feb026c7fa45fb876e17ea8b9c02922e545d60249174a2df0d8c8b751098afa442280cc0832031435e2f290d688b70f3c22d51b78bde1a8a8dac08b0dc146ce1578f749e8b0a6c7a251a78bce469a8d2c217234946c62f1910ca35f00dc03451ad8f0a46ae02b8059208946a62b68f52a34f0b0489051a5853a0a428d1c57504c5468610b829d0525467e1778338a33b1254060519b8bca177258acb150a66240a8ccc47307e54586262850a9e5f3cbc1b19160a32f00c478d519588de464e1e98468a323134400f518f85ea0d1a8c6c02d06d2137c189425984b609647cb8577060a007a88dc0172236085405b518b827a06328c4c1b503bd461e6bf8c2d033a35da210c1ed011e10828c2c42b086210dc5af45fb80ae012c20085fb2255460e26191598a2a45642d7512789f6449a8c0c361189945fe3069172a2fb14f4287517b8512) (ReplayFast.packedGroup 6 0x3c373543583d248faa19c12d024a210aa18d42f15920494427542f825a048c449542d808e0124129542b854608140ef54298c321552a13c46f091611a2a10c09b01a13ece0438fb3009d4bce7ea88c6a0f74bcc479907b086e23f2979d07b11fa4bcc2b585a511f6145428c88f911c2139c18e9420a5e741ec47e92f308962382a0fc49108394bce83d88fd25e623ec28a88f9284241ec47e83d1063a427422488f6a5e7133497954198236107a979c3430a7a142a871c04102ed41ee83d88f322be23dc37990e3114209c413b88b511a6083c8a188ff055e4b8c05587f2a0f741ec21588f0a0f71bcc87188a1283223dc2f58f53228615b42c0859d11fe466445a80a9041e09dc46980c525e641eaa0cc6f321c622848a188ff1f0a22d4107827711a6031415793eaa1c7438c47e85e921c623f413a8f16a1c7506487188f90a36507c470525f878a497aa0fd41f284210dc479942387a2508aa12c29d0489508e1a19326a843110c478541f8b4a10dc4795419a83223eaa0ec5a703123fa2a0dc4cf068a1442a0cc51511f2505e0b69048a1a343442e754158aea15bc20e5413921210f449054118892110c482540f890e03b431486bea81b29d415a8a14a817133428653ff8b860fca9fec2bf05c520de15093fe8bdb211c85188470bda1bb477f86ef0cca22442c193fd111a502c41b829b281a173415485f104164124172816d04da204c91c8828a81b14d4845540ba7fa223442385ed0dde1994824814f02da502a9fec847041617c4a0688910b0617b43768eff0a9e14d42e682a927fa14c43fd53fd841617c415193fd05ca09b4414810b21ba20dc0da8294a81b2244a06888d0a2a501c447540d9122160c2f686ed1dfe1bbc33285f1041641242a7814f02da14d440985cd1faa08b4154940d106d17b62f687fb0a66218aa06c29b041e0b941368828a8173f54409540987ba107aa03c5f1041643922f6c2a3040a0cbc44685ed112248cc44785f121c917b613b85ed280b0b94a01c10f05d550061348f86a7ff09a481953fd854608242f882e6a7f701049b453f995c6276c54392e512c53156043808f18a93c762c78f1ca7ef39fc2288dee9bcb163c6f28f7480230bc401680109fe701147f9512b87324632718c3b722550cd61d982f3066905360dc814d0a4d351e06f80d91a8d38ae7188e2b081236729fac4c70a514fce29f854ea7c34f8434453f18a7e14a29f7c47123254b2615492c8a7db133482653eb8b1a37947eb53e38a6a4f8a9f4cf651e6d4f9e89b935ca7cb15bc2b684690b860a4a9f1c38d0a4d4f8633d93daa7bf03a47f353dd81623d829edc21105054f6606a80d318d54f5e10885f6a7ab11c42e253d38bc644829e8c2130556093a9e7c1ad03bd4f3629f906aa6d717c4104854ea08f0a7c8235289a09a06d4944531f85424c7a8c4c29f231145ce0409172a27f11bc89f529b853a4daa875c47321d5449e32681828dd313ec37491268397072c864929aa797081c0b281aaa79311cc25f53c78062014a850c2a521414f161e793c381d2115297cd2f90ced4f06273927f21e94efe0588f36a77b0a942e253bb807e0c9a9dccf91276f3d3c79b53b5815246629d9d0550b5d4ec62f2909ea75f4b849ae50e3898a438a9d6c47d1ee94eae0668349083d4ea6130819104cd4d3e658934ea74f066c9cb53a583423cba9d1c19304c54e862b6856f014d4e7e264831b09cd4e7606f80d318814e6e19192bea7330654133539784ba063c27493958ae615ac13045078a0e15da9c9c47709714e062639097270140568aa84c503124e4c0b79014a727169c288539184f206a29c7c8b90a6627a29c6c03f01794d7e9af8ad2a5af16a496b51f9855a47e47ea538b88922c5a9c4c433170944fe24480c0a27b44f462f913f18594e1e29e8528a70b156c2e751e38b4a478a9c1c14526e54e069ac9048a6ff045c08e8292a6fb16f42a748b1855e0ab4458537b855a0a0a9bcccb1220d4dde23b80c0a6eb0aac4a053738a1e4cac7cf510787b2441a9b8d0c30a514dbe2998b30a6db14cc5a25019805640629b5c21704814da617b801ea6cf0c141cb430386060e5a333c66704594d9629a8528889f19ec372844f05054d8e0678262a6c3163c83d535f950a0aac512535d855a0b529adcf651fa94d66263852d027e4d2a9abc215220d3c769248f1d20f54d561e38554a683169c658857693b34d044ec5353855a26da771c4491dc54d4655782ad14c14d3e2d491e2a69b13a42b9823ea69706e4296421b8432086c00f4cb1843e32c29a3c923123611e44894cb18442007a573cc4d081232c251ac44308922b9a4ecca35056a276296dcebf094e38d27f4cfe904c54af695e92db16bd4cce15685cf1fc60a12998d33326614d1687a92bb8b520f74110857697434d1c9a292ba972b17448628b9508fa2e8212fd0fb0b5215d412f51b9855a46e414249bd855a0abc4de5349887626ea9a3cb1116d610e45d25345887e10ec5835343855a0a02515c5ab0aed273e51582b5139d4d0615782ad138d4cfe3398704a67b027c0508576a6773f5415691fea673084410789c0a1b7436c7ef53379eca172a6faceaf04fa37d24d9c5af1fbe26ca8e6d1cd229d26664cc843512e54cd699b844126694cde5a8843515d92aa65548441266d2aa655484351511))) (q (q (ReplayFast.packedGroup 6 0x42162399084987330e48d94d75838606fc6ba545f840e153aa2ecf5908b137fe10591b680fb008c28f807d0dae18226fbc2b51bed37c66ff84f71be14ebe10893aea8b733cc6ee80fd1ab9512e10e8f3499db03ec3334c3199da30c260cd44b182b516c60a81bd1831516e0df81c318dd516665f84df1995515e237846ca8ab16ec2d854538546410a14ac29b0529512e60b8c6d038e31e2a24c59f0a82133428554418b7a46eaa1dc189040e069401781e70b7a43920eac29f03aa50e608a8296a81b006c0da8225203e3cd407a8396a39f0c8c8e753f7836a0a7c03481e4a7ab0a940b281dea70f12548015311855a4c449ae534f855a4f849ae53138b7215528e3c10f21193eb62c48fad2491429e2978ad49d9f06d48534e2f8afa471c767844b08924c4c05588531c5e21c2989c57d0afe25947178988a47b3da47f09232a38f15e42bf8443015e02b440b51a18a5e25ea2f6c5ed1125467e2619256a32b21a429987fea31f15ec2be857f2626262a8a0c589276544de5b291c7173941fe21f907ea24f2c0c8e38ae8a0ff11145ad5031896a044425f501b806a3faa809c49109713fee2978ae09fb7158c2b38111021a10727a2c117014d3b66221857b0afa38bc76985151daf11245ad4ed388922d72767c5790afa15fc4c680ab10ed3b2643b80af102d3aae2978b409d5314bc59a4ea78a5e21a2752c52f13013a5ea068b9e9d2b0abc6f24e318a7a1532717c5bf0b7237ee1e2907f20f937e6266852884e709cc7e84df38222042c7a24de7835a48f26b5c2112035357e08b84669ab700548094d57815241da6aad34f003d353e2d0849b0bb933f613c81a299d7167c2a1850c99cf0f6418141ff808a07fa321c0870116023c63441ff808e012c6234157810e07a409c8025037a07fc32181568dd702240428e2e8d3f15f49ea469988fa453a1c8c5c303c50c4e17883910d3e0c4a326d07908e618f601f83f08bf70ad41098280825f13349c340ff81fe04bc31e43b98cbe080219ec09d014211a2176c26b20650ade29e903881ff03fc31e425f9d7a13dc73c412b823600cc029837f033e064c0ce8619021a044c0958ed704be3902095c12b05c60bb404d80d11f0a092408983510c9a1a641689331067a37e473e82b719d63a5219ec64d06a2092434c82d1067a37ec7648e83056e0bbc74b83b90bf50cf693e83b70946100455a833d1566427418193f68d3339dc7548ea51d4e0edc17785fa8c9b3af473c8ea31d82100467345fb89ee1a62176c09b0256034412483510bf6387409f801f05da193234cc1f70dd5193670a8e351c7e38e427b81f70802449c19c45fb8136034412483511c2a38fc71c813b09ee10041db818082570d4404d83fb02261a64675812b1c82387470a8e371c7213dc718864d1f7104ae519812b04bf3aac7688ecb1d0a37f404581eb0bf504ae675825f025637bc73c8e7d1cee39ec04581ed0bf504ae1fd812b1d7a339c7514ceb827e02dc0b291a1037104ae09591a5016d28ce2d284d12836007a095c2e3025628cc27b8df91d2a09f425183c5145d28ce4eb902f09462b12095c1f705a237cc7528ea7025617ea4ebcad114660ad44eb4ce7876e0cf234cce3f1d063b5c7678ec909ee467c34c8fa31d5213dc7dc8e97067a0ee61dc83b31db21494769407d80fa013a63dcef905563f6a61cd13721e530d613b8f16986730cc07e80f919f930ce67580ff1bcd30c66198ccc8dd330c466046419ab61ba46188137186619046aa80fb1ad130ce6b580fb1aad19061dc86409863353c07d8d5e8dd3332c6608ccd077204dc320c2ef06aa1ba231eccf901f2339a1c9c35507ce214a097c0fd1bc50186239857d220a50ec1c982f300c204bc34e42f381ca4502030c63d08e617cc17994412876127c2be82cf005201840e1803f0b8a40c4150829b016e00640dc80e518f5018603f864100c118f61c9944128760b3c24f86291862048423985f3097250e4097c2f3007e17cc239857d047602dc00c90e3025e443c87f85c48c53039406d8c40825f048403f943b05e60e4c23985f3097200fca2082cf093e3c342268465187241d409780b70c7a024431480ec986330c434ec0e50d3930c603f8ffb0c831844320812e8d3b036c61e463f803202da302c12120f90e4e23985f30242046c25c42f381c217cc03f943b28820bcc1c98023059e127c09786050c7d0e4e0908393067711cc25c42f3824217cca25907906a2463c03f943b28820b3c24f812f0c7a3ef4179833b18610bce167807f2882127ca1d9079289204bc31e869d28a60bcc1c9c11b18410bce8ca8c351e1a0edc61982f308a20e4aa29c2cf00fe510424f94529843036c6105453825e18f47de833b80460ceaa24c351231e5122a25c473289551461bc83631bad513e0df81e903fd513617d83288297052c0dc544b822e12e2a24cd5706c6308aa23c329003602daa22d28708d9510e1bd918ea88311cc2f98121288212e401f943b022e41d407d80b7013630e607280db18715106090943b01fe03ec2f984730972045c0728c22a87b004ca1e539d84260a0a6a3cd47273a30aaa1fc4e521c519466628cbf0ca2330aa1ec01b065150ee23985f3024250daa1cc11d05c550de30c84be9097223c096884a8dcf17ac25f4617806202f219bc2fd069d003630b8337001a) (ReplayFast.packedGroup 6 0x137c7464399873235ec66181c71ae50e666ba8c15198a021c32842378a12000c19b8195046e033ca0a908c846f065c00185090f6a15241c5818f216607ce00a86e683d3033c0d8ccb12119031e06387f5015e1faa063c0ab015a228a04bc0cf220101162f18d4e80071424001834f004b0c042964021a172363a008c0111b260e846684011874a0e6466740038a1200442de85470a8a14b42b9856b060205241a4818d0492033c84693a90332077c554800300421c0401280dd1b5900961a88025009e214c3018fcd008a42ac06e8dba808b38b40888f22804331fc62480c718e5000e1a883010ad615cc2b883fb00b6000c0108045008e031c63c8c8118fa0eac04781ed083a10843308111022e129c04b8c4e818f0fec09c80c71382447c3108fbb2156320c0f9827d0361031e08b8f22808b08dc61f402180b6009401080890756013c7f986090d520f041ce804503d207b468d90cb1d35011602290cb1d1a07cc75640459a2e07cc69040218042021c6918eb30dd63e6c01d810b28e90086012804f008a1bf401081f31d5d011630385f90c06187c4ee8e8f1d3a36f40888117236a447c6ef4021804a013c3018fcd027228e437e81b1022e37d2001c35107f62aec7338021000603746d7400380b60eac00140218042397c0f68e60804307a40f98e648007011403d8ff30c4a0084001802300d6031c66d4abb80b631bc6368c3d18ea31c40f480470756023c2fa90cb18292aa6184838a9473011402786fd0c063ae475781f3218d277602d8e8f1d423a7404383b503da3fca4e0cc5118aa1bf211bcc41046e312a380c08701123ada11bc08f0df900461fd85090a5a15c42b9856b060205241a4818d06a20924067908d275206540cc85551e161074088811700221c0411b8e1118e6009c4ee4237805a08dc63f8c89101e319a11bc853046e388a429c085009e180c7e680d91b8642ac6dd47019cde329451c8e4c8023214c00889c11472387c3808e2894730094042804f0c063f3406c8dbf215636e24e0c69d1c19004601380111382277411bc0dd046d2776042804f0c0e17e406c8da9236a36aa4e0c0e51c0d004601380110c52021402786070bf203646da91b51b6d18a606e8d9a802304e4314823700221c046f048538dd222dc4298c85101e318a45bc69d18b1214e09c8629189e30ec008c05b008e025c88f8625002118a6314880f81161bf2374cc5b01b630fa373c01d029213a419644ada2ee1a9216fc53d281507662bc82df03b212b41e34641840e053c8c441d98bd207647a94393855a0abc4e042379b3a1c046cc41d9916e0b7c8a185e90ade15ac2cc859d0b360f1ca3884af1e2e047408b848d03b214b414c8f0d072e006c00b8069046e08e405b42378dd230c40299335155227748b7915a83b317a416f83c71e2e15ac2468117023612bc2cc94710b36167445b8ef703b208dc2a485271e1a0e5c13a81a10336006c00b80b70dd20e4c5548640846f0b7c2f483c703b216742cc8ef7022e047408d84af28e2166c45b854f0a4a28e411b814f20921b9c374c6e910da110442a46e9886a10ac42946e7986233a419286e701c202b461980d706aa369426f8ae88dcf350437480db080a092c6b68cbd1ad20e844f3423785be450c1e385e9022e28e425781d90a9e14d478b811b0b3251c42cd859d0b02170c45b84770af20e4c85f82371e8e075c4078ec70dce2aa60718c1087274124192839301b603846a2480f8b8608dc7a38ec7266a2aa44078823104a109c40f480fa5ca202421a880e83b3076403643939c1a383c6ae945b07252ac6157935294db27fc53182ab1561282e5368a0b05562aea51cc5e9116e3c5c11c80ba916f17a47a98a3922860b7c1e385e90ad612342cc859b0b3a16042b685c308ee0fc478685270a5a14d42a48c350b860fc41f9803f1e2e08e445b81d72092511a45bcef70b860fc41f98239015218640d2814f0dcf1b9c9fc88b71c0225cc4a98df11011380611986631dfe172c4ccc53311dd22de4f18933266e08ca373c6e7086a279c29988b68dcf1b9c4cc8435101e255c6f8c12324551b9e11986631dfe172c21a8b290a66244a16fc5e90aaa3d4c78b856d02220b7c51c85c30dce3c9c08b846d250e066c8244a398af2171434f84731e4d0b7e2f48c3505bd27766748a39056a277c21589dc947328ec2158a3885bf17a42bc82df0b8a15542a6853d1e2e3d4c0ca859b0b3a16042b793a528e214d40fd8477228604748e0846f022e4dfca3d9465161e278c522885f16020aac0748df11c0151ee54b8a8b144e20fc54680e904a947062f4857905be17147a9859b0b3a16042b5856f274a153429a855503f611dc8a18f2708ba4dfc29690c32092470216fc5e90a9a15547a981111e2e166c2ce85810ad615bc2b693a50a6a07ec23b91430b860b7c373811d1e4e045c2368525212e0a648e0d47b238251dca32c5cb28fa519438451c1a3822a22a3ec9b72276289a968c58d25a151ee56d852f160551e6298852f11c151de571852f161951d6053801ea0eb41d405d5473a5fa090a9d2c5e90a9a14f4a388555274a3c5aa38c34d08223d4aa37d097064951b622e8f0ca8d704a47c8527587a249d2a34c37b09cd42968528f1ea8cf082c0d554658d1e3f92a31c05f016204223f0c31d0fc24272a30c31d2069)) (q (ReplayFast.packedGroup 6 0x41aca268526839f073c32c822c8c1315fc9de45078ad6419a280cb210a5e2dda256c52f1499129e1ca852685d309442018f7481db17ec7e781af05d203b21e1c52f13d50efe2978b9e875b14c4491438f836a14b2031c16922a9001e1d78083073a114407686311f561a84308838f000e018a1b5c36b1d22070c734436b838e06fc731433985425002178c21728490bbe013836b118507de1ba88c30c121aa41e14183831a0d3c12483fb223d024e280850680f717642b58526801b247c607807b06a200346688053006a332c1b48cd480f70034668807b075e334c08d8cb90222036c65e407b80f632f44e08cc90232036c65c407b801a33440c1807b0c4e3304049810b021e303c65d8cc900ae07dc7fb4183811202344eb407b89de060c666800d19a2189c660891f181e19a465e833906fa335466584f5094e335c1778183199a189c660804905e20cdc1fd83ad00f61b0c79e844d092e121c66943ad8c4e33040f8852519850bc60068cd1199e004417884ad077d0ce60c18ccd0692005c02942ef80b2016c4ee8cc28307060c65c81191992003466883ad1381060e0068cd1075a189c660840501b632f4049810b021e303c65d8cc901121b7a006c00d198a247c32b8c0e801b335448f8c0f0cd232f43138cc103d6022c32d835106fe0e046668ccb09ee0bbc0068183076e193c669869b02360ce42028cb88cb7247c6078669197a022c3138cc103d6335402488c1197e285c09b861900a6516427680170f4e28d432f865b1f961a440bf818309de3c1c6664a35997a022c3138cc103d6080c0918858942f335448f8c0f142e28d48aa8f0b06c2333251ac03506c2333417a8328942f33541b68cca830701e43138cc109ee0edc0c18cd30236047465c824b199127762928cce8c4f247c31349d7997a19a460749c1923e303c3348cbd01b632e46638113033206840cf8cbb1982331465f8057009207dc168808b03923e7248fd0b701ca043465e46278c4e303a46fc509069d19a604986278332331a049c093198105f6178912a8127043c664810d03ee04440858cb919a6092c04986690c4e3e8c0be88de91fb0ebc7f848df918232fa461c089009d195e0d08cc683eb07d40d786570a7523060cf8cc6894340940bf43c389420f0a45dd07127b519462d184178bc60b1c828406ba57a00962258a3480071424001834f066e0092001c41700060474087924f24b601aa20bc5090f6a00941a4406b80d615c41ec8f3d0a59103e028838a881b08fc7c3803d017101ae001811d012e01aa1ccc5cd0b062e52190c531259d01ae29f806a84af110c76b41e994c210f453c4147840e4f5205fcac308762ab2035c509216605240a38019002a462c0018115023a043c296904900d615241bf8f0b1e7a49f406085c300d20a5c0ef82cd059e4c7c05b8421073214c488a406b80060454859814700d60524284852d003200548c58119021e15540ca820b032e0b347958651017e44f207fc0ff21c101ae2de85f12001000e284800305fa1ed419b924f008a14840f4806b0b7216ec2de85f10bde151c2a28257019e103c20b8f972165095e2848521066e0c8420685a904ae1c0667385768dcf4754566440d8a120c840c881df066e0bf429a90b3002a4adc380840d023e039c37388a38822228c29888b09167275c54182ab144522c65108acf05562a02451c53110a71fd44ea82b514611fd615782ad13851fae4eb82af055a2712373ce450dce1fd491487ea8feb14c45cf47eb8b9a1c0c382867b0de21fac7e78a7514f248cc53b47eb942a28649198a168dcf22ec465892312422474373891e8823104445988c3056a237a208c8b111820aac468440d881a10447cb47018e020cda1d0c08f0df10c8628483370e0214243da833707420c84284918b05e6077c1be90351c3a382c71381bd08410e8628483370f6a0bf41d0837d206a1fac859918b0032051c11f861701c2036c6a447eb80a206c21d0c509066e0bcc190d08d07425052179d18b035501ae28480030f6a0cdc03583d10ca23cf493e909308e21a7c24b846906fa08e40858113046f0bcc62f80dd1b3d01ae284800305fa1ed419b852103d208dc0358015031a09ac0678215211901ae284800305fa1ed419b852103d208dc10d83212166462c00c806b0172090a380c1110216030479e46fd93b24d7a375c9d90dd60ab41c982af26911bae4e7843b0c53274c15a8a2e80d714240018337008a148417e87b503d208dc8d283212316086c79d90b3003215fc9278535033206548db93d51e7a339c03584970aee160420b80b90266047c07386290dd314cc21046e78a2a4372330c0dd01c603946a146298266198437386e90dd618a48dc8a47087a2932314d42f0c511bae07183988dcf188406e8c148cc322d447f88c720f6437447e43218afe339c9ab41e989d2139c190918b032207a2328c509066e1ed479e927d212611c424b831f067a02da312c29f2445188631081c3037a337a310ccdb037e36a230fcbb905a22ef211bc50900060cdc11b83a1892e3cf211bc0030a120cdc3da924f046e46dc2aa837f1e16339c04b90b32316005400c80bf00d206ac04b83a08c0714bc47e43a183c209e416783a107321086a08941287430784063911508420e840719165182d10860f080c701c630521d0ce5f1d22) (ReplayFast.packedGroup 6 0x10fc42f41e1835a07824b0c2ad275e0b5434486870c6a3bfc7c78949933e3e4440b4945929210fc4a24959819a029a4a1c9430b52170c2de8491019e12d425c9101282a106c08783db04ce399c92249438b8616f424880cf097250548e3480785460a7c4038961146220fe2978a28900f0a8c14f81d3107e43ac83c80a90b820a948af88071286193479b86631f8e25645468ac115a603a49ed89d915274aec05b4a8d907e41e405482a303a6201c4a189591e6e19b437b86631f8e25849318a8c8c0b18147c84a8d88962a3454880e9246641145498df7835a04ba4b0c943238925661518959238a21224acc52f1081250e747883e92630d248a94807854a0a8c40381d312b20a7c4a180e90b8220fc8af90eb12c241e43268e8f016e027495d8279059a37dc4984e8fa0f219341528f390ad60f44a0f483fa2be20fa711c10d097120fe151883f0922170c2de84b5155e0f14544c44b151120fe24885c30b7a12e425a81d3054a0a8c2e081bb1d1e02ec711810d021e106ca0a8f231d32457c1e2883f01d202b46a885a925ae099c0c483489aa309e46a84e998886457c78c4dbf81d202c46df4e91878a12d2747c5c30b7a12d48af8e8f158139be0748e6e9d1f10fc1e28a8c9d1b06b49b2483f909a10fc41f4e6fa5aa3cda700c0e9079a444c9ce4c3581d230d2531c0b114c127fe497881b016226ea4a8c951107a02c45314831928220bc05889fe82cf2074418415b82b6059c00f481d9c0220744274e699e924e3240ec2b51039399e28483c50691399605580ad1291398e1e8909c9cc3040c31b86331e9a3d5c7be4e5f81d202ac726d3b7020538b609093929c53048c82a4e2788ee4332711c5c30b7a483270fcec9015a02ac4c64e1da6ea2542707d14d1fc635a20f0c1fb03c138369c2937a9c170aac9ce4e01855a0aac4174dfd82524d726facd6f27b236926f8ca47087629326f0c4432715377e59c843b163d370e4d18815025225726dfd3b7190536f629a8c409b770c248e44db994c610ec5424835815602bc41a4c518556084c62891b29b4f0f6424a8da7233936de29a8db583f6153a6d7c20f055e4d847ee82d487530ea40844dada7d245326d5c0f926b936a67859152916311244d1485390a622c20e9c49703a5089e2de85b083a70f642e180c108ce044c20d8f23282a107488082fd044e16940e9852503a6044c20d8003040e106c15282a328823c1c9c841d382263c8c2de852903a6153a6d3c5a1022610726c9d13f091248326b6c53f270d35a615693da9abf297453a843b14fd30b6616846c997311cc65c4d458b1a49626a1c57d24e93506040944e9a4b0ecc8a54abb8be22aea691c5e320a10d162d2834499d713346754143828650fa690c5a5283519361e8864c9a3716a488d4d178b0a460a683c0131fe9337e2bf935695cb2b949944cdd89924a9a66dc29b25590bce17981a899af0dec1e34cd5807a3dea669c0b7017600fc93e4cd186fe4f1a667c08122d932b62b691a29947328c1b191569947328c1b78cac99473b9c1ba8ca2999b45247664ccb859a3b0a664c2ab197d331e339824e998b11fc6604cc38716402c1c44cc1825230e265fc2131ebd32f62d28343241132ee091935c99730f4463a909c994b405487e49d78afa275a644c2a30be2410a642c23d0175320e058810299032e64074889c98ff169420f47018a8640e2113c5790b361c02051c0a3044d31f68d781e698f30a8c7e88c2b821e3e92572c44b086e110c572461580b21852310cc2b0c42337263ac4b5256612e2129c0c504a508c6108823098e703a409182ab1f22413c9ce4c71859a38d21f5c5790ada0fac8b185b498df120c9e14c6d87a241dc1f8803f06520bd49934c679ed6093a36fc2a90dbd317e10986e484571aac11586e498ab128c16a45578982155c873852898a3379438187090cca1a3c79b80d326b9312e1568fd6989314142964c438ae6088410f92d2988317a4a2f42c38586011261fc5150b0a3f1261ed10121f6033485d4c359f1e30ce3818c318cf61adc7ca4c2d9abe03da615c05d0c42369c0e38db49853005400c80b8984f17cc8874c178a7e469a60acc29185606f46134c1185560ad454b4c0f8142481a1ebc3f30aea0f541eb9472972b0a7c5b8c1b524452d262f48f9895770a8c34f4aa98b7643a251cc3e107be05d251ac57f043615da519c11d0839176e2d085e30bb527464de89d0922f14cc2978916942f2cbc299891893bb3c3429641e5836a0a7c0f249d78bde427a4e0d049008240aa4c3c1672409247e15588c382464502460d3c124fe417487a92be8f4f49247b292028d8714f49f6450b854220dc01e9400899f133c285858517121b0c33b46df835a0a02361c5890a16283416584ce8a17133c36f85810bca124c2ec44cf8b061b0c5c64345899e0d1428546df8b0a160c29f853d172d09f67618e9904fa37f2361c5830b0a2e5c2c48a130312161c5ba85810896110c5808b5906860f443269145019a28ca354c34322611a86152816505d91a6e00d8017016d19a605680af1025196e32d886f0156261a32dc0ad015e204232bd1850cae110c2248b488cb3110c769436b86d6349468381bd1a3d195e8c28b7b230a10f45a7464f96e211fc5c446318c6235240718c428c63037406b8c2c8c4f15b42ba82608c23)))) (q (q (q (ReplayFast.packedGroup 6 0x382c6b482a9131e252442b8829112651842d485dd10e211dc7bb498f900e01e40e985c312c32beca30844316a52526404860504563cdc3318fc704220a0c1548d69208a19ac31c8f57100e01e42e185bd020e2584a30894907461a5c22b8e2716c125860d68b070b42177423b8457071a407a4a4c8090c0a08ac79b86631f8e084414182a91ad23d5c03c85c30b7a518458b8ddf079a16849654807901208ac108860500f2074c15185bd100e2b0c4468b8701d23cdc331866b1eae3f1c31c82831c1635a408382a9142a2e7c2d485dd08ee115c1d18b32900f14bc404822b0c0a01e479b866d0dee48cc59a88090c0a08ac79b86631f8e14bc03c81d310c6201c0748b2a900f37dc822422b889201e414f8807147e08ac28c851b14ee018c53a4807900e112403c829f0b8651844a48a7484570a7c03c8449045612b62568a7492a345cc7d78fb68457201c1e88809053e01e422481d30c0a0a942e185c120ee0fc419184c704562a4c53d93391f19201e03c829f0892074c4a48a751be24d9c4034949853e12b2403c52f100e29d24a2c32f1abd250e5588a4490130a9403c829f101211244a54809901201e40e982a5054618142de844912b6266c0918c7301d23e4449d86330c7216a47ab8fc70d1a0b549ae82a91352177423b845508ae157c4a0c38d050e24de0d69028906b14fc2a6480980f20a942e18813088a10ec404880d28c220d2302c2a500f2181413f84490cd22622497c52f12c520d640a852f1015201e87f90488ec70e340d6901e8c0b02ac302465b855a2a32302c44900f202a42e19077015e21c2278c5c124ee43f4262934489b34f8416a448f8b521772229c47d186909fe2e18d56845714fc786852682730aac10985890ce21a2412880ed81a60b5203cc1d307f60a942e185bd0376127c403915f091e114c3b182ab0c0a02a483c883504fe08ac49b86650cf6492477c939d0272025432d84d918a2503c03c80ec89b30aac49b867b0cca492477c81390b12084c0708c39089e16241559311228230e41dd84f103e90c662e185bd096a12fc23b8e98845716f42e1848f015241e441a827f0b120aac10983191116276443c83cd07ce0f1425f812122820b543338689029e08ac26e84c109d2226218cc5bd0b86123c0549079015609fe15585c30b7a24bc13f88191342263c0748e01273a11dc33d84b90d12482a13fc589055624dc33d8ef9273a06b432d880d102210fc1e6880904fe130426c881509ce407c18c83968cb703a432d4835815241e470f460588a6201c3b182ab042616f42e1848f22be074c1528605106a08bc331866f1f8e4e7464093af01b64d8241ac9b5133e205c0748fcf0cfe1a0431c8709129238b48d9460588a6201c3b181d30b7a170c247915f054a20c441a8605202604844b084771d2124de2e185bd0d121c0c16a8e2d229918161558819134203a49ce867f0c721812497c589055645042d781210dde1bb425c867b1dfe11dc9ce914d103203a44d048358896201c22987631062074c152880918e625a2418c2ab0426434c11786650d12208e06d82d48ec716f42e1876307a2398c2488c748ec7201c22985bd0b860a7c152915f0546250c2478763106a074c41180bb106120d6542894f23ea3d84090866309723bfc98d4831a2be0a9414f87630b7a170c1518943091e0b3413c8d80904716241578e1d14da29cc10783cd1ec23f04331866b0bee1abc26084d907d247dc4294763853e201c2de85c3091e457c22982a5015241e44a882af0b1e207c3b185cd0e061c1438486650ce61a3c16a812120fa36bc4a247638b7a14d43b184771b6a44ea40fc94f14c620ea3b1c29f0b8616f425a82a5078a20d44a24453a2be250c40381d3054a0a7c40f8453015241e44ff4453900e0a944a1829f03a6457c40f892f138e16f42e1848f1392160c24884b90242208c22985cd0a6a517a229c1d3053e250c152880722be207c4df85bd0b86123c4e4892f1036271c2488453090a12e409084b50ec60b64344868b0cca1bc41198fdf029e13743fa84ed22aa13a478591fa8ec70a7c4e389c90ec61bdc7ef83c51562146428d89c500c61fd23b1c29f13920a94497881b0c7619b40848233053e1d8c1588765199d114e25c81211046114c8a748238e12208c7e444538972048429a84530d1236d416c44538c6a199435b8109045e157c22983a31371208e38187050cca1aac378822f04663f7c2af814f09ba1fd42769155061227141f48519137651844db481f8b7a170c2478831055a207c23b8937104636b44168a1101d23a6c6b44823855a24dc0549079104524de49c8803186a24fa411c823016227dc4fe80f91c1d208e41684431045207e2de85c3096a12e40908941015241e449b89f7105a208c21f83c5103d27de05889f7142703a49a74937815241e42e185bd096a24fc49b843f078a24ca4a0c2ad275e24e4401893f01d23e442c186331dfe3d5c7e385cd0506423c29a855f035a11641c6852a891f16842474831942620bc4a0883101d23cdc331866b1eae18e40818107024212e423b8457074627ca247c48f0bba043c86b4831815241e44184e0d8d7a1aec34087071c193a6e33f86810d761c2490984549d33048461c4e8f8922025a6a5cc2f01ba352a733c0e916ae02c44cf4a8d85aa3f847ef49d990f2) (ReplayFast.packedGroup 6 0x306406e86209b5f45742b691989b5b0aa43634da9889a0e5a6bac20f0b1e0abc90187030e0a48ac33286731fba09424dbc9b71b9d357e2f786089a8715d41204d2588e612d268ec47320f933be0a5852c919b293c29988cc999f14c44674c838a5e14c44634c818426084449d4c75824635ba639c31d1ea616ec84d4c67818a3c72628c5e9212930c62be933d07da33525a9c4cb027a13a259dc2cb00892c6e10886651faa494c3724b07823a442c1664afb8b72153a573c5b90b7e12d2549c5b90b820baa547c5f10a9d29de5c8847d173929ce01a805294c7015402d8cee94c315dc231c463060527fe5ce8b81084a2d924fbc0e925e1276614f829093ab11cc1fc49c99dfa0fda4e3d2d71aa926fe20284031d6926de20184051dbd0b466d28dd105a2371a1d9c3b31ba60ed46ea43b3876e0ecc6ec499b8aee0f7e1f083df003d263e2f2919b12cb043c25c496195ce32da4a4c4d5036614a24a2c4f50c91078e14f81b503c5224e07a83e1014d211e791932a903b2b7c58d830f1675059e0b3881d107920b62e18829a806192a40fc0f1092e0302404c3d908390ec61d891de900735d400646af96d610f45d2469587f63b8c2188b048c07016402a8d1c866b349434a83348aa7178c9f944d9836a4fd2247cee315ee111c5bd439f8802100c6e6423184620a0e59e827f8a662492118c5310c0508ae298852f20f5089e2de945e83a7170c2de8dfa80f3053c7ea402d844e08ac0168079112e05a4113822b005a01e4824889680f3089c1158ea7005b01e411581d3044e154c141829f005a29e42e1823104fe02a4357427f97163cdc335863902463e42118cb8b01d216f41f280b1277e0e7c331866b14323d5c7e386390b521362016c1d3044e08ac0168231065e2e42118c22b03a6089c402802d805a09fc1f280e9044e08ac03c829f14a614bc4a2402d850609fc05883e50aa604a411581d3044e0a7c2de8c830c6e18cc31c8f4d0d5a3d5c3468f6105aa0aa44018f7721aa11dc01689c7091e36e2016c02d0461200e9df8a7084ff154c11581d3044e0a0c14f827f16ae11ec53046c78b1611f42e7427f8aa608ac0e9822705061b1c13f8802900f2e44402c52f165d200e10880ab08f64b8c1558a1084ff1b1c2a9822b03a6089c141827f08f6111c57f427f8b82170c152827f0b5241dc81a831f016e4cf406689488d8f0a7c113822b0b861b1c2238a428d8f5184305ca7f0a5e294a300cc6705a911ee055847a8aa70cbc1158227054613c6566852f15490fa6065841e873303a46df93bf09464bdc33142d785ae4b644c4431381d2382a141c22705050b5e223843d12c90a0e13f822b054a16f40e980790546257c14f894f102e269c094899f01d20a0c4cf89a7062630c434486c70e060b5c25481fb077a154c29a853f073226d2189c2a9055a01144da4283854a0a8c03c84770b7a08ac0e9899f134e11f44da85a10bba0aa440b895f025242bc152829f129e205c074867b0d6e0a0c142855f035a11641c6902884ff08ac03c81d3054a089c13f89a7133e0c4c23b847d236226d2189c2a50456089c14f827f129e13c40e9899f01d20a8c4af8079134e04a4300894f12be0aa41568677136909fe151822b044e06ec13f8f1909e2074c56080e900f22b1c1898ad30a7a37e481c81ad071a41147ac906286270a8c1158227037609fc78c84f103a62b0407485a50b7a19dc15493db0cfe150c2ec903908ee0e34825427f83a60a7c113822b07d229c4278807914f204a4189827f0c162a14401866b0c721b240848f1f074e294a305c22704560a7c1f4831300f229e413f860b100708bc1068795899a350a305c6650d1243bc7b943e984fe01e411581d3044e13c415183e90252182c9d787948c1713c415181d300f208ac113827f07d211ee9db946a87d3182c5c5439f9ec23d8c705431384fe01e411581d3044e13c414f8802805b0f347bb869707d210e423d839f09c200b4189480383d216942de8f370cc619ac3328f571f8e18e434484d901d22e2c0948dfd0f2b2e6479b86650d1243bc16a44d9a7b635a48e182a9174a2e2c8f292ca84ff01e411581d3044e13c4152829f0b8602a405886af025209fc40f8e67269e13648778b6a8d5f41dc5af460b9e6e03a4331866b1f8e18e46b48f9125f250c2302c2ab0cf2382a278c22b03a616f427885b1111113c611580790b7a18142788f83112113c62de822b0c0a182c2d884f11d4e225a305c22b088e3ff442e46058b7a0a8c14f82a500f208ac302860b0d5e201440182ab025a0b543438eff275a4be440c46af8b7a0a8c14f80790456182c2e18605044e20ec4168211055610f49718d5710ed182e2d28f53112118162d8884c8457112c11545f7904214bc41542b393aa14bc4e6422b8892202411582110c0a01e40e982a30b8606ec4038829151e2af4423879528c203a455583cd0bee274c79b8dbf0cc619ac7ab8fc70c721abc34b84550506041c1f483b5056601fc30545f78546074c03c8abd0b86518455583cd0456202430284f1158a16141088f370cc617dc26091c49053201c03c822b03a6170c414889301d225824a4cda92881224e404860504563cdc33586af100e01e40e985c310ae2214a308871079a36ec1f44829901218141158f370cc63f1c7ab8807042201e42e185bd0506)) (q (ReplayFast.packedGroup 6 0x9b4105813105c53b2615f908b0be209b410594530c960b8c0858111021a483c9ca8627030a05140018469269643ec78683f10b5a195a74dc51917513a46086825c9c9b46844d1446d87a611c4616809d08d9031e0a980c698ff17bc6924c358afa0f4c2bb4c338afa3bf49a04ba1a60e2d6a581c03703cd2bfe31e91be90bf02d442f4ae995e610a457445098a12033c63f463d8c7a0fca57ec5bb0a9d2b6632683291cc5291602092c0947f112c57c4a2788522d9a4e5c43708922df249bc211029e3f62477c1890b4e0b7a473c09d01ed2316244924c90bf02cc00f485b9faa42a47f2485783124b1a423c29f25110f6e1ed91908fe3083c94e47a183de3efa3cfc535029e1e9a360c2b5275a11f40748c3280c341e473180a900c1192609c8eb884e709cc087931e827304e47b286d70d821e84324879f1b32211c3f8853111ce14bc49b47f1856a114c764479f889228fa324c7a102723d9436b86c10be21e7c3f88649108f2aeca3c46498be2211c15a858910ae11dc2e786490e05215e65c8eb4908f0ad461a848308ee14bc65c8ad68fe30ad43f884731b263b5a3f8ca2715fa4bc461a8af308ee32e23cfc79f14811e8609c86c110b23b9c2be84730a6244143f8479f88e615f42f885311e622312360c6d71eca04e43609127214e10ec76446c195fe291415090a70d82199432493dd0a5e11bc98e89628d830ad42c486ef0e063f7c2e6853526d608aa324c67b1f9e14bc0748ad88543110c57441038a6223ba030c10300c2041a139c2a104e504e645b894302723d9436b8649148a39343cf885702461124360479f90b22c0c094879e8c933d9445b8943148a393410984730bde127c2c487a1108e1b0409084b908ee19742e785150e061c1433d86730bf6093c2988648908f084c4238121097211dc06d8de4908f084c2c48a8d18724c447b686010a2a11dc29a80c3080605e442d884710a91e8623985ef10b21e7c09084b908ee045c61a8afd07a651123cfc6051d22289a36bc8b728ed0cee2f7833a82733d9442f806b116e250c5228aff02723a74853849f0d82049c2c484290a5e14c43d0879f15ae1b5c7e7867d0d0219ec33987090d124f44901914d05a607ac91f46d781ce03a489f8ad88d83084c2c482d5151a30e49888f6d0c0a180434485150776100c074867b090e17ec3608fcb1f7104e657f8589116e2ba4548842915e62e847e7867d0cfe1a0433d86f10ce618e438486890272272c9e89203229a0b4c08384f50a3a0eec36b91749743039c89f8a26948b3a6c520485f9eca162445b8a45161a2bb442f8a97174210a457c8f6b1c1619f4378867324664f4458781790b4a0b7a7b5c0e701d244fc5804f6593c214bc4ed4c11856a3bfc7e38c111ee93d8e06293ea982311dc608939c9eb303142418de49d2330e430284771823039c9f74ab188e64412513d21715f9278e29a8846939716bc7ef858913c5250e4a189cb12863044513494392860aac55889e2916f450c45b4e1d822e3d426e9cd230c5a15bc08b8292916f22dc5858e1d1d2124de55d8ad8916f374ca3c88b71ba614bc49b82a313ae3cee2248ada9ba73cec6e94e1d9c3a22da6e9c0451ba5393674e8a9091d723ac2998adc948707ec2a948b79d7222dc5218e0f0a6223a622488e89487366445bc93721d611cc2f1857d1e7622dc82c8e910a6210dc47248b79eb22bfc49b8f63152a25c45218123015622dc7264f639e7624dc875852f1da53d6649b84730bc618247ac4f5b9eb611627acd4791e7724dc8758ede9e6b14c44724aff90b214bc428414b82962b5245bc0e701d222dc57f4f27836a40fa78cc3cf233d3bae77e83f29dcf217442bc44910ad366658584491605334e19e8cd2916f0f4ca13469d8d3a22dc06e8d98866b114419a4edf96163b5e21b8af29da710dc56b4eb595fe10dc5774df394e6069a15ec2bd0536179c6f98fd29bf730a41224dd3960610bc5794937a28624dc6e98ae91d6a37ea766c4932361374e8a180451ba53b262978ada9d733fec58545d98a7e178c82681b50ae615ac79a81170bb1374e8de91431ba53ade29f8f249ba7374c49b8eb5a8f2122c759c1b515a9374e49b8dd3059240ba757c505209924de8a18937214e2ba270ec53f26d524de49b8e1d0a5e2b8421d8ada9d5b14fc2f1862d0bb215b408a8468926f122c49b4dd3961610a4579448b8a7e122c6e9862d0ada0454a134ea1824602ac8a34e9d8a5e2a1a74dc52f146d3a662b9821903724fc2748c53111d9399e2d090569bf746f4022c5a10bc614fc6fd80449c4f37ec6914e1d961610ec5814ceb8dde48ca0a6c18919d5052e0a68303029524de8a1893695ab40a434a93f0926f387456a8ad9146e37e45708add079a2b7c71389db0b46161426185e30a7e14c447091210bb20aa423b893704221a844b149378da61ae433e838d126e0a02713c5850986084c8ac4e1d8a5e387203dc53f0bc601ec293811d0ad6348a70ec53311d6383e10385529c07168c8908dfb823a17626fcd4491e7a1c026fbceef1dd611447014dd9823a4fba1fbc323222e0fda037c06f219600dc1fb403980de432c01c84ec95d72bac9868b0a9bab14142bb4dd3891642b234ac4d3072d123e34a848e9b9f14fc8454dc78afa4ec26dfc46f20d936ee23890909b73317406e8d9c9b6b) (ReplayFast.packedGroup 6 0x11446594ca99bea037c06c8d4c994f32a41bc836d06e6329a1edd16f22e23b12010d1e307b6007a008c01100423632654cca906de0d9c65a4ca999520dd477648e391c61104484513d8be25012898d3d9189944ae2ba83d510be091284dd09b05ee3802670c40319c12dee5938b4509062cba247cb7b091d380610d8e0096f73b8c5bd4d439a860fd288fc0dd1b613b2e76a8ecb074a34a288dcae10a6623b288bc5050a510cae01f832aa227397468581c31ce9442e00d80170171409e81382469d8b45bc8b54de9886a2442666cb811722120c5d54c95a17e014c05a824686a733341a98de919292dee223843516f5380642f8240991f225c53f8a1f1c022e421a9cec506a6323a78dc23f048200f478d50ada15a091a82ed05d1962442287ad0f5155944162258b0ca1eb10a455b50ef916e25ca6d5cd691b563cda044c023075e02227d7cfaf24053ad61e7925695d33ad457450e98bde38b2870c5890b5e1bb433782130556094406d9140a1af05842754d5f88de357a869c12511b1252e4a589a8a19b15bc7ec833f0435204e0918812a18f50cc43e50bb854a275a6c9d0bb0246485456142ff86960bfc1f84345898a0d1209cc5ad027135b62378d9283e704f40f942db87da0b6a68dc5e31ad92c3645b8b0c94c7015c53142e98b1a0ba2636c01b1a3510362cd8c6c83ef08542064089811207da1d8c1ef076141d62de9074a1772124096888c902704b440950b98afa11cc85bc5ef20b142b601f90269513110c54450ab807e0cb2854c8a31d85415e82b909ca14f0c3c1868a46a13f16b412b85310841426e0b5803f048d424642f92fd048d41f625f8656a0af0c7c18b885f20ab3bf48cc420582d208140d5505188924c22827c4371625412e109828696f311245bc50438b0e1624502502f87aa4272268c56d09a23bf2814c34f25bd40960f58fb2a0470b34099811e8a1b143c28694432649400e28a87ea8937126c801501586fe4a7a459c207054a22cc0a34cad897a0692459cef702ca32b2112c22507ba032c07780a68fd71fac4595013833a0e2a5d0d2471741281e2c28a0696f3110c4fc464f8c9e11f45bc46598cb2145412b500188862d9a7fdc44316d1224e11288929fef082c1794ff5863e0c5c10d4ff18b4a508a7f1c3d1264d3f8655382ab14a93f662ba93269fa704c468e4dfb843237ea7e6c47718711fb629887ec8d5316943544a078b0e16245034fc98af617bc105829b0d6a3c4c15d82e6903b0c2c40e4fb988da424a18dc31b0432217a7dbc36119393ebe6db93169eef3ddc48e4fa58b06173275ac433087e2d2a754c5ef09713a3e97e82f08597178c165418b9c06062a6b8c11105c532b66b881a48b4f0e5c80f450987ba348216ed27f02de007a16dc0a127190a8616d82dc83170a84a0b82a1031614248db88c118861f84824819b031e0324656825d022a02ec053450985420cbc15085a7273e062c23985ef0af649fc584939b1d523bf4658801f1d1e1424824814f20da0a9c06482c501de029c7d280a9274e153c29a852528ae3ad47d7843715f13ebe28c93889d6b112c2d6889f04663ad43318eff254a3eae472853315ad3e969348ed7854e275a747c57b098a4d0244fc89f0a66258a284d39f07a241e43268d210a1202da652c3d11d1d169e2d682a1194a2b9406785a696130afc76b45a78b522c220c5cfa503160a84460801324fe3bf418e8fab1e22169c1fa4fab9f4a062c1508c431182006c950831d002649fc77e90670ad613b49d48a331f553e962d68fa50cad3eae2769103033e139c27691030ad64e8a7d2c18b054223046aac01b002649fc2bd84c71aa9235654c853311a93e8e7d18b17085e2c4a7d1c43b08522c824a5c94b055a256a76fcc331589099682e84e6800b080400282650cbd229611689770a66229252bca57085e296a0c5c18b054249fc2d6806b1dc64e7c9cd8efd1a42007a754d27f04d608540b68f1109d2090c264885f27752c2617c8345083e139c17a8b089a4316a49d54c338246212a4ccc99915c52c26273902309d114260ba85088b4f026c05b803d0a1313b4274832320b90d16264893083170a842d390fd22aa13140208345031632941504345854243f48aa8041098a15ec1a2418ba73e4a8c0c58c32868b0d149cf83d126810d1619382f91a4214241a242cb8b460b2c24985dc85433e8c75482a111de16b47ce8fa51dbe14645844fa587a2193483c8e63287a0ca405b82fb19bd2c26584843316fd3e8e28d851505423aa44778f6b1f3b11cc8404f99924e14cc59f4f91886e110c5a547fd90ca14cc3fe42a19f223aa4150926308863e5e483853316313e5646d853315412d36221843716993e4675482a124c608aa150cf911f2a14641504f9591de3e44584843f16c53e4628d88ef0a2a3dae2978ade9d930f2c9eb4ea99d52380e2f1853f1c053aa675484491d922b0c7b58133261222340918b331f22268c13586a1123a017c0368cf89f2322340918b9f01564ebc53a821d111a02ac59983d1012e11dc24b8b871cc2039c837853312393e36067908c9efb081c8c44f7b8a66236a7bbc5331665289e5138b829edb14cc5914f6b84ae3aa628a88ef08923aa27b2c52f16493cc60fd91b693b306d415489d89dcf11bc2e24ec99d920ae614d82b925fd3b2615f8ec91daf))) (q (q (ReplayFast.packedGroup 6 0xa4240ec31710bd12ae06c8dd087d73e7c81c43d78c42035460c434b995244c461b431b90be3a3a11ac54907d60e120b6c531122503de07880a6804303dc010816d09d215cc1214021846a008210cd3fb07c500861a5821914e6008419292c302da0c6a010c02101ee170c1eb434b86963c4411ac021054a0a742e18273210208d21f5c337069e0074180934a86973c44379834b043209cc010829d054a192445182cd19963aec1edc12b1692146440e434b81ee00842e183f881ef008411e9049004203dc15285bd07b60864139829d059a170c84088a3069618641be8555032e3b0c09992db04be3b7c71a434b804208641ed823d034e0c6c0d58ef702920d2c1c4800320c90f6e3798021043208f407b803f07b649fc029831a87b703dc01f805301ee008414e8649047a086418d81ab1be6007477b814906923cbc1a5c5490a5103de01085c30696420401080f7185208f410c93c706350d2e010823d04e60a7415284ed046b0b344518ec3114608d207bc021047a13b410c829d0b8602d407b908107d6398c3248053063600741a583da81ef008414e82730b8640d407b4219804208640108d43054a0a7461484aa84330a9414e853d025e12ac9be90c30432090a6a1c0210b7a170c14e82a51a863fc4266853d025e38c40a2850c9a87008414e82a51fb1341e078846887d716f41f5909c99df33bc15a82af145133be4dc82ad1399331e1ef8468867f0cfc20d4ca3a0261552516c4f509e63a22505ca7b15920aac50d49bd937a282a4e8c58f0b9a331c38249bd93a20ad44de8a2c991f449c83f913696232c3c58885151619193e32791449693146428d8b6294db063c2a749cf9946234210dd28b04363bb41ad8ee893770f6c46848f19f2e23ae297853111e12346a3c88ea84370d9c1aa8ef0825704ac10d8b6490533f64207c53d24bd0f8e269934a868f15fc773430d94da273c15682af1375091e2b5934a848320f452a805f11a1086e185830f167904ae186830f16390086010812b0436091c10b90a11e5605ac94d910b017205b42f783c5048238c47fc9028848f008410d85b724c6091c0b6934c848f04ac010821b078a17bc2bf906d1c62155423782410b56091c0ce8cc2848f15fc123823f22160f8c2b98828848309040b5815d078a17bc6a68555065a404a120c3c5215a103c813421b8de6090410b812b04364a6c0b2827326fe3e6c236802102da04cc1a382370cae106c1be837f046219647658de08b6b14c449643478a7a08dc0ce90150aa109062da821b02ca09cc166802102da04ac0b588a3068e3b0c32b84210cb2433412080b9013a408c24b84770a62323a11ac22b046916d610d816502ba12ae0dc812e86a704940918ac6868f3c6c68390cd01a1086e0958021047e37ec856821b204d08d616681331691086e02885730ade06ac0d3818d04364b9c32b421b868648b42a483848257008410d815d02d604ac77e90568257086c0b5815d004215fc3798347033a08d412080b3025611b442f8efd062e0fc42dd8afd0aaa4dfc1bf841b095504ae010821b04e605740b586f3068e067411a824106a6086c010815d02d61bcc1a3819d046a090405990911fe2059413982cd0de605b418b833f070604ac2da4b499b2638d2515ce9f1d6206fc69745b5859a04cc2da8a2b1c6a036c6e44a2b90a6400c37e45b5859a42a211ac575046a350c1f9838123b50d1e1a382410afe217c77e831722923f0c1c344ab8a0a14f4515435381660344166813310be0c5c93e849d11ce047a1a3c2351fea350a10dc21b040e48da10dc23f043215d401090571e5609cc010823f0aea15cc2b78219048e02d42bf90cd01ee426c67740f7a84249f44738b48804337d401040959652279c1578a9a80431bcc0108217253611b48a7910b26fe02545724021a79603dc01082410ade086c195c5eb0b69086e0108247048205ac10d815d229e35345724021a29e00840b690ad09d900868a7910b06561bcc07b857f22a63c4c01040958afe0252010d1530c92453c88580f70afe0d4c01084ab15ca0256a0a8f2308364c648f18348804317bc2bf809507b60d24010834686a7453c6148f1b046a0d4a8a9cca70c91453e07b84730afe41b207bc0f71bea4f2a07bc6f301ee01aa7ecc12f099a0adc29e93829d7b0d241ed4d4d8036134c05c8241253615bc9a582fd1fb103de6fa80f6992b3b0c616cebd06ba3afa07bcc2d0de603da616c273042e11b4099823681ef03dc0ae816b1c0205b432484d3037214b46a683c72136328a2d9c01b08e20e54616446d8226046414940f7847e15bc07b85b300d50d4e0dc812f063706340d340f7847e091c07b831b09d903de11f8247013e3cac10c885f08da03dc139835328422d2624e902286a715fc11f85750ae615bc7958cef1e7a2d24324823f043215fc2ba85730ade3cac677909b192a0f1c1a9446d872a11b2647cc8f16c9452e0728e40a09f110c8274e919d220b8a8a4c317067e0e1a1dfc3bf1671451e2978b38968314cc5a04dcb9932390406c8dca8c9f193c5cb8479170945163278ba29f870d041808a2a9d8b10dc2248b209beb42fc0298031048d36367318fc315b120a61cb8cee8a0717c441440218afe06ac01e823502ba008428181a89a9b04bc3da40958a9612fa003c095000d32d617a8f2c9967) (ReplayFast.packedGroup 6 0x1afc31447db844a052c83980b9013602847958c2903723e6c17685c303161f6c1b585290c164e521b5c54906d624023edc22505da170c0a5907301720cf404d87db023a09723edc225029641cc176910b069e42ac2de85ad15ca1afe1c281970aa919e62a481aa8c5340c42d691bc8c17045408e84688b6b007c1ca8c48889f14fc121c5e31c4d08fe29887f2844b089404c860b013214fc0a5857f1e563a64121823f0b8616d405a80b3222e14142938629089d16d661485b50c53126475645b5868216d42b583e3089e4fc2305c5e30a7e4304302d3f10ad6389a2dac341048f0e5c12344f1a7fe3e1a253c013014203346908c3d090f047484640c1825a030211cca57085210ec533414b84d6052c112823904d602642bf853f068215ac9f88527089f06e400e8396847309ac04c85e30d3e08e4849425188e2369a0a5c26b013216b42bf822504a2195c29f85a11a36052a1a0c53f0295094613580990a7e16b4792925f15c9089614e80990592374a0d7c19b0aa5051e224891c8183048c3fd4099a82e03041398099044a051c01082752176498c314830c818309cc11288a30133051c112802104ea129c04c81af2176498c060932d16d5030693186490c160944060844113f903060608ea684a3287c0608896835f02640108275035e2eac01082750b6906be0108275013206bc50f8531117d06be2538021044a02640a3827504a203043ff8531112d0306109858f093e048c16a860518724c4430086890d16039c0748477077607e433d86730bf632fc09d84870d7e3eec0d7853117222e0423780c084a3333c53f4099828e089401082750132498c115c44b0c9102660a384a7044a20a404c822b1442288c4178e29246508ae1158251068214c440043418246247c3028515086e039c0748b85227e2e5a128d1051f3a4002115ca83150220f428a88c2813308940a388292562129c010827509e20264128822b02461fb2115ca8d2622146c1154251943a20ac0918a8d262214641154099804209d41128147094e20a427892b1093e084c1a08437273a09443fe86792466145426186ef21ba197462f844f07760264a0746798896110c3248f9d10e909460918251262113c627889c3103627140918515151913c62f784f10cf2048c29788328cf32a3461c84370886145423b8a5f197229aa278c8390246094491544a7828e0894010827504e6129c27890bb24c62abc314c4410c9113c62538273004209d461b44a784e6051c25390bb24c62a22253c021044a051c13a844b088619247ce88f08683160c34087090b9a0946225822b8a6a497c3244147804209d41398225028e1bf42248392828f08ac0a381ad0376008413a8273044a13c41288ba514f228643ed8ac70fba163c77c8c7b0cfa1a0433d86730e121a249e88f7524060b540fc83bb1f7d0946278822b028e06b413982250682129c53d8a1b0b120942253c2730042089413a822b028e06b427883410b0618a421b844b0c9209445bc84a71405094677c82130cfa19ec339868910460942314c22b044a008413a84370896299c47b864886832b0c5648a2f13a6160c21b82130bf62ad433e86810de219cc384923304a2093c7c785cd0682030c0bc847713c513c60108275044a11241158147035a09cc27886790c1618a422384310c92282447bc353116518a62c786291df119e65428a25025a19e477c46298d0219ec384868918aa173a253cff111650e4e50583930c510d4e29e84cd25990d2e297833f8a6223da115c02104ea09cc112823111460b34036833f0a5e14c41158da1118e438445a434188922b1219fc1331b2633ec224891d111a017c599431ba50e3ee2178c353195204b444842259692505c2538217053a008413a82910a460d2c4eb822505e20c6c46885310a5e111447b431b88963662178c02104ea08c2112c29d042e0a440db8341004209d42bf833f05e205ac0cf8efd0aee16ac8a4822506350d2e0108275046235340108d4305e2066c8db8273033e0a7410b846d0696350c1788d4d0042066c8db82569a873534010910b1a8646dc1e281a121560e2a48bc9171659353601082750462112c468461188362b92253d417094e008413a925f1a9a08ec0ae816b03362bf47758610869704cc115834a9a9b129c1788d4d067f0d04010829d042e11b413a833e9b4314bc29888d29a9b129c92f8d43804209d4308d09f0461129ea0b80210c220d0414e84a70bde275c2a7832503360bc48858349137518460cf93c705e1129e010829d042e11b413a8d43047605740b5819b15fa129c03589c91e1a1842253c16b11264bf428284a69a870a741788d4321f202d488b8505036e149c42f82fd078e3cbc4684d43804209d40354ccb8a0a30d2654c35310990d0601082b70a7a32a41a08cca986f30dc5664341842e0a740cd819115fa143c1a0839726fe48d497e4ccb8a7a32a4010812f036e0bc4665881d10be0d042878199070d332e29e8ca924be008426692cd04ea195a654c02104ea0a742bf853d056e13349b9819515fa41b409781b7032201ac178829d21f202d4895936907e11bfe9ae93110d1214d433d86ff27e930de29888dc9693085c5ca433f842e0a742bf80b3016a14149bf8291036e3bf442f8577067e16aa489c91301ca036c622491398c203746d04291a872)) (q (ReplayFast.packedGroup 6 0x2922189c955126a202c4a3831312f1231e4c189f3154e21ac52a8589041e0aac8a086e301f23f0219fc0c70bde14bc6778f010a6a517c7ef86f70d1e1bbc33d86650042295c29888d30fe6051e6d588c6818f031c824833f028e11245994a5d8c6a049405590c90211051e52e80c720920cfc2998146867f0cfc52ecc79137709b4a0389ba867f112429780c7067d2896010940712fd23161368c788f6b14cc45e46a382a6017c68241b1a06e1ed446240c7841617cc3518a25106e297413680c70cf211cc2d4864d20ee0f4479c869b083a04740d840c7944a09b40c58837209202ec06391151b15031e512883714ba09b40c58a5f017639ac0638d8a94bf289452e883714ad297613685f3057e514a52bc531147f14bc4504a25a09208ae10591b70b5a289415d822a944b082c8db85ad144a0a6c1154a2f8a7a4daa512c5f302620b9a50ec3f30c7a511c1f84a0b8b5a2c4428d8e9a8b670f4c2d9450980361422504c5c320e9141e2838c728a1b4cac28649e387a228ca4e7c02119f923f60109008851f0a3c6ec482d8b7620b2046c08d11f927261678c32938b387492149bba8563bdc48fc20b195a474a480c47119a6424a0fbc1b527ee0f8c0fb80171b7623dc2b9862491ef0e5c1c748c3889229d2459c229222a3e2c2218a5c914715f4558486d841246da41ec53111fd20be1e28e30905322ac299897c9033206402f8982903b48644d7481b802e440a400c44311e11ffe48b853126091fee592842f16691fb621b8a3e8fd74534716935c8fb7168c69143038606149a354c1890d511b9e1368c888cf34cbc29986788d430f4483b863d0d411afe83c864d07a21a8634d8d21016d1a5624a8f508cf3112c769460b939a24d44dc91fd13e5169e33292808a8302c486c93dc8a0b14fc9fa44ff85524072278c0ab1141129e4de894306661faa1f1d3f7007607921ecc1b7051a51d21c2c44b08862bb21b5c86b0a662002196c5f31dcd0ca6297853111690c1e45e853313d90c06237846885db2c7402f890884c7098c48642c58a5e23ca14ecb37087a2c7213ac5890426359a139c27310da0f3c437409981322cda139c3cd079621ea135c05f164d098e2988f6c84b72e7444b8129159902d621b890c813310945934021804202d410b809904d6507211ecb5f06222cda04cc25b013102d611e80b50041096e97c802084b33fb4664423d804209ac04c82730cee178c2a08b06844b167c266910d14c21c02059ca7303490086112823d00423e14112823d00421a84059412b82562baa122c6e7175508f6112823d02ba428211ecf15016508d62d382f7203d0896112826b1165089613a80b38166505c1184219802a063210acb65087a2e720b5c5290d2a14aa0b2c01f181e026c20e40b381660a940b2816b040e31f20fbd3f7006e07920b5c0b30d4202641528165048a05762b7844e8297351c6b18c5d01aa3672059d417016502e64018d728167052c05980b5a5f223bc01040b3816a05ac0ae8225029607dc10a80b91dfa02cc14e929b13ae489c771815d10be134c2bf881d043206a41f885bb15fa1554292837f060d08660ce82350b76328c1c38549043108d62a5902d070a086619b8526816702d40ae816b017208940a581f7042a02cc1b58259047a275c77140b3844a052c05a81f7042a02cc8db90510a5e3b12059c0b90296089405a81f7042a05ac0ae819d21860f640599117103a08d205cc14b044a02d40fb82150b5a2b940a58225016a07dc10a80b9253616b4196815d033a08648558ff927f6134c2938549198508660ce83870716440c19b83010a92149a10ac16b02ba08542bf85a9138e098c26980cd25f902e605a815d02d602e42d683e315ca06741c382ed220507de05a816b02ba08940c58215029609cc2bf819303ee3bf410c829d13ae380409984d30aee096c6e54219816a07dc112814b0316086212ccf870b86272210cc1450326063c0b5815d058a09642e1823d13920ca4a1e821884b33e1c4eb8258858b3bf48db84f104b309cc0998efd0afe02cc62482591b9507de05a818f044a05ac0ae8215029616b42bf81f7053a4a6c1f189c70a0a027416243e395ca0cb68db865683ef02d40fb823d0afe05ac112821502ba0cb44e384d30ae2052c10a92fd019a029c08a908c83ef15fc05a816b044a08540ae832d138e134c0a58f87042a129c0fb432d816a05740b580b903260cb41c389ba87b33bf4278436b865250f49b483e2858b0b14149432d869e0bb619b83e281733fe410c832c816b08940a59073042a02e417680b50166141488442ed844a02e42d482ed042a052c79590731852442c0dc83d906d613fc3058571185206e47c6811d000643ea305c3970a5513fe66f8ce726950f6610a8fe886d7170c1ec860b1f1902e6112814b20e602e405a821505da170c1b5801d030a3fa42b683f106524204828844906950dae112814b20e602e405980b50a0a0bb42e18f2b1dfa007c908934a848f0c847cc40b9844a0bb42e1814b1e5641cc614910b037242ac05c8031034e091c33c85290a560e5c2b8860b272a044c08d8468848f16f41a786bf139d02e60a5822520e63cac10a8c290372442c7cd82ed031615fc05c87db048e0e5c1b5852a848f026c8858c2909fe091c1314629872e4d2a27fd10b2156170c2de906509fe) (ReplayFast.packedGroup 6 0x8942998321005a36fc0ea82b1008a40020eac1d527ee15cc00b88f68643110c4834273a092051c12b8321044a08fe8248147047e09cc0f2848511660b2c8004485929a0b2c091865b135d0ec60998d931ac90c8605d9049028e445406385ad04f2362a158c5c70fea0b346c04273a092200211fc44310e5089682480c7028e08942248ac2844b02fc2be8473044a00b48364225818e41240a38f7a817f031c8248147155a02fc21f85331522498c46d41478042051a0d8c129053e160c7ef8a8d23ba1bbc15481fb0c6a44b40f380e72441051e0d88147044a14c413980c70a5e062c82481f7156a08fc2788da0844b07dc52b4147828e031c29782b1036209cc1d882250642121423884db0b461afc37d85a31bf2348c56a82a9035a407433e867b0de21a249198f6916691bee5268df91a462944154923c8d7f28a454e8df91a4603a455182a927b63d5491944db954e295459c847b166112161398e03018e14bc0d8857d090a295459c812909b62cc421793b91aae2ca226dc52f14aa06c4139818b09b6161c93c8b2906a650ea26dc21124e63f02242ca9f154e45440168a78864311244314225854e0c842d182248763031c29782b104e62554405898312f6178c29f812922420aa416a868b0de24be4919897e828f14c415881b10a5e09cc0c580c71fbe1bec37786ed0dea1bdc332867b1dfe1b243478147090a136c2e18471076236ac54e80e9040e4f3c82243b18b0628a43bd877d149a292c09491dd0d323c7c22283b089b7062c7ef86f70d1e1bbc35b867b0cca1afc26d8dab1f162a7c54e80a927be41dc54d46bf8316136c9398f8a89b7062c7ef86ef0c6a160c5148a4d025247740fd84db0c1b10bc52444db805a079c02e80ab021112163a6895485630ac40d8852f04e6412424281f7156912161398a8308e615f40c580c7090a18342d786ef0dda199426d82cb14a9136e26d8f368c1b161c83682cb005a2ca2242c2a71b8e20f2158c1b10a5e09cc0c580c70a621214419821d03ee295c6d082b102423474470843311e61e5435f42b19fbe1bdc34786ed1dfe1bbc3328635151a0b641588adf08e641dc849919907f223cc56388f489e33f7c37b868f0dde199431a84f1024608cc0848a8d05b20554040806505621832419c52f03621214139818b1fbe1bdc34786ed1dfe1bbc33d866508e615f40638147106617bc836802d0fd629242199263146d2b7e054823302120554040917e958f15c478692a50a6a149a419cfdf0dde1994376858312aa28a47c584db9faa02a426d93d707924662242c53104e6062c06386fb03ee08fa0d8c021090a06c429782731c06377a242c1b10a5e09cc0c580c72092160c7ef86ef0a62199435584851fbe1bdc34786ef0cf6199437d88330e9a36ac6f8474d92f637f44a341e5843a07520d8c52f04e641240d8874c83ab079482381d523112ad632882468e9b14c43a69263156a10fc1658b1e956b22dc5714a838596260a3a6c24711e210a429f8f2511e506c62978273031641242c18fdf0a621bbc33286ab0362121610e874d090921068238f8923111d363a68f7d11e21386058823309c248ba3a6cf7d14ad121606388410fe6411c8c482a903f617f20d8c27303163f7c37b868f0dde19ec33285310a5e031c37d8147106606c47ef86ef0d5619942989263090a251c5238a83246112167ef86f70d1e1bb477f86ef0cf61994156865b1b5645347f28f01024e1d3c3a68979090a3ec20d8c27303163f7c37b868f0dde199433d852f018e051c931943b0362413a541d0a7146d20ce54c8955240228a20a3c5311b42051c45046fb9fbe1bdc34786ef0cca2104419880b1fca4d748fe8fd501161bea42bc4cd268108962f182248937133442b42258afa1a7c1a0415d8bc6008449a815d137208941088c3f13dd114e0d6934284e709cc29784530a2a146c5418ab10a7e178c97c849b0ff52ac659c8b4315c60d4c2178b289507146c28a80c7004216b45338a831512083c298907b040e273c0bc8f4b155f19c433284dd24912a264bd897f12c610bc1a989769507146c28a8a9f15462a1c1a98a79885e2a6a533c9eb13de276c1a9842f13cd114e139852f004214c42298a8314ce29e42c485af0dee1a3c298855303f6081c16c834b02521fca533ca671bbd2a0e06388d31c1e2a9a229c0c7004209cc29785db14f216242d786ed0cde459c22982af26c229ee069914088a7031c4208da1153e10ec7be8a99145233bc6088453153929e6063853113d6273441088b50252081c7be89b90cb6154c4f945db92aa24d44bd880b0252450415482af130614fc2ed8a6b885e25da533c0c7118e07dc41e4a61904202c44f24a5fa4fa25e2139c0c7209209cc28a851b0a5e23ec503840f25f22b8a503cb43067e2b7a47dc51b0a2a17bc01088fb081e04bc8728139150e276c4b181b503f6499c83d48fb80422a8c4bf89ef15be498c92f907b0a6a054c3d3433f8a7e497a139c0c704e63df4297833f11f64be441e48fb804214c41948a57064223ec107853f09163c9468b88f5079e23ca19fc0211b4214c41948a5725221fca139c0c700420cfc29788c70a7e122c792925f1bf2412409c8a070042031c2d786ef0dda199433d831314be3f5479b84db01524f5c1e4919904e64efc2198b1294bf26e45288a4b1e32))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19943448aa3166a219c3fd8f69008a0abc558415d818e053c7d680c7029e14c44f58821139a22d421d89e50afa08fc4f7812f0d8606b40ae89b923fa231a11fcc3f2466083410886f71e4e26e2112c1d50a5e089428a940708922cd2112c1e5044a08ae2c487f1018d08960ea81e50a5e031c4f59407029e27bc2c2843b1f8a48cc4f28329041a08443768abb13723bfc4f48eb3208e36b44f941d58a5e031c112822b0a36145447d81d5140d0896297822503ca031c0a78fad065208fc4f7812f1d9a1b0c0d6860a847f031c0a78c3f2466084437789b90cca0a7c11989d714c10896a0381e50a5e031c0a78fad018e053c4f783292466228c3778a610a250796297822503ca145428d8a8883cb089429781e50bb5089629782250a2a146c4bf840f12c5089629781e5018e075449a85890b5e1bbc36680c7029e25fc2618a5709c6498c18485ef0dde19ec4b1830f12ea463c23990590626113452f41e58a5e0794224897a83cb14bc063814f144a145491984c314ae228c4ba86ef0d9a138c1878dff12c507562f790e5105e0adc29e84cd031e4dca0e9c03d201e02da0d8c1b52475051e1c690f6818f008482480b5028e074c59981e5016a41240a3897d03622cfc0ea81d31666031c550843b1632094459685a30afa25f443282b103ee11ec52741b183aa062c0639049028e02d4550886503a62ccc0948fdf0cb61bbc527821d0362297447c41d5816a41240a380c7154221940e98b3313da075459f804503cb10bc59141d588762c649308cc1015211f48498b2c83a7008405a9049028e25f40e980b52092051c59f8eb7086e2c8a0e9c0c72092051c05a8aa110ca07544f6818b1fbe1bbc1178635149e074c59184291632079447c80ab219204240908d1d08662b720e9d04903aa27b40c58fdf045e293c10e86f70d1e1bbc33281d30466089442088f8844b072409182d883ab075415780a90162074c58c8b2321262cb424192f101f230e20eacf610cc6199477f86890bde3eba0e9c0a9016241e458c40bf8ae20c0a05ac021017e14cc0ea80b503a608940a39049156a07dc5d04225a092031c0a3818b043a08fc7ef86f70d1e21040a3904904e9074e824814703aa02fc05a80c7031608fc13981d322520c645d082251c06161c2d786ef0cca3cdc05486b7173e4f7c8498b928633051c8248e031705074e0a3904903a509ce7ef86ed1dfe09cc0e9822f044909ce446887f189620e211fc3a3156d02d605f823f03aa14cc0a3904903ca02d211fd049028e02fc11f827303aa062c0a3904906320c6c16589af170608442c38fc10b5e02a43779093233219ec35b8b93079215c40748459050e0e340d6852c86370b2c44c4319828e41241658a2684e70b2c540423f8b0602fc0c585af0dee1a3c3768eff03aa14cc139823f08e60c642f787ea863341240a38a6908663e74520423f817e062c0ea8533047e09ce0c58147018e41244248ab711b6257416581e5159e28c410885871f8216bc21480a90dde2ab435b909323322afc1e48c6e817f00840ea80bf04e509d648e842f121909ce824814720a1089e77f866f05d1089653a842f14d1074e4ca842f134504e6502842f142902fe1129049028e02fc0ea8533027207dc48689d703a610cc468413984e604e482480c71dae275c70781d3141614f4113413984e641240638ed7028e04e413a422f8dde1bdc332867b0d1e36aa09cc9d70bde0c641e281390a3210cc1178b7e84eb28144eb843303a62782139d049028e410c13985af0dde19ec35b82750762031c8248147208616bc377867b0cca3b5c22a82ab1df2382c8a081ad024203e468e881d06362b5222ac473129a2a0453492190a7e10cc0548949161a415418f83f8876324f45028a211386122c1088a0f079e03a44a0845884eb11cc82487f5151a43a432e4273a092051c40a882b0ffa09cc0fb916910720aac53d8274844b41240a381d5174241240a381d50a6608949318ae8844b051c82488f10852243205fc0c7209207540a390430a66212455b82b311b602fc0fb80210a66236c11283a3885e2b0a112c9d70bde08940e981390a322b2c117c20721c908964ae8a310b5e45a437780a90d6e466484983c9157e03a422a86e308ee0aa4316885283ab008411284890762075429984db167608ba158c5c7156a0d02117c22503aa12248248147076214cc26d82b1045e0e8c2248b9e874707dc0c5814720923f7c37786f70cca19ec3478dab118508be0c58533123a091c0948fdf0cb62a3437786f5119a0aa431a86650d6e1b2410e80ab238608bc08480e70abe0e8c1d3829321ee12a42e19377122d0ac60c5814720921ff401681f716760ac226dc4db008a051c063904909e207dc42986bf1d422a0235fd291028e41242248a1489e3247412388bd24c23304054847d2126245a26dc147209211244464489876241240a388b0890b122448043b183aa41240638147044a14cc1d884850b5215f44eb802d054e08747ce8d8c890b41e40548147209212147b086631dfe43ac2f789d7197200b423b91b3124d121619088bc876322ac190c02d13ad0ac641c8899055a160c8fe8de70bf909ce0a390490ffa17bc103926321ca216428c889483ab051c82480c70b5a445405d8273031609e41d89049028e031c88a80bb0b5a09cc0c58279179e) (ReplayFast.packedGroup 6 0x3c414884e900824adc29a86b5019218b48e293ef08ee0c741e9814f00de07040ed85d10e061c24332868f02823c0484980a9046609e4616889e828319940a092fb12bd050633282d5031e3f540a089a683b707a414c81db1a1a34b4695835d09ee2c3a0edc1db0482194c1088ced06d50a666978a2b1dca0e9c47f41e995a2213c569927b152e146469741c192860e4c22286fc8277028c04485510a4213a431690110d6a0c14292855509ce14f402080c90bd24adc148829904f209f411c81e91d463a4c73c8ebf027607041d0429989d2139c02085550bd216ec51c8a3502ea207c2d54291814602242a8852109d2139c02083050af64de42aa85e901921dec24740f1814602242a883050a4203c416e84e88113082c044418f919e14cc5294089840e41240448461031e430c2bd8021054e40b49fa418fa09202242308117060a48d416e41418252465207bc56b0ae64e649ca4089898e13a42638305011216f42e180f7031d0226051857b028240b4554808884fb2de44fe843d143107a615a829103d108e615886ae83b720644574089814605042a383051c621a7c84b80c901ee139c02092ad03ba18b48e282dd033a066c0ed939701121044661924f08c502266468ec11a4e022475f41db8196330a0a0c3050281063e23483e105b90506263902b0a52010495690c281ef082c232845d2092028c82d854d0a42076c29284e705ee010401082a704460a62064c0a30bde153429084e709d23c3402080c908de119408584ba81931234180815f07bd028e263902b20920f6478682f701460f14a3793ef01e20b72051d02b2092010417b8f0d07b2131c2bd849720ce028c9bc81410b3a49fc9fd80c9067a02742dd85c327ca1bac9fa85490db648ec07b818b04fa08e207bc4890a66026604c8b1c819315b462180c901ed05068159049008215ec17b84c726f2419c7bf86568147131c824902b1e1a0bdc020818f02821fd481590490082131c0514141947228d2051c1410446028a0a0c57b02be266a051c14101451fd624b902b031e3dfc1ec8f0d1012131c3bdd0670cad1bae292830da186153a0c7c497098e419c81590491e1a0f6431684d70ada063c0af837b22fa15b41c083511e1a4fec81e80f108d24f94375810d019616ac2d6830d0a924dc2186c09b0b8616ec173877b061a10ac4de477b8ef63924630807d19f51bae20d93a10b561b6c379418f831e04f40c693fb21ca16ec6834497a092057c263902b1e1a51bc1e983d927de11c457f4463861a0e4c375843b26d90f668158f0d08ca51b417b84c708c618b4088811b091a125c1e3838120ce0f643fa85450a4a1fec32b8f7f0ade0a6448990a3137a0c3421283928ff7416c8e2818524d2008415347f5a056412402082f7098e14a49be92ad0a97471486043d9a056412402084c70af615242a585291e8e088c64283d88c5b18b481584991e191fc62e191e88fd7212c4e4812515891dee07080e5185d1bd664b845118a519861cb807a86af036c06e8c6a86970d2c7bb426f84de0d5c1b88c64827f04fc01081768c0b14fc2f186610c0a126431682c92182031a330c07b00420e5c00e8017060a05dc063464ba0de15cc1c744538aba114c2ab46298e12312a2e5c47d01d2172c381867b0d6e3e4c143462782a6008449f460b8dde1bb435b8eff03c90ec64df8dc5080237021cfc661073e035c0708c3a873f19846108c2485c70e7c4db426f9c960d9463142059a96038c06b8c4483530fd41fc856d0b763d4a028c051035209b463c860a835301440d490bf209106a6028826d0dea08140c2c26d0c1501460288dff0de9014613786570416014413682bf1d21014613686f50352189c1d882bf04da0b8c0868051030a3bf4313869b0222042c2348c89248609b49ca81850c51189e136820b0c4d0ec60288eeb030a0ec41f946279e86136a0d4c20b03510ec62b683b083530afc0d444db8b76354a0d4c26d035209bc32b826d191209b43bd8627030a192c26d81aa8ef709b408682e28e9b031c11846f5857e09b484481310de91bee00c801302ed1bd67c2848e8dc7062c78046bf975609144fb8a7e8c2b1b8c35f909c83e304ec0f886148dc7132c86b46bf8ae2473c77e46998d364492189c22106250cae2ce832a8c172304009927f2116082c15c85db057e0b8c3258111205608d40788cc689e349fc2bd84c709e249fc8248d5526b24fec81545db8a4614949a545b3841617c49aa42c184160b046b88f5089e308742784575824621f21fbc3d308e2131c61a85b307ee32c2278c4e709d201044e344db82ee438c936448992422444212890888f706d4823903f05521c247eb4275855a11f413a80e91c1911567a78108886f003440181c71af5108e15f80cf04b9105e06781110c4e108a1d8c5751fd10e8e10e90468683134c49842c7843a0b1c82343298b46105c1a0431b807a05da18cc48327890c4e1ee8958861f178c41a430382ee04fc80642b188864ae2148c4490886296a13ac0e921a909ce18484e284a3344c27d8d36847f3b8427d8e8a844f14e429b8fbe844b0a7c0da90590ad20a420f2c69927c643da0aec4d702b907560928f1e82bb0084063814f0a5e08940f281d502ba145428d8a672492198c107823f25f2112454f8adb16720d4c1578227164108fe063814f2492)) (q (ReplayFast.packedGroup 6 0x12dc2f78011018e01342d68d2500820c9c17a8137821a1842008c011026e17bc2aa819b0b6d04de008814f009a17bc25a846f1a4a052426b812b0296055c4348b2f026e2c720abc52f0291052e7528149802201342f784b508de349425b8121029226b440b899f130226344b883cd0616052c7ae81691159052e2f78d251c3d05262f78d250022053c02684b508de052470f8011029e17bc69284b70242052c0268011029e12dc090844115c22174119866b0c72518c0b488ec829721dc119866b0c7204240b482ec829304ac44b8b9116ca04de1e680b10d61019e8f389728023412402685ef096a170c69284b7064a1a0c10580111f0a3d4c2db9143021a02ec2b781a1194e042c087829312860812008c5ef096a1a0c103806d009a3494192846f0256019c79e80bb1c3e36446c7801106e62b82033c21b09da25c45858ae110ba23b409586a2809b17bc25a8067018e11bc69284b7017601348db926304160e0c1c5806d0216043479e81970342043c2db825d1c3e35440088d871b121144597404d8bde349405d8067018e0d4425b91b703f604340878149071201340cb81a10b6e387c6c291871af236246c58d811a9210141db813709ee092c0c04149896e17bc8db820b021e043469280bb05ea0df436e863104f206548bc9101081e330a033c5ef1a4a12dc8db80bb033a066c0868630808700840a4814b00ce09c477b924f033206440ab804303e60632021c0bb0085055e81e881b00d1010e88183870086006c17e8c48829705241388ef700ce0654927819900423dfc2b5814b02ae0e1c18f81bd212627720dec0b7003206320abcf0b069e1a6c0d4414b8aa20cf41c44149804205240a58ea51359019e0a4819100420e840338195032209c40bc802102ae13a4265818c82af17a42d8815721de254c4b7893301460abc062824d0bfe1c240de41578bd216c40ab8517086a26520ded2932189055e2f485b1086a265a0a5c191209105260c880c680cf0644136806702ba41241ec406784da3bdc13b819503320644010814907c222b4033814b02ae0434310415787c201b20a5c191033206541368ef704ee00841f088ad0186052c03683d7017310dc05c414b8042030c4568ef71f3636d206ac0150c7d019e4568ef7059e019c06a814b01b23e6c60c414b915a3bdc0a58e091c36070c7cd8cf6829722b477b814b1c0e071c7cd8cf4829722b40df81bd1f3633ca06ac0c302960a5406c80d51aba055c6b042958186052c60a80d318b606f462c4067915a0f8c14a818d002a019a14ac93f1dee18840898295102e253c67482b5136a179c0c680191a9e03421f1c8ad1dee3e6c310818d002a3ce21f0c26d1dee06540c88654829309b40c68149032213a4010827704da24fc15489b10b2606540bc83d907c2093c2ff8709151e14fc29a85cd13690f86010815d127e084c15d894e87b309dc01089ad04da3bdc0c8802128560e9e0ae8828874326c44b890490a2e26b21b5c18b02b90cf6859801d11bd0cde226849c830b0cbc0c28b090b650bde8358f3d22c10a660e482d8852347fc79b428f827642ba120c3cf09061ae20f4c3e309d9076e2c7824f267e3dd20e0c20f055e4b8a0bad3e7189504ee355866509c1028e09d81c1014504f605581252771028e0ba8a8b027a2bcc57c885503b6082c8459049029e07a44ef92490cc63bfc7e380a3053644f413b8af708923f2457840a38a6a028c9688a3b056a3f3c2e980e701d211dc57793ef270107a60ba8a8b041604f457981db209205bc033927f2116239415c826d1f0a176c57b818b21e1076e09e832f15e505d60ba8af9038314fc09e8af327ea131c0e091c5027a2bcc8609048838304f40ed8af282eb04f457981751476070429a81db89b23eaa0e0c175147607043d389df043a076c1548ad70a66411c47241db8dc63e1457b41c1829e04f48248af282eb028c96882ad02ea07042e64175827a2bcc29a84c727ea06b4928933a827b028c57a87a50f46135c45b8af925a204f451d8175031e2bdc2f481db02a647e46db885a83b723943d187a501462bd426b88b715f24b4409e8a3b02ea063c57b8f851882277c29a920303831c240448854831f0ab428a865b23fa14c4780865d0bfa022ca1a4175827a28ec10880a309ae22dc57c92d115ea2a2c0ba8af70c9214542d790db0a621bbc0a788e504da19ec1518fd10dbe50aa0bac53111ca058e13b8c78827b028c26b88b715f24b4457a813d15ee145429888e5036a3df40a78fc5041a189209ec4d7116e2be409e8a8b1f0a17a44ef82af02c623940a987a71b6e405a0b1cf7d0f3e31020a0c2a9074504f609e8af704ee15e414d820b0a063b1a09ec15d0a623b3c472413b8042259a051c53d099a0adc09780a321fa3c3484b806f00c60a3c7ec40a38146133457988ef0c92413479a40a3899a0fac8f540898d1e19b43408daa80df0c141cb8305014615ec04485510a42139c274853d008201bc09e8193031a4de419b813b07120c9a09dc0a30112154429084e900de04f4182853d031a139c020857b26f215542f480c901e30c74247406f814602242a8852109d2139c02083050a7a15542f4862d01e20a4409d83d327de01bc0b18a3502ea217c2d58415274101be05180890aaa16ec2f490110aa21484273813b063a0c14292853d0692) (ReplayFast.packedGroup 6 0xe2e18a84d902ba268a113c4ef07060cd44d389b30dee1a3c4d4858b12b60c540dd87570eb20e2c37193b3044e0b4a1c5c31505520e8c4a54383870617a42d8896b086a264a1c1c3830a0e39321c1c95b102604cc1c14335a2860cd21c4c52f13450e0e06d80bb0cd235ba1b4c20d0aed0cd64d3833513460cf6701815c866b0cbc18a43278a864aaa18ac8a90a6625ea186d36726b10c2e29f850520d606b427f862c860700740f442f3895a41240b482f311950be60a780c685e714cc52642efa4724122168c20926a90a6623790b084a3094469f428d9caa393c1ac8c6a84d7014456641ff853222fa0e6c8c502b9034615c815c81930c742399085007a042a04ac473017502066808cff08123362026c5ef009a1532033c4031de5017e2c5913880471324275401193820bbc2f7801102620c2c01190490af617bc2e280c921fd008e2f782ef02620c2c8db84c708e647149c0401185de17bc2aa84c709ce41248db8011004611cc258805f033e2b947a485ef1ea616740108e6901a20e7a02fc2ef004646dc379847300222b92011c2ef0bde154c2639049236e4394008834d0af6171403480c90a5a43fc0eb917b039a0a34168826b0bde3e0c2d68a630a9e14d48db85b71c4612e40cf812105e6008c02f80dd28a1017e0ff8067190e020402f9181188d017e21a805e81033edc650405f812a07b4040911d0bea17e402f8203104a48ac441406780ce0d841db8cb680cf32bc1da8caa804707fc26b80a307620b8c0f6808100ce008c4b0851f0da21b2c348865f0766080410180d70395008e01180dd07663fca179c2f901460bcc60e80dd19c50be617c8d3706c6307a17cc36106f2306a179c40119c109ae1798553069a19e488d8de904d60be42998b7a85f334f41b08d3484d737a4181843504d50b462bd84c70bde1714064852d209243fc14582ef236e43942a991d705f215dc2a7855503ae01a48bd853509ce00441a68477095e076408d85ab286e0b443f6818b23990b46181911b086a0c3455c835705a10c361b083791bd210d41358c1a8607217421a888085f33bf417c42f3891a11aa064c2ef098e139c8db80c928de3c3408e811523250bbe26382ef05e6139c1e2806f1e1a043c237811d09750bce17784c70bde412427380c928de11cc4eb917b27ea152408784be83eb03a40fa42ef856e41ac00884c7209206742a4912f198600442f785b7206211cc572401180420bcc177906b0a92124400842ef85de4d9c079913e85e717bc872830305de00848af84c70d06139c30c82f3061a04c413c430d861609e4179430b857644ca181c57b05de131c10e92d7220e23dc27842ef898e139c26384e90bde35b4263854b04690bb618693f48533189c50f42978b8215a414b41cd8afe44d203fc07f010238ca0bbc4950bc10076263838f02c205cca068395003d005e00e801702ed05f665084ab1c91036e0be81cd10e20b3c06d8021131204cc05d80ab18e9036e06d8b61228605f206dc0db05322aaa06dc17d01b6058c482429982fa0a647c289f885330a64010898902fa1e9c0a784dd18a22d6a14cc17d01b636f4482417d82fa2d6c06d832f120905f65af817d02b9097e15686e282fb2d7c0be8aab04be380c5b0425f8316097c52d865b055a086c3718fdf0dee1a3c16987bd01b60eec3df87a084bf036c0f1890482fb05f415c8a5a82fb036c482817d145e2d720becb5f0b0a062c2d786ef02fa19ec33280db120a08447ea814f285606b414082a90dcd07368518aaa82fb00844c440fd855e44e206dc533162d01960a486fd04be3b0a019c6fd1c6900ae2268f0c801f036c70a802b001e3a0401983c501b638549e380648067003c740861901b638540198d790062008407e810b817602dc05083f081fb170c0998083821e3f42019c0db00663852007c00f01b638548d780659af200ce06b810d1b6100ae0868032801f00ac0078033a23e31da007c0db1c2a0444741810b1bde00ac6d8800f1cf6342c01a805300420d441be80d7080639f46bc80bb27de3c3473f839d066900ae06d810d1c29003e00783691d09003e685800f18ee0e9404180db1c2a0bb47f782ee801f342c0078033006239746bc8e8509be0e9401580650d260f9c18a406581b63854307901901fa0c0a007cd0b074a00ac0418e850532067472e84df001e3a1c7d086a70d261b2c18a84430a3d003e74282991a16067472e84df074a00ac03286450d2646340be800f1cfe0564292911280cb0e9401580830c1e073403242998042342c06d8e151cee068c14c8303821637ba14cc3a50106036c70a829907820bb61d781111d050a661d2802b01061a9c35286931f7a406403280fd037606fc6bc8e75017604fc1f284d70629036e06d829901c235e214cc0e518ee00c404d8021016d036e06d8db0852b2f4c2e2425d8042262a10dc18b0cb907d69df86631eae3f1c34b8763208907ce1e680b12009078e10e8b948213072c08481c38c6e18e47a6868d053208ca0dec48103e9060692081e282af03d42da414982920cbc7558ba6829702ac86f812508a905265a08928826f44540ae8e1e809b0084008c5ef096a00442d6804d08de349425b81491e7a04da0a4c14b0bde15540a48011018e0134815853d0692005c1038302829717bc00885ad009a349409b84b68293))) (q (q (ReplayFast.packedGroup 6 0xfbc0228013005a15f404280cb02ba1714293838f0a8a0b344298c94808701940098e630085032e12d852f013f21a45528129166d021610b815d160a21740948a9480cb001c019801300ca027c10b852f0109027e01992851cc60f1c0658e3c80cb019467c80070066004c71d809f1c7a0e7404280cb81960d6c71c40cb9c7a02e41b38e3681730bd4941409f80660c841e34085842e05745704007a0f20194019801307a2421c8498085078e3c3404f81130086043413c80ff1aca38f471f8cf91bc6001c71d409f883632d420e4085a0f2004c08d811104f2010c05c8d6480cb46bc81e908680870bc40ae8d92807700b4019905b081900ce016857d0066417c021831f062e11c4032803b003d019602183ef00660f44042856f243601940658f0e810b486c1bd83e8806700b44eb924f002609e4021831f062e0c7401981331b2601140428223172902164298c708067493c0428043002609e418f831702660bc404f83ef1aca03340228032819b0bc4099802d044609e423680b981ae367a04fc01304f200840428043005a0c7c2be90770b8a02dc2f1809f16e200ce1668032810b004c0ae406582363d12021c021210e0f44021803d016e026c34d8085002640d42dd85b104f2398c1038f411fe2472405c91af07223bdc8f6827902663c1c993841b0b420edc166806502ba364c4298e34817340d42dd91ba810b00848e490a3005a40d41039087008600f47a0814f015216ec00983d11cc649f42be80b7013a486c84583bd235e14d41c8846b058606b429185770b02021406682330cc619ac7e386c901720bcc41d8a8503aa29c205cc2cf04220a0415482e7024202e407b93b9113a3c7c2f640f78a5e2e42066c1cd136a267c4a785cb102d02160ae8085039a26bc4a6899d0b962052042c2330cc63f1c042844905e502160ae82110502112474b4043840e00b463e9086807713540d9810a806f02140458c8a802700840098221007602dc01d8037019900ee02180f70076421a085c3970a5903de02180cd805a261a05cc45510d1010e009821f0086448a050c2072475010e009821f0442007c2d483d105ea033c20f40138026442426984d5005a421c02180cd003e00ec4c3404380260f4484391090b5215f41a08043063e3752009c5a90042004c103802d07a215f405c4013819a442400985a90142278c07b40b98d36335458180b6814308841e883f1221203342d49101005a2bf408e85232752077a021c0cd07ba004c18985a9022e1072009c0130142008405d87e122be006493190e30e99004e06685a907ba10741108013023a4ea2009c013019a16a41ee841d018e010c7c282f0808709b40668221090d004e05080cd0b5250241be837b07ba107404e80a9004202ec18e801304da519a009c11d0afa4aec2d480cd07ba3c14009801928120d44110801b04ce423407b8f85061e031c0998043135a2b345d593af0d3a36e453f81c927ee2492021c9130d3a024c6dc81ed0086190c0a9815504023ecc32f8c4f1876188c0c140a1804202ec1f78221004202ec35080cd0b52006c009801902ca062408e826681270d5c2324029834600a40d54083826e00d65e785c4805300a40cc8fd1005206646154029806a0634151829b028a020c0cb81990042064c85182cf002a04d45a980531f6a16f4049800d017235dc6bf8d7d1b1600a46a0865f0c8a056426f85550702360a049c5c3026e123c1fc4035830e020c2e1803505460a6c0a281970042064c049403587f200d47754093a2aa0a8c7da829b214604dc05c83b3084246dc3244083832e06640108031091a020c26d8a930be20bac504810b01aa0b6c30c818d01264192041c0310042020c05080b68107065c04185c314120fc4247c6192021020e0cc8082891b00c40108f3e89130fe4018810a88d70aec1494469886210ac06d4465989a03946d2434988ca1a6c1a444659fc602ea231cf2f2642329a22ecb810d7e2e4222ac981165e397c529444d9e6e0bca204c0210399030606090d30fdd02060408e2b037e388471284091b35010602088fc886f17a48dd40f9a7b603e479b4417a36e0f142db930f0342330a13cc02104f1105600882f287d7156c1f3c18b0b5d0f8e7a682ee87c310bc17943db85960572085c10b07f10a360a082d484df09bc14643d9863a18521ebc10f082d0d0626683408783163c37f43b78b864dfa1dac35107b50a766f0829c842b095c10a43b386a2238a1d7c0b1079a03a473792c911750e5605592948717515483b4383a4ee0e0a1c4c18b1fbd085e468838b1482085c5488209030306048c44217871629045ca838b14820e2458689e10ae6085c826896d0a6a19043d343899f0a0e2c520821d161627641c4438b87162c3442c839515220e961568ea0874336f49014395a14609ec5868b0b0c92062c17c90da871700844b6438983163b3c548829f161a160c2d786f70d1e0b4c0fd81b085db0bb48244383898e0e3ca0693fa839b0e0c4d381f1062a0cbc0e689a2870707c40b18314844f03a4a2e908e83e325ec18a81f1134a018c1c441f183e2393411389a7062a0cd60b48c50844f0c5428a832f134507c6277895b062a06ec3ab83351352162c1c189a713661bbc37686f70cf63bfc337868f044e24ec90185350a6e0e2c179935d1fca3be49e8808b03e1) (ReplayFast.packedGroup 6 0x11647ad86bd024218ec08380a9043d035e0a2814b026a035c0c380db0f9e014c3cb808500ae016c02c818305e60ab4847822725e219f41e485590abe1f1c33993330b36004c23b841d219e1dc20c1c145029604d40c181b5098e23dc182901e830f1f3c029879700ae016c02a816482970cbc09a814b0fa204d40c3414b810a17ac06b857900ae016c02a814b03be08d429787c9005a171423987c102cb0f340b2423580a60aea0efc0530576015c02d83cf00aa05960918f5a8297014c3c6805700aa052c35e863b024604120a5c05700b61a5c22d814b005a1eb20a5c0850bd615e42e284730f55035e0a2871f02ca1aec0a580d682cb02142f581350e3a015c02d869708b61c5c38c84730075035e38780530e2604d433f870701ae480c0da853502d5052e09a871d02ca1aec0a5416580ae016c34b845b0e2e004c38c414b80a61c4c33f866b0d1a035c10e80210746210438682a9029e4ba416a4145826a014c02b805b028a1c4c392871d20c6077c35e870f0d1e1a0406b821d208e0aa47b9414580a604d402b805b00aa00840a287d50f3a1d840948f5b079a0f3c3e287cd0026052c3bb4145826a008402b805b00a6059482086331eae418c3aa86390d1a051431b8f4d025208d43dd80b124c20a343b74235826a07dc0a7924903c61dba0b2c13500a6015c02d87490f26418c35e868123561de40da878d0a5e1e6411a902a826b02142f4816502ee04d43c4829f010a09443ef869f0f8a10942d887cc84a304d40b28789053e0a640424177a286021209ac165026a1c94245871f02ee1c5c2128d1b0e3105de09a8021052e1c3209ac165010a15e40bb825108e20b0c3ef85eb212602a409a93bd0ec10b0e010848b039a0a5e939813484a305dc02b805504a2008424581cd243a036a128c16500ae01543e282510cfe18e4829828084a305948d5828082ef094402b8059208218cc7e391ab050a0aa40b2808502ee0a06010876082ef00840bb84310ea50946029805700aa1c4c010828082cb014c128871302ca0a5c042805700aa17a434f878f0f1a0b0c3bc852f0f3241240b8921d0e910b0e12880530f1a0c0c15dc52f0f3109460b2808500ae016412890410c663bfc7e3908f057614bc17282c30f090b960b28297010a015c02c8251208218cc7e3908f0bd21a7c31b86ad1e9a412418181710efe40ac3a383091cca48ba161c5790bd24164361873f0b160b0c2b9821d209a14d490182db8a5e1dca161c1b505850aee2bc877d036a17a482c86c30e7e162c15d8573058741bc82384610552439c29542bba09a0e3c29a845f240649ac3b5425185760c0c12842bb82ca1c4406b867b0d120ab47b94297854a0a7c016829705761c4406b87190d0218a215dc05700b241043198fc7211e10c43c0429780a6015c38987490ef246ac33f863907290596042857900a6015c02a81650e261e5c2f5846f20b218243bc82818e9246ac33f863920a60a043c74165810a059414f83030532060e3d8852f0fb105960c182f3002205943c24281a4e6041a0c1c05700b20ab484780530502060c110c02103e1060e33f86391abe060c11042819d421c7c00882518e4214bc38a422180a61d24032875d0022073206bc05300ae0164388908f0e250216029879b0e46015c02d82210fba41043198f57010a1f4c7f3906308ae1f2c3f484770bc6399a042c72300a61e6c11087dd2082035c3f287b70c663f1c0428787060614cc3a042218022035c3f2421f88e6275481e8f0d0972045c53142198a661ee20efc2af00ae016c8318f712759077639485330ed5075629887e6837f02bc06d41b38a661e320d1d02109ea12820c9c7e70a5e1ee20c3c52f0f5d060e297874e82cb14bc3be41558d2e1f020a2c05700b23f1c0a287930faa423c3c141459f8e3d5c02b805b00b2418c22c90610f1103363cc852f0f19014e8518052815b015c02a80ad020d014e066874100a614c400887e4819b1c8c02985f300aa016415188a30f86033433f81450f0e06d40aa8ee70afe0a5c5e1875f01ea4b740588bca82ab1c8c02b805b00aa1f4c34b86bd0c76414c5a4875e828b0a8c02985f300ae015402c827b23560a14143875f0552084c2bf8775065a09a4819833911ce0b940ee81d119c9033639180530be6015c02d80550c721aec82986970ebe0d1c3e94085a3560332029c02100a6021485187d30ebe01540a287e90e46052c09e8775138a1e1a0a2c05700b6418c35e863b072a1c8a09ad07123550216851808481ff1cfc02a8059026a03fc6848d0f0a4a13cc68a41358e7e03dc02a80591a3e149412840ff80aa13d427b8d390a4a180a07bc05b00aa34cc6884085810a1c8a06bc52f0f6d021604280cd80421d7a042c0850e8214cc3db4085810a2aec3e1408580ae015482986331f8e46ac3c387b70a5e0c0c3f24053a1461f72028c52f153500a6014829b05763f42014c029161237fca03820b1fee42fc0298219034500a61058029151e31e4105805108460214065c145000502161eb93fc80533c84a03820b0be231e42aa8ff7105a18647da902b0052122486080bb026e35fc6be800d037e1082032d0410e19010e22681cc800f001c021810d00ca00cc05c8111083501960218e630265010e0098279000e00b42be806500860fbc8368033000e4a0c17d92850172)) (q (ReplayFast.packedGroup 6 0x840b9803b01ea14c40ef9049029e199403281430e7e161492483e703b9050e31a8085004205cc03280f50a62077c8aa814321f9077e01c87d920821c820b9c03b00720b3c4eb8011054e05cc0ef873f025e103c14582170f2a10cc3e441df802200ec2c285af0a323e7410b4173807605741c483e70ca2087491985870f9a1e5439f40f580721ce4820870a810b008404280f50c6a1c9c03280110a621d72032c03900ca0c52042c17301ea021431a8039059e008485c806503e105ce0b980f581ea19ec8d582290efa14cc395852f065e05da07ac0850d6e199402b805b01ea087c085814f046608b4054855f1b76077c29984590f5d077e02b805b03bd087e07a80850286412410f85310a5e1cc20a1c309007608a4332814f02864924113821f063a077494682350e5e10cc39a42358c6a00e429980110f62410438a422780761994116855d24921b3429884e303161ca210fc73d0a661eca0f4c6b700ae016c22c41df88b21cda0c9c03b02ba1dca07ac665010a00ec0b2829f0dda3bfc0ef869f018e053c937822d041a41bc82380f50552332c75785d50a6a3e940c941df80760be43328085007200ec0b282cf0b5a001c14f86b7045a157c0ef852f0f5a10bc4eb87b083bf015c02d84590fa105960f4814f045a08345ca4085810a1eac042816482e7008433d803900ae01643a3908f1c160a143b0874505521f6a080c10102cb015c02a80210c6a052e3a790530e29040602986350072004406d90410e2d014e3d980530f6614c40a580570c6a01540b240858a5e02140808172836714cc39e417380ae18d402a853300421c9c0b2d0530e150406085814f0201058601081768203199431a810100420584924816482c31adc33d803900b21d743a280cd1df200743a3410182020084082c6b70cf600e402b80590eba03342bd84c702e605840f183df0e8e423c3b082870b460da2080c08500ae19ec31a80552356414c0f18710810b19ec33287c12092053c299873300421d4492491ab0eda078c3bf40538a621cca01cc0f700a6021401d805700b200e40ae80d10712305c3c491d9050100e601c808500a600ec08087e71fbe501c39f85190366085a080c03901ee014c02b805900421d748ec82bd0f0903de0a7810a807300e4029803b1ede0cbc8248101031640aca038f0d1e16432c39f918b01ed0406029832f2092422c02d805500b23ea408040ff80421d72056c0210e8900e601d808500720e2401081df0ec2014c02b805905721e248d591d90cfa053c7a690490e4a4efc05687c502a62aec3a1403980a6041401c832f209240aca03918b1e12432c39f80ff01ed041601d805302ba00e404282170ee616240828519280e1cfa0efcc1700a502b601d80850712062c02981050fce161c34a87c880730214029803b0072062c1c4821f03be02b4824421f8a6209b41608c790e85077e60b87e68073014c01d815d007206ce6ff818388921f62082c5af007500e6008904924820cbc7b7815f2056131ca03803919ae4d2c8c580fe820334ec2928d1e815b015c02d80550af6490469d8d2919e201bc23082a0810b014c3778101020a008433d80ad0afa2aec23880851d8e05da042c67b007602140ae40ad8cf618d40c181b3015a1dfc8d58750815b18d406b80ad0e19035e33d863500ae01548d580d68367034401d418380ae01543ae87c102ab414c39041058dde1adc01d805700b600840828145057205740aa87d0820b1bbc33d86b70042042c0a7866500ae016c0c382b9182e05dc0c189d7020a1e0c3c4906305e5061e01d815d0ee649243ae4177a35a1d720a2c6b70cf6015c02d80cd02ee46ac0a241838cf60a8c042c531010905de35b867b0efe46ac066410b818e00ea080c10105720cbc01cc4c70af617c4887805700aa016401c8177060a060c085846119c9060e0bb8525211505de01c9049098e0adc39f918b205603dc7b794691e11059602b80550e1e414c3b641018dde1adc31a805700b6015408081650be2004417980210e8e05dc1518c170f12418c3c1869f243d05de39585330ef905960108011020b1bbc33d91ab039a18d402b80550e1a049408241018cf6199402b8059004204048d5904b0e89040601081010e8d051634b8782819b015c02d80cc827f19ec02b8059027e1d148258746827f19ec8d5866502030bbc3b240d7a0a61c42066c7510d2e1d52042c4d70076015402c80d10e5646ac393850b04d220dc19c813f1f363462029c0530f2e00440664053807606cc396805308761e3a029c03b088a10bc3c580330f2100ee01d805300421d2406b8085020218dc7a690df1f0a1d9a080c03b00a600843a4805501ae02ac02b8106807700ec0a28101029700843934101828a00ec06b808500ae015409180ab020218dc7a690df1f0a1ca20a2c1450042035c0428123029607340328f850c721d1434690f322861d820a5c0d702460514042805700aa02ac08086370c723d3434690df0466052c0e492c482973e143b84145828a035c042805700aa048c0558531020218dc7a690df1f0a00443b94145804202148af8753082e10d43a541359ef23f9206bc03b0e1614cc38a403b82ee04d4029805700b6015406b87d50e4a1e7401d81650f8900ee042814501ae1f7c2f58725026a1f5402b805b00aa11cc01d87cd079e) (ReplayFast.packedGroup 6 0x3e1401083510a0e230401b80ef017609ec04885e91ea615ac273833521963c5c2b7856d212a067c2d684d7014e0464086807d182603d4075862b0c5e1b2c2fc851f191631ac650801d0dc103d662780e1184501f607a807d01c6003207ac0e501e900de19a82cd006d05562c88ec8829b162c74691f882973d945bf814b065e243a0a5c53316490516516823e828723541978aad0a5e2a62037c06f279a0c1433093cd0c5a04546ec406f804202ec9e683050a7e4f3426385e32092050c17682dd1126046403741439e1a139a081c14303160f9c2c285871fbe040c4778b848207050c081801107ce16140c58fdf029a2ea40a58144829b050c081818b1fbe103c15b83850afa0f4483c864d18da215a0a5c1030286062c1f385851fbe12440678ca508360d0c7fd414587ce16140c58fdf161e10fc2988b69002624aa0a1c2cb0207380c0c581031fbe272a081c18b1fbe2cec0a180130206111449185331671040e59d83e70b0a062c7ef810308922e8a081c18b1676050c08180131fbe1aa44cc41038286004c0c583e70b0a3f7c0a584450206051449585311751040e081821682970eb45cf414587a2033c782414383163f7c158413f8afa3ca4020831b07e9002e005818e811b002c046413780163fca085c00b2239041600586128203002c30e40ff8016186a07bc00b0be903d60718d6e81e307346b582f281af169417b40cd8a5e218205cc5c7228601da03fc07700fe02e48a1880681734d9c03d407f80fe008405c8969116e28f48248211029e08b43318fc7061502e6010833d017200ec4ce40b9867a178c05c8a6f0a7e0bb205cc33f05f20cf47ea86631f8e02e41858b8681733f543318fc7067a10bc185804516dd02b60109302810b240c2988b5480ff3acc302407780ee2e640568b0100fe141c0428b9280ff01dc5cc807f16b101de03b936f123501de03b8b9301722d6421d8011171902e603b8b93015a2c041ec80b880ef02b45809263015a2c042d6807716b202e60198b75085e2e32056c44b088e10d45cc8b8d22be2dd203bc077173102162978b3080ef0f942d6802100ed01fe927842b16e901de5ac888b13422e640ae843b0316133c2d7813b0ddd01d617e837b277602e466e8c31209101c67178bce80cb065416f405b9c3e062c09b40599756122c5ce405796ca110410b4055836a055c83740539e1a43f201dc53f0bc60bb201cc23b01760fbc2728011007a02dc04e857d0d364cf4078831d0afa16942848279054205a466d803780de4d6200ec03700fe340a005c03b003a1bbc00583e70b0a1cfc0298327007200ec00e86ef00160e2410c4053807200ec00e86ef00160e240ea803900760074377800b07ce161c02985310f91014e01c803b003a1bbc00583e70b0a1cfc98a8531030500e601d801d0dde002c1f385850e7e161c1c480390e861cd498a84490e7100e601d801d0dde002c1f385850e7e053401d801d0dde002c1f385850e7e161c1c487cd00261f1421f849b0f51002e0058193001600ec0088771088a10ec3b490690ed9002e00e87030dde00ec01c82cf0b5a16242d78053055e480c29a800b09de13d402a93f51dee09e4007400b803a00e43448671001601dc03a853b0db23f2c0bf88230499015601d801d0dde16242d78671246613d495a80fe80a700ec00e86ef00ae1cfc91980530fce154c103860480a7014c824902b070600ec02c80550c0a1d0a02cc03b0c0a0a0202ad049029e015402c820f039e14cc0fd85530f71015e01c80530d864be43a182810a621f9c00883e30fbe1c9431b904080a700ec01c805300ae007437787890d12290c16982a90bc614fc33b82ed0e7e48cc3c240578072016402b8c7b03f6016c2a9828080b7016401c80571df219f47a6803b18f6007437785890ce24f44038800b00ea016c919924b0c8d016e02c803900ae3be433e83e318f607ec2a987e680af00843a2805900ae47640a790490325014e029805b00ae016401c803b0b0646e429a801d0e0645343448fe526ba07ec25190bd0ee1016e02b8059007200ec2c191b9003a1bbc338800b00ee01d49e88c7b03463f7a029c0530cfe18e401c805b05e64104388405b80760574008878480a7007401c87650d12014c0b0871124e21052029c15d0075007601080f7010a00ec02d80530cca019400e87450ed6059416d401d8cca007403280ad00a600ec924815d0eba131c181939f11ed02b63a892490ed9019602980850cca00ec163838907ce3bec3b0405b81ea19ec332803900ae02b200ec01d00ca016c02b86b70d2e0f940298665028a033416392490edd007600e80d7003a0214332803b030e03d607a83e6803b019408580530cca0b1c00e818680cb042c029863500ae01540328101003a041429781550eb9041602b80550295040633d810102ee14bc3a791ab0ef90406085816900a5035e26b810b07ca014c06b8105027d019602d80570d6e1a5c1f280850cca00ec06687d524920e243b7405380ca008402981430a660402029c14f20920194029852f0365050e042866500761c9c924822d07d61ca2056c1431c1646ac05641438e8e49243b240f58cf6199402b80590ab60a1c116874680cb021433d86350076015c02c802102e603d429881df00ca04fc1f385590b02156c0f483f7050e1e0a032c635010a)))) (q (q (q (ReplayFast.packedGroup 6 0x4f1c0674025804a15e42be8fdb0cad013e1e28ae6806b000c2df857b0ac615f42b3818b06d6401c12b844b1f22420c7d3806a804f0444012ce2f002a0094001800f005e067c05a803f179a00345e38199179207ac4a84025804a046c2bd857d0ace009c76c836b1e0a3e42013c03f0b7e17042dc8294804b00d400185630ace009406f837f0832009a01fc57d0afe02ea012c0350afa009201ac5bf0b7212e200ac035002a000c00785630af215f42bf85670cae01c430b809b083e0dfc989401597fe01ac00a836117f100560358015000615ec2be901a806b15ec2bc857d01be0f140358bff064a2fdc29e83b48007037c02d80030ac6159ca0c803f078a009e2be80348007003c013805b007e158c2b485790afa46dc03e811d17622ef40018bb704ce092c13e4003804e2f0402d800f0b72153c08e807d009e15ec2b185690b8215e4088800317660b9c781861f2752062c05e8acc809f00fc007837b2625009e01f807d01be0dec072807d001e009c06e8bd6804f009c02d803f023a0d44043804f0c0e17e4043807d0106025c0f680dd17b5025e100800f0b72153c0dd805b0ad217049bf80ca810717e402d808317e246d40888be0810715a42b182670bf2021c0f58203059e03748038bd880fb046c02d403f807e01f4041403f80d6020c1bc803f01bd020e035809701062efa03ec06b0af615f4192916e80b701f403581570af615f4192805a81eb003c57d40358af600d203ec07d01be159c2bd857d0ac610641e280358af200d203ec5630ace01f420e80f501bd039606e8bdc80fb003c06f837b02ae046403e8bf3180e3034601903b0c0e17e48da810d17d501f60ab85b901ca158c2ee807d021a2f9a03ec0df02ae039403e8137021a2fb209bc157001e16e406f854f078a0d4409b810d17c504de013808703da40ec09b86070daa14f42bd85790afa08e432c8481047a147a03ec37b021a2fa201ac07d0069055e06f85630ace055c20e80f482af037c0078bb90b8215e42be857f1c5e2ebc04d92dd216a2eb40f38bb5038e10841d983c500d503d62bc857d0cae0f1457240df801e4c4a06cc53301ed02f65da84df177d00fe2df85c10b7201ac02d80bd007e033e7178294817b15ec2be837b1fd502361bc806a81070db45e0405b86f202f2007c083001e023200ac36d17ed003e007806b002a016c1b68c04811b020c6058015801e00547cf82b70699020e007806b06c6020c5e081a117fd020e007806586c201aa02dc00f012d00d65d089fe801f15ec2bc857d0afe019400781a1006a02ec02d8bc501ca2eba01ac5bf0b8216e42be857f17da2f0406f80f4801f01940078bbb17ca16fc2e085b90afa15fc06f80bb0069003e5ff80150aca158c0cb800f01062fe427b85110af215f45a68148810716fc2dc85790afa0dfc83e40658106158c2b4810f021a09840324083832a15e417082790ac615a4086810f04cd01962df857b0b8216e42bc857d0afe02ec0414015802a158c03280150af6158c2be8bff06a60b7c035819717760dc41928bf6802b033c00a85bf0af617042dc85790afa15fc0d080d9011a05740ab91970105055e5ff81571db215f42bd8579191d055e2b18567283d023600a80cf034203640ce85790292081c2df857b0af22fbc0078bff009213d4600854917f607fc0bd815717b2092c5fa811d021e2ff45f284bb011a129428b8b9c82af15f48cb807081b3158c2b49362819f082c00a80d9029e069c80380cf002a15a42b1820b01b2053c0d3900704ce159c51940d9840e158c2b48157200e066c5da80cf17aa099c06c810f17bd055e2bd857d0afe069c37d90b500e103d605d8294817b0dbc60440978af615f41924015832a005404b818c802b006400a857d0afe02f403840978ad2159c04b80cf090d03b623e817280d703b47fe806a81db03d410b8f6b01da055c07a947681db01ac00e821702c203b40b18e9c81db05dc035801d042e05846208f850a6a14bc07689da82ef01ac00e8217004224ba0b9c3cd21a10586035801d11a103b615790c50e061c1438486650ce61a3c7b080ed26c103d600e806a8147054c633406b82e6058407a8173042e14bc428817302c201ac0518103042e14bc37b802102ee258c5438089146d05de0b9821d172a2342005c58302061bb477f86ef0cca062c7ea914d23fa097c00581510379028e0b986d680d705cc10b8b090a5e2b6c0b080a302ee004c584806a82ef05cc46840a3885e028a0b9c16102e60cbc00888e882e7058400885331e75058688d832f1d71055e03788b681eb057410b40ef8132113a075c021105102662d085a301d6026407a80ef02ba00841978429132903be0488011013203d401085a3074d026607a80eb0b4203bc214809902ae14c416241578852098a04cc0f501d610a40778dcf0b46168404c815d10fe43d45028a69016220c207ac091002214fc048925f01ea03ac21388b681eb165c2d08b810a5e2c9a077c011012103ae04880110042165c2d08091091603ac4c685a313fa2d5c5b2859f0292130c5a78eb50cc6437c43b40eb81d6168c0ae40eb8b422ba419f8090814f031c91c882a813315ac2b790470bae4132048c5970b42195a03ec52f1f46026201bd0a50d8d007600e85e9212a066c78b401d803a17a40089354803b17a48a190952146) (ReplayFast.packedGroup 6 0x13c21d802f0285002e0058b8b099e221401081cd009e01f4045806b00b601dc037853f170e020c012851b02064f4c17986ef0552199433d803480b700840058b8b039a221403e808b00d6133c0429049029e016c08185af141a10cc28c87a716da2e2429a80d680b7008400581cd110a2e2c04286ef045e1994179816500b502164428021010a0732045c885004207341a8906900fe02165c380830a62040c48a822f03c60bca03ec0db085210fc5b6806b06a62e2403e8b87027633aa03ec4c7165614cc8e289148017021403e800b14e222240948021133e022c16a86890cca059450b408b80de013c154928f0746285a042c07d1722002c53880850a62246404585d900ed022e444804f01162844662800716e5022e10e801308f62dca042cb5726162224010899f016204a40428a1124c2109403b804516e502161d182a9051d01f6005807d0106025c050808b010a078c3fc408582061bdc347843b1ed20504042408b8376022a050c04f0082020a04bc08314de10ec2988a591192004c2178a6480fb01f4017d069005d01f621d832f1629002e010800b1022267c094807d0106062c32d80a080fb09ec010803b00ee196c1e0818b1271002e108800b029e3f54332868900fa3f5433286890cda1bdc3318eff04f6040c041803b00ee4d74251914c80fb22240948dfd0cce01dc15482ab00fa348a005c00b100e22241d2806f00ed002e8248083014e1c6c44380970a6203bc0058076814f040c11780a1888a01fa04bc08302061bb477f88870a621fe4009887b189610cc03f4083809e00540ae8a0e80fb168c508405b922a14cc595404f8106013c15c807d00b6031c18687fe811710ec0424083918a013a03ecf85009d01c605580af10dd016e403832f009e4c2c0c28b90809f016c8518807009e016c0ae8b55087610fc5c3806b10da1ffa027c05b00e205740278449170d013e027807100b60574507822b1fa6501c0358519171d01c602d90a31722428c402405b80b6428c1978a1680b7013c063814f065e004402d938f1f5a41a4a03806b0a3211145c4405b8006004419780c708ea3b1c186404f8042428c4cf815d133a008419788a70a6625e2020c025009e15ac0208021018e053c08186ed1dfe1bbc35b866503c6091c1a587ff03ca157c1e788a4809f008401f8003004a031c081821d048e0d2c02785770792182c3ff404f8ae204fa020c0030b5a031c00383d10b5223f4020803d07e90096328801502ba27b42ec87b4802b09240ae8025002a2a8429988db007f06d414f80a0804b09240ae80c7029e0054550802112ba49243318fc70cde3bfc5188589004a2b3c4298fad0a6617ec95a89450b990096124815d018e005401080ef004a2b0c227842f0b422ada012c03f1dad005600a80c7004a14fc2ec82430aa615ac9b8403f8a7e122c4eb81d702d500963028015804a0054124815d018e091c0a784ef0b5a00844d78fad1416081c8db8b9f087610bc5b38007170500d607c93b2805f111403540258492057400a802f11320094063803500060924097853d0d8606b40e881d710a62a0457e8ef920da19ec8e88b9e806b0054123802f802a00940228701049251240ae905109163cf2012c24902ba2ea429f82430aa615ac2d081fb27e22dfc0d68c7b14fa0b242ef8493085e2e6a00ac589055e009400a85af1e0219749d986ed0dee0eec337868f05a6009e0f7808b004d0056124815d0042009401f81fb009e00d400a8179005e14d417c87a6805f09240ae854f0aa22bf42f7802f085e016c44a8b7f24c210ec054907716c5016e266932b0a1a10ec5a5402f973613349958b770a1a10a406d4015841e07ec1578589005e274430085350116153c00a85ef0fad00d6124815d004a008401f81fb102a26ac29e90e50bde08846608445006a01aa027c2af03de07ac0fe89d1041e084c4d588ab0d86253201fc2af049205742c4913b01fa4c5c29a868b0ce600fc0fc824f049a4ad410684031356265401a879500d610fc4c5403f877614ec36c86cb08961472013c0270a7500d623b8cbd0492057492f9050804f1a143628101021601241264025849200942c4802701fa4c5c29a868b0de23f7c28c925f00d5009e01082af049205742c48f3100d6146478093b30a7214dc04580c7029e3eb44be875b01b10096157858902ba16b40138025111a008440a802f02f213d489c87a703f6053c4e7402f841e0abc2c486010946076a013c15d0b1216bc37786f70cca1a3c0139271014e008440a40278b1216bc37b868f055e3c0429b8539111a43cc16981270fae16242d786ef0cca088494c80f6804b031c0a7802521e61a24332924908920882012c12702521f5c59980211b8649943d381ef0a6e036200ac9d103b60eec29d86c501fd003e04580f6801b117444b400381ea000c00a819f001a00942bc857d0afe387a006c57d0afe02ec00785c1005e079c01385790afa00348db8420805f15e4013800f0af615f40178035009e00fc5e384df236e0852027c5bf0b8216e48d78294806b46bc5e8402f8006003c2dc9428801b003c5e38bcd038e0032013c025002a000c00785790afa15fc0cf802f1c3e00fc0cc80b3001e17040f385bf0af616e42bc8295178e2f345e8800d09be071c4924025804e005400185bf0b8216e401a8025009e)) (q (ReplayFast.packedGroup 6 0x436a026c05506d63f7c377807900b2022c4eb82a5018e251c0a7804c8117015417982cf00f2135c2d68059000e183202ac2cf06d601e426b85ad00b2001c0ae83a30552086c7808535129242e402a800b23c24bba02ac21d00aa49bc063407982ba008422181030dde031c0a786650a5e25d47ea8a4703c601660108531147e01640ae81030dde0ae433280c700f2320a044c467001501869f7800a80b30084297815d018e053c08186ef0cca016429892f314ad0166063853100b200840a7815d02061bbc0c5852f00c2013445040618042135c0a7815d02061bbc52b851324e6010202ec00b268e11f4980405989ae23c40108a5702ba040c37786ab0cca14c429784e10fe5015e1248cef1fc10116213806a801b015c0228a7f016a00345668b9d0462225c09e800b15760852022c04500ae2e7421e8b65046200cc02d4045846200844d68b81001a2b3415c8a1f041e011402c88a308562d9202cc00b036a01745d5858d173a016429a852b071a4134260824080b30f3c6a282550e06039c35b81470c95011602e8058801b02d41188061001a028c044847316c900360068061036a225c02e804500160b3c5d58b9d14ee096c6608e61143e039ca25408980c201745d580cb036a225c022800b01921b0c38192250aae078c0f98a1e80c329fc02e804500160b3c5d58061112e096c509406194fe0174022800b059e2eac44b80bd01d2249405c81c92395015e01080571359017602e8dcf159a00844d6806114fe0844118808905520aac69185a3143d02266e7825b004226b456682d5001a4b82030cb3d0bb209fa02ec89700ba1794245800b00c229fc759823080bb08c444b84730916002c0518a7f01d2373c5668021135a0b2c29f8a1f017e0aac02e4061804226b45b28099075d01660228acd053608c410481b0808b2eac02280cd059e2e7412d806105520abc50f821d004226b402c800d0461016644b8059208e2492030c2cf04b62e7416a86890d0e18d433286ab1dfe3f5c5c08021059e096c44b89ad167a08c4003800d16ca0ea49174045859e2eac53f8245008a2e040308b9d04b605d2030c58d112e00844d680890e12173c23b80610602039c02e4061912e26b4044870904220f241e9856116ca4efc3318fc708a50116022828280bb02ec45d93b516c901165d582cf14fe091405a82cf001a22ec9d780e7227e096a006c2cf112e02a40588b65008a2e741909199212611cc5c0856d0016028c53f800d01d2263c23b8f670d7a1a0470582cb143d011644b80b116ca02a416787e302520114331866b0cca3d5c364868905aa0b640f690930016001c5c084791dea10b425483ab011e0e6c0824045912e02c45b280a92126225c094800b00c229fc0748fd5269e053c5d5804517024f7c23c83cf0d7a4444347868100ba0b640f0904480c3225c0588b65059e001c0fb8eb31702053c5d592a908f501660e581c323e5015e44b80ab00ae11cc02c806114fe02845668123014604244924061801611cc0558f3701d24ee4331866b02463d5c7e38639159a41140838061038a2e044928f670116333202cc057093e225c055822900b2033453f8f370cc619946088689143e32ec242826a819b11bc051823080af08c4931805681970aa415783a3143d032614f86651efa275c0a791f116c902f62e3827b0016225c22e8acd055a0c845b280e9016a02ee05888ba817304d46b440b5804226b2059ce6d038e34c2056c52f13290146028801d015901460288ab6815b02b455c40afa61e052a056c5ad266201dc42180c7015a05748348ab6815b053c08186ef0cca008494b89568007000c19440a780060cb2051c003216d02860018c26812f000c836408b80063cca042c0030b89020e45d82f280ff1654129407d9c2637742288e1080e300442d9405382be05a40b784c7056e14f47ec830526d24dcc536807100a501de225806a80e316f42dd822326fe48d2037c20f055e199a02dc44700d5013e7ea8211005d013633286cd0a2608b4054855d04e62752017c6f70d1e1bbc33d935d1fca203c9a1400b80160084017806b009a013c02d80c7029e03240418887133a4974081405b809e0134037800a809f02b4066804d02ba040c377866501560be4119404d809e0134017806b0016016c9278ab308563e740a1404d80ee048c02d802f00fe013494880711f0a0074507404d805e01ac005807f00423e141e289391f9a0132038c02f00fe01dc005805b0bd64a447c180710a6222e203bc07100b600bc03f800b009e008440888450ff200447c2924f110e209c051887a80e300bc0359263001500be017844b00b7016c403406f8022110c5aa405b8022002a017c00b22be00bc21a887a805f00bc005805b00de01c483c807680e301bc005802f06a20084987807100ef4c8c7bf859700ee4a4421a8a0080e3166c1a4406f8016013c8af84351565016e220800b22be10d45a3402f804200bc21a8990805f457c005c0210016016c0378811039a02e403b802f12723314927899080df002c7c2800b0172016c005807700de2214413820f055e07047b180a900e20e2c43d406f801601bc5068431249e2802037c0772522016e027800b157a10c49278ab2805f3e14005c04f00162af4560843b028600bc55f80830a62235c009842f156500d6216806a805f) (ReplayFast.packedGroup 6 0x40e04481030bd246a408381050212428c21885e90076042c5628021039a17b410784c30076092486f85310cc623643378eb51ebe01b41128392821700840e6820f055e3d647af806d0ce2169c1f94109820e00ec0449147086204160838105063e17a48d485b10076040c044814b021214bc59441098bd216c48518051021200840e6929110f904262f485b12146014415783bd004250cc01b806d07e602dc04e8fcd00c1041e85185e90b62040c044801d0042041c0e684311329041e01d810700a22e0c948887e820f00ec0858431173d04162f485b1003a00ec08182490112008430c8105020e042408a92af039904562c9803b041e02cc0288b7717060abc096860109ea48aa085c43115864a44446410982962ea45cd89ab159611fc10780c51d29041e002814b0076041c2188ba2820f00d456281cd2522223a081cf850205041613b8ff68207022408185e90b62007408284311409041604481030bd216c4297843113cd040e00e83c314290406054808d80b201b41f94089878a02242f591a9004211cc0088a1c8113004403ac0cf000a000a032c619020211cc046806519220bd4a218f2d20f20f440818237082601d40448c9302261bd2081c4af096632e2080c1010c32326407b914b1da212bc2598cb92885040676a8a7301723262035c35d00d503fe1ad806a81fb0d6403540f986be01aa07bc36300d503d61bb806a81e70d9403540f186de01aa077c37300d50396220806a81830d5403540b986ea01aa059c43500d50206199806a80f310e4035400b81e6002a036c4710015019e237800a80bb03bc5b3401580ba005429980b880bb02e400dc52f00f100662f4801903423c5a00cc61907f63e1401085e9003a00ec7bf8f17214606a493e856d0ade067c0cc8cd10062508405b83f1213a01b400c801b013a0e5c2e1849d0266017415482930372059c1c98411024a020202ec13307f600ec24e805d01ca193c3f584051b4501761fd849d00160ec4033805d016603047388e7308a237b2060c133038e137c6c98cfe80bb04cc24e80c100ba394a075c4051ba1039607284f7080210146ed40679dc2375c08e806681cb10046d940df82aa02d206cc52f015501ee137806a807700ec03d830e8123118c035407b8aa60b242a485df048615bc9bf85c301b2126403d8f0d0ada0fc4048403ba28600ec70780ca805f440c01740838106073206cd1430022000c06f805505963b3406784c300423adc06c848b001602e405a8eb30156028405e83cf009a083c97580e9055643b206fd1430022032a06cd14301b103362ca8258814f02ac04f828f014101e6197800280ab0a8c03c80a70016037402a806b065e000c10485f126d648ec066832502620b9c08a811d0a4a14f406785171bed037615189d700f10326297807680f301542f882d080ab008403c8c8900aa26ea03cca2f01be0afc77b891f00ab037c0a781b5035a0cbc0018dff18f209b40d780551576032411c80790a5e02e203cc2330cc614bc7e380bd0bf6013202ac0df035a06d40a7832f1bfe31e413681af00aa000c005852f01b90156179807900aa0ad407840df8546082491d40dd814201dc05e86c10099036600880d78a5e000a006c58b0d8e2c6c38140038006003204fc003013d034600182f0819f000c0a440cd800604aa065c003046103260018e1e818f000c9a840bf80062c7205ec00313e102e60018980816b000c59340ab80062a92051c003166d028600188688133000c448408f80062482045c00311b9021e001892c80f3000c50c407780062d1202ac0031749013e0018b6a809b000c529404180062132012c0031139005e0018910802b000c45640058a2e01aa001c0c7000600840028011002e005403c8ad900d610cc02a401580063e7403c4003800a022c012804d002a0c1c02680050042074c02680792126040c045800500f20104001804e809b01e48348076800b001403b9263011601e42d680c702d2001c00a818b0099001603b9263011604cc01280c702d2364c1038351002a06ec7208e330322067c70c8c6b03d64094043800480b30f4c005404f804a022c0478059048e013c7ca408f804a03aa014c0210051022e03c80771fa601e403b9069011611241a5408b80f2009419780770066228c828407981160cbc03c408b804a095c03c926300ed01e603c85ad0dd2378203cc0111001016601288cc809f1bbc332804e80ab0094131404d804a04e2017cebd00d50096297807900b200bc012829f02ba004c4eb804d153610bc54f404d81a200960ae807900b2004c012802f009a2aec01080551492228c1f040558016057408186ef0d6e01e402c801300aa260c4bb831910150136063814f0026062c5538a291536436c4aa82a513ae10c454f4025805e00846e78955004a0154514402f809a0f6c017404d809a01e426b85ad00b20b3c003808b07c22922045c02f059e009626b8024805f0134017836b00f2016452a829f13ae01e426b85ad00b20b3c0038b291672057410e85870b5e1bdc793886a809b013402ac15d018e24dc081404d805e013401083db13050136167807909ae16b402c8007004229ac0e6402f859e0dac03c84d70b5a01640038fdf0dda1bdc77f868f009a453423b802f00aa00840e68c4b12ed01569ae8121067500be7ef8211005e))) (q (q (ReplayFast.packedGroup 6 0x137427e40d38776480c38187050cca19cc7b080d326c10356157820f2366379461c87030cca3f72068c065070d028602880a10ae902e62188976816f02dc05c80ff193902de64f80f71db9015e02b80b713e5033e23c84830059032e00e88748193022408e8964818f0034003834f20160f541f84019803220fa04fc019013d015e00c80568183006425340bf80321faa001c6dd000502f600c8392817700644de40b7803233ba05ac0191b2502ce6d78002816300640b340af80320aca055c5b10005029e6208002814b076400140a38032214a050c0192865026e8d48002813347bc00140979ffe000a047cf7f0005022e7a98002811317ac00140878b3a000a03ec59b000501e62cc800280ef006456240518032014203ac019028501c600c895480db0064550406780320b32031c01912b9016e00c88da80ab006446940538006457c057404f9ffa000a026c01902650106001915f008200c40724041803a203201fc5e9000500f637980028073000c036805907e20c5c36e4037a132000a016c037000e00b201bc0e501b500ce006800726420bfa016c0b300b62df200ec02d01b610c400e402d803a0fec0168031882e000a016c0b3003b000c00e802d00223e144fd401d805a0064001814300624a4400e805c8063000c00e825c805b0084001802d01b6457c00c80032286050c4c28b51006600c401ac271000500ce001802d01b60cac00c80030286450c5a8898500634a444fa402d805a00bc01d8b50805b23ac001802d005e3e144fa402fa49e000a016c0190006050c09490f30d0e3bfc1d040259f0a000a011c1bf039900668518002802f005c06080f11939005e64d80f71db500560069421014a0fca006c0030b763c5c00380150aaa005c0d0800c802f000c2dd80150aaa3c5c0d08024802b000c85184730266001c0369143066e00541f78022802b000c01083bd002e16ec7a985990ad63c5c8a1806d08e6001c85181a90d32005406a802f1b5200c400c80b7029602740018051003a04cc2e1852d03724ab4154802d0246431a016c33700fa00b45bb890b02a60732016c037048d005e00185bb1ea615b400b4025800616ec7a98599000e330a00bc0170006428c239813307de01b40039143066e006c011c6190056019404981130112038c03a401b886e000a00bc003000e0fc42dd8021002e1a6400a8f530b3200bc25e87f0802f000c2dd8f16802b000c0cf8f530b3200ba008c01d000500360018f530b320242001c00d065e000a006c003001a001c8348011002a14cc0168016802b00340038003002202d401a80a2800700cc0108003002a009401d80030192006c00183a5004500ce01f80ca8037000c00d80d8805b00d404740298b1a173c23b848300c10096297804c80370034012906900350096038800d00370374065400d801a032c0088032801b00fc01c8025001a06ec01d801b007a4124001852f017e01dc1568021002a00a409d802d275e0a443448151024e1be47f2403d80360094006803b029e05a4001852f017e01dc043802d855a0154108822d0276029c99d86630e06019c0d68097025e155c01680df019d006e02a801a804b0154012801b803602aa012c025209200f2012c03b029e0284012852f0082000c00a84c700c64cec0a680ce807b008c001400d80aa00fc006803980360132006c03b001a01dc027852f0082000c00a81f500490036006803f017e031c29780410006005400880632092036c067814f26b61b1a006c00d0042005401c852f000607d40088098807302ac1568039014100360068015007a0106297800302e2412201ec0ab04ea0282006c211001a000c29780ab055a109405a808b019e0d4c03c400d873200341568040801b0f340068063019d00e607480ba80671084299829c805302fc05880a08027083c2c78600800f004c9278006804714bc05040138046421c01190790066493c00985b304f200f2011c033249e004c1e88023209200441f88039005200f609980d11c82014c07782790266034471e402380660fbc01e84eb004615ac26584c510be0d2201ec0bd01360fbc01e8264817b00cc1a283ef09cd00ce834924f0066032a04fcac91eea274a009c0132736004c04f939f20b9027e6aa80139f02004c065408b8b16130c07640899b2a365c2288d58810f008400a4075996e32cc62b406b80d6394472c80f318d101ae03a80f900d631aa03acc6501ea3952032c0531ffa01d2029c07500a6022ca218089013e021c05e819500c902f62f790e4813f021c1e3408b80a60c8c003c0cb01ba001a029c08700ea022c0018075010e014c8aa408b89ae50f46ad9369056d022628785491489021e18e80cb070201d410380dd010e06940d5818904f1021e1e280dd00ea0c7c1bd84d1062e0e040ad808707e6026c099823711de09e2043c2070b76439203ac03b00de040c03a80c9000501d601d832f00ee14cc043406f820602240378075063a035c051407580de040c044807501460cbc299808e80df040c044806f013e01d419780bd0a6616cc04540bd8b6602aa04fc103063a032c0378103013e0374055409f82060c7406b406f820602240378105063a000c065852f059e001c05e80b5013e05d40f1804c820b02241e3406f804202241e3810301120c7400182cf002a1374297809f00dd) (ReplayFast.packedGroup 6 0x2c16b802f001a00040e6800f087a2612007c4310399003604480ab0061002e0008040800f000400e8878800b0abc7b086630cca3bfc3378689240646cc16982d500120eec0134003800201d42158050800300fc04b800100263e74000c00300020f1c00a40038002037401f801b0aa900060008033000e005c0898003000a01ac0328092800f001c000834d000e002c01d83370002005c001800500d600ac0328e5b1cae11446f54005800e002c01d83370022000405080bf016a033c04080051de5000e01d80110002002c00b8007000601ec05f80050169000600b800d01b60fcc003803f0116021ca1083f1001600ac01d83370ad60004007811f0a5a0a24042400f801a036c31e83f1062e0fcc04e801f007e022c005802b0ad600040db852c80170004007800b00c1003e00b800702360294661800f0125005e06d800d07e20fcc06f80ae802b00fc00b400180760002001c33700f602840678ef31dde03f465b4001804a0004001849f0099000e00184310001000e0038001093e000c19b808d284200fc04b80c700ce014405d814b122604b401e8e491c8613dc70b4003800600040338007002a0064722801b1225006600c80028037003401f83810059000e01f8007011601e40018091002f03742aa40038002127c1e34001800202f400b80390036001c2398ea9000600fc045856d00f2427431e80c100ca395403480b1022e34dc07d8e048037000405e8017007200fc003808b016615b4a10909d00ca0e040494017800202f4239803f006e000405e8013807e022c059856d015e4272000c067000e004c014801b009e052c00b80110001005e239810d002e0fe45398204802f013c01980af002d006e008804f0036001c014801300ce052c1a680010166005c9e38065194203dc7704001804201441798a0316fa07346408b7725ea000402f931123f20354069401b800e004c01c801116ee14c400d890a8053001c00990690052010c01c85008087003401f803781be00b604d83f08053019c006803f000e022c2b683f307e2508406c8065070205f2009c067007e001c0098029001a00b4a108048805b003401f808b0ada0fc41bd8065005900a60098067007e001c006808b0ada01e41f883f300660194014402d81d63b82014cee1284203aa00bd3c7002d000e01f8007288640bc00140138026035c0098067009e043401480df006629cc05b4029801a013c00383f100b20cdc06382e2802700e4204803900ce08a401b8047002600b424180291c8e1c0c33280e1008500b60169069077d004e0068039007e039c00980a90093026c1f940478072018404680e70152004a01cc03f279100de23b8229000e0cdc01b8039013d00de003833705e64ce423b822900ce00dc2c685cf00731c0c3328101008500de003803f005a286c8348097173e031c5d180150986031406683fd1b99006683480570a5e028a009ce45010500260008535006a0022007c0c701a1002601280a700220c1a000c0210012000400880630a5e01c2004c02f00120abc29a803f0a9a02541e340098002008429a802f0022497c0e68431015a02e2000c009002613ec27a80010986083c124858b09de003c2e4824b00321b94359840b008d006601f805b000e014401c83cf069a01bc6eb400f8012003c381820f0ce200bc1748050801f0004004858b041e130c37286651ec202a402d800700a20f3c04640098026012400480010986083c29b85390b160abc06493610186003c02584770d121b941e4840701c601f420e40138012000410785370a7200647a58aaf0025006600480010986083c29a803700da0aa415a852f0032211c02a403980a20f3c1e58075011a00e4a1083fd07fe375a036c58b049e19c433a86e50d9e0f2427e833100da0ff4028406fa8420232036c09908ee076a02dc0750796011a01bc0010986083c2c584ef0a6a016c03a800d011e15b41f8806f20ca00da02dc02f00a20f2c372867100fd0026298800180220024000853300d9011e017805080130044000820f0b16011c27c800926c2016c7a686d300e644ec203929125da21fc003887280e7000402d8f4d2531016e000800926c20abc345882280130abc0044047855e083c7a580098ce219cc332868b24a9000629a80010022029c02d4001841e14e42c582af01d2011c000800900e650b478e867302b21a2c32283b905a503a629a80ed01d201f4157820f0a6e14e42c580c91e964d8427c80c3001e11dc02586890dca0f2420e40ed841e14dc29c853501d9003e61c800f227503b600882af014e1cec0648f5e81d30044053890c81c714c429a80512522029c3fb40c98ce61a2c025c2d5001e0b4a009c4c3041e0abc2c58013049e19d433986cf0d1613f4169804b001d025627783c5069a0094010808f0ad600fc29a85290a9e3bdc06e81450232043c0648095073d037e06c800d07e6036e2b6808e81b30c5c003804f069e036c1c080d8807b066401e40dd834200f206dc0af062e41a488c83c5009902be00880ae81b3013406bc11118fd02be01083ed001a287201ac03d006a14bc29888b5007a00d426b80af040e14bc26b80d7030200f401a8021137224d475085f681af00f410380350a5e0ab40c089b881ab05ec0f789d081a7130c06a80d302a6083c2c7800f0092012ca1686750d9e)) (q (ReplayFast.packedGroup 3 0x2ea45d18021001600940298a2307962d0c18885411135000e0018425009e00bc009814a8007000c010800a800708a4001804f001d000600880771736002c00080050069004e0108002800f008400340018002008a007c001019500260008b68800f013c00080030196023c03e80450295000e007800b00060004003400381ca0004001800f007600fc00580ab002601440048b51087a2df4931816c8027000401f80ab006211a2003c03b00ea00240034003801e00fc008800b015600ec0008003001201742158b82801f003c0008025002227ec01f80ab08562812007c03b0a5e009401a89f2801300246ba400b8002) (ReplayFast.packedGroup 0 0x2780130042001c00680030076000400880030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29050 : (runProg 6 (evenMask 217) (s29050,get4 s29050 0) p29050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h64 h78 h79 h84 h102 h108 h116 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u76 := (R u12 Z546 12)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4936 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5473,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u44 Z2194 44),(R Z6566 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3341,(R Z7368 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),(R Z5027 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5576,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2409,Z6824,Z2409,Z2409⟩,⟨Z3596,(R Z7592 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z673 u30 30),Z5268,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1701 65),Z5686,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z6943,Z2652,Z2652⟩,Z3881⟩,⟨⟨(R Z941 u20 20),(R Z5371 u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1857,Z5805,Z1857,Z1857⟩,⟨Z3018,(R Z7128 u28 28),Z3018,Z3018⟩,Z4387⟩⟩,⟨⟨⟨Z35,(R (R Z4955 u78 78) u102 102),Z35,Z35⟩,⟨(R u121 Z1277 121),Z5498,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2240 u108 108),Z6731,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3424,Z7427,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z422 65),(R Z5197 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1539 126),(R Z5602 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2459 44),(R Z6854 u116 116),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3670,Z7679,Z3670,Z3670⟩⟩,⟨⟨Z758,Z5296,Z758,Z758⟩,⟨Z1754,(R Z5718 u102 102),Z1754,Z1754⟩,⟨(R u117 Z2757 117),Z6983,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4099 u78 78)⟩,⟨⟨(R u84 Z1013 84),Z5396,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1931,Z5845,Z1931,Z1931⟩,⟨(R u121 Z3056 121),Z7193,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4471 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4980 u78 78) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1337,Z5526,Z1337,Z1337⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6753,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3472,(R (R Z7451 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z5221,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨Z1586,Z5630,Z1586,Z1586⟩,⟨Z2507,Z6888,Z2507,Z2507⟩,⟨Z3753,(R Z7738 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u65 Z845 65),Z5326,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1794,(R Z5745 u102 102),Z1794,Z1794⟩,⟨(R u120 Z2856 120),Z7037,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4247⟩,⟨⟨(R u54 Z1080 54),Z5424,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2053 u56 56),(R Z6022 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3206 126),Z7241,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4567⟩⟩,⟨⟨⟨Z268,(R (R Z5004 u78 78) u102 102),Z268,Z268⟩,⟨Z1390,Z5549,Z1390,Z1390⟩,⟨Z2330,Z6784,Z2330,Z2330⟩,⟨Z3550,Z7503,Z3550,Z3550⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R Z5247 u102 102),(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨Z1649,(R Z5661 u102 102),Z1649,Z1649⟩,⟨(R u54 Z2579 54),Z6910,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3830,(R Z7780 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z897,Z5351,Z897,Z897⟩,⟨(R u44 Z1826 44),Z5773,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7070,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4311⟩,⟨⟨(R Z1125 u118 118),Z5448,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2128 121),Z6298,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),Z7296,(R u126 Z3291 126),(R u126 Z3291 126)⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4940 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u120 Z1223 120),Z5479,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2207,(R Z6622 u116 116),Z2207,Z2207⟩,⟨Z3359,Z7400,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z341 7),(R Z5034 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1475,Z5588,Z1475,Z1475⟩,⟨Z2428,Z6833,Z2428,Z2428⟩,⟨Z3615,Z7598,Z3615,Z3615⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5275,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨Z2658,Z6959,Z2658,Z2658⟩,Z3886⟩,⟨⟨(R u84 Z952 84),Z5375,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5818,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z3022 57),(R Z7134 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4419⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4959 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,(R Z5510 u102 102),Z1288,Z1288⟩,⟨(R u44 Z2245 44),Z6736,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3443,Z7436,Z3443,Z3443⟩⟩,⟨⟨Z440,Z5201,Z440,Z440⟩,⟨Z1553,Z5608,Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6861 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3696,(R Z7694 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z774,Z5305,Z774,Z774⟩,⟨(R Z1761 u102 102),(R Z5724 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6999 u28 28) u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4195⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5402,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u54 Z1943 54),Z5856,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z3060 121),Z7204,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4511⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4985 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1341,(R Z5533 u102 102),Z1341,Z1341⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6758,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3500,(R Z7459 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z531 79),Z5227,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u79 Z1595 79),Z5637,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3762,(R Z7745 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z853 65),Z5330,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5754,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u120 Z2914 120),(R Z7043 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4263⟩,⟨⟨(R u54 Z1089 54),Z5430,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨Z3231,(R Z7248 u28 28),Z3231,Z3231⟩,Z4599⟩⟩,⟨⟨⟨(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),(R (R Z5010 u78 78) u102 102),(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102),(R (R (R (R Z295 u69 69) u72 72) u78 78) u102 102)⟩,⟨Z1421,Z5553,Z1421,Z1421⟩,⟨(R Z2344 u125 125),Z6788,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3568,(R Z7520 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z609,Z5251,Z609,Z609⟩,⟨Z1657,Z5666,Z1657,Z1657⟩,⟨(R (R Z2608 u116 116) u118 118),Z6923,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3841,(R Z7801 u116 116),Z3841,Z3841⟩⟩,⟨⟨(R u84 Z903 84),Z5355,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1830,Z5782,Z1830,Z1830⟩,⟨(R u121 Z2953 121),Z7074,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4323⟩,⟨⟨(R u7 Z1132 7),(R Z5456 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6318,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7300,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4944 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1242 57),Z5486,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,Z6715,Z2232,Z2232⟩,⟨Z3376,Z7405,Z3376,Z3376⟩⟩,⟨⟨Z387,(R Z5040 u78 78),Z387,Z387⟩,⟨(R Z1495 u125 125),Z5592,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u79 Z2434 79),(R Z6841 u28 28),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3620,(R Z7641 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5283,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1729,Z5707,Z1729,Z1729⟩,⟨(R Z2663 u116 116),Z6965,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4067 u78 78)⟩,⟨⟨(R u84 Z998 84),Z5382,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1894 u53 53),Z5826,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3032 57),(R Z7150 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4435⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4966 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5515,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6741,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3449,Z7441,Z3449,Z3449⟩⟩,⟨⟨Z459,Z5208,Z459,Z459⟩,⟨Z1562,Z5616,Z1562,Z1562⟩,⟨Z2495,(R Z6867 u116 116),Z2495,Z2495⟩,⟨Z3715,(R Z7703 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u79 Z794 79),Z5314,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1765,(R Z5731 u102 102),Z1765,Z1765⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7009,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4211 u102 102)⟩,⟨⟨(R Z1049 u53 53),Z5410,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1987 7),Z5962,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7217 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4527 u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4991 u78 78) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1364 u28 28),(R Z5537 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z6768,Z2310,Z2310⟩,⟨Z3517,Z7469,Z3517,Z3517⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5234,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1614,Z5646,Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z6896,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3793,(R (R Z7752 u28 28) u116 116),Z3793,Z3793⟩⟩,⟨⟨Z873,Z5339,Z873,Z873⟩,⟨Z1818,Z5760,Z1818,Z1818⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7058 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z4275⟩,⟨⟨Z1103,Z5434,Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z6138,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7263 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4627⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5014 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1429 84),Z5564,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2380 126),Z6798,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,Z7546,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z638 79),(R Z5258 u102 102),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u1 Z1666 1),Z5673,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2614,(R Z6930 u116 116),Z2614,Z2614⟩,⟨Z3860,(R Z7825 u116 116),Z3860,Z3860⟩⟩,⟨⟨Z908,Z5361,Z908,Z908⟩,⟨Z1834,Z5791,Z1834,Z1834⟩,⟨(R u121 Z2961 121),Z7081,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4343⟩,⟨⟨(R u7 Z1141 7),(R Z5462 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2183 u108 108),Z6414,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7323,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,(R Z4925 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4951 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1270 121),Z5492,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2236 u108 108),Z6720,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3386,(R Z7421 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z405 1),(R Z5046 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1499 u125 125),(R Z5598 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u79 Z2443 79),(R (R Z6846 u28 28) u116 116),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3649,(R (R Z7650 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5290,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1741,(R Z5711 u102 102),Z1741,Z1741⟩,⟨Z2674,(R Z6972 u28 28),Z2674,Z2674⟩,(R Z4087 u78 78)⟩,⟨⟨(R u84 Z1004 84),Z5389,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1925,Z5837,Z1925,Z1925⟩,⟨(R u121 Z3046 121),Z7188,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4447⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4973 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1326,Z5522,Z1326,Z1326⟩,⟨(R u44 Z2253 44),Z6748,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3456,(R Z7446 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z5214,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1580,Z5623,Z1580,Z1580⟩,⟨(R Z2503 u108 108),Z6884,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3737,Z7724,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),Z5319,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R Z5737 u102 102),Z1789,Z1789⟩,⟨Z2843,Z7021,Z2843,Z2843⟩,Z4227⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5420 u102 102),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1996 7),Z5986,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),Z7230,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4551 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4996 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1381,Z5543,Z1381,Z1381⟩,⟨(R (R Z2320 u46 46) u61 61),Z6779,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,(R Z7481 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u12 Z551 12),Z5240,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5655 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2561 54),Z6902,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3821,(R Z7767 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R Z887 u20 20),Z5344,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,Z5767,Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R Z7066 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4287⟩,⟨⟨Z1110,Z5441,Z1110,Z1110⟩,⟨(R u121 Z2121 121),(R Z6194 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3258 u125 125),Z7280,(R Z3258 u125 125),(R Z3258 u125 125)⟩,Z4651⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5020 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1443 u76 76),Z5570,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2402,Z6818,Z2402,Z2402⟩,⟨Z3589,(R Z7588 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z653,(R Z5262 u102 102),Z653,Z653⟩,⟨(R u65 Z1694 65),Z5679,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,(R Z6936 u28 28),Z2626,Z2626⟩,Z3866⟩,⟨⟨Z917,(R Z5365 u102 102),Z917,Z917⟩,⟨(R u44 Z1838 44),Z5797,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4371⟩,⟨⟨(R u7 Z1148 7),Z5466,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u108 108),(R Z6542 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3326,(R Z7355 u28 28),Z3326,Z3326⟩,(R Z4929 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4937 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5474,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u44 Z2196 44),Z6590,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3351,(R Z7375 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z338 7),(R Z5028 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5580,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2413,Z6830,Z2413,Z2413⟩,⟨Z3609,(R Z7594 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5269,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5687,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z6944 u116 116),Z2655,Z2655⟩,Z3882⟩,⟨⟨(R Z942 u20 20),(R Z5372 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5806,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z3019 57),(R Z7129 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4391⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4956 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1279 121),Z5502,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z6732,Z2241,Z2241⟩,⟨Z3425,Z7428,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),Z5198,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),(R Z5603 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2461 44),Z6856,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3689,(R Z7688 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u12 Z770 12),Z5297,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1758,(R Z5719 u102 102),Z1758,Z1758⟩,⟨(R u117 Z2758 117),Z6987,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4115 u78 78)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5397,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u54 Z1934 54),Z5846,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z3057 121),Z7199,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4477⟩⟩,⟨⟨⟨Z87,(R Z4982 u78 78),Z87,Z87⟩,⟨Z1338,Z5530,Z1338,Z1338⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6754 u28 28),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3489,Z7454,Z3489,Z3489⟩⟩,⟨⟨Z493,Z5222,Z493,Z493⟩,⟨(R u79 Z1589 79),Z5632,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u57 Z2509 57),Z6889,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3754,(R (R Z7739 u28 28) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z847 65),Z5327,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,(R Z5746 u102 102),Z1799,Z1799⟩,⟨(R u117 Z2862 117),Z7038,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4251⟩,⟨⟨Z1082,Z5425,Z1082,Z1082⟩,⟨(R Z2055 u56 56),Z6054,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3209 126),Z7242,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4583⟩⟩,⟨⟨⟨Z269,(R (R Z5005 u78 78) u102 102),Z269,Z269⟩,⟨Z1391,Z5550,Z1391,Z1391⟩,⟨Z2332,Z6785,Z2332,Z2332⟩,⟨Z3563,(R Z7510 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z5248,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨Z1653,(R Z5662 u102 102),Z1653,Z1653⟩,⟨(R Z2584 u58 58),Z6914,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3833,Z7788,Z3833,Z3833⟩⟩,⟨⟨Z899,(R Z5352 u102 102),Z899,Z899⟩,⟨(R u44 Z1827 44),Z5774,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2949 121),Z7071,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4313⟩,⟨⟨(R Z1126 u118 118),Z5453,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2131,Z6306,Z2131,Z2131⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7297 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,Z4685⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4941 u78 78) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5480,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2215,(R Z6646 u116 116),Z2215,Z2215⟩,⟨Z3372,(R Z7401 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z342 7),(R Z5035 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1478,Z5589,Z1478,Z1478⟩,⟨Z2430,(R Z6837 u116 116),Z2430,Z2430⟩,⟨Z3616,(R Z7603 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5278,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1723,Z5696,Z1723,Z1723⟩,⟨(R Z2660 u116 116),(R Z6961 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4055 u78 78)⟩,⟨⟨Z958,Z5376,Z958,Z958⟩,⟨(R (R Z1870 u108 108) u116 116),Z5821,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z3029 57),(R (R Z7135 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4423⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4960 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1296,Z5511,Z1296,Z1296⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6737,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3445,Z7437,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z452 12),Z5202,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1554,Z5610,Z1554,Z1554⟩,⟨Z2482,Z6863,Z2482,Z2482⟩,⟨Z3708,(R (R Z7695 u28 28) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u12 Z775 12),Z5306,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1762,(R Z5725 u102 102),Z1762,Z1762⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7002,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4199⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5403,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1981 7),Z5862,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3069,Z7206,Z3069,Z3069⟩,(R Z4515 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4986 u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1358,(R Z5534 u102 102),Z1358,Z1358⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6759,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3501,Z7461,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z532 79),Z5228,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u79 Z1598 79),Z5638,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R (R Z7746 u28 28) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),Z5333,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u67 67),Z5755,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u120 Z2924 120),Z7044,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4267⟩,⟨⟨(R u54 Z1092 54),Z5431,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u57 Z2086 57),Z6122,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7255 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4615⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5011 u78 78) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u84 Z1422 84),Z5554,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2345 u125 125),(R Z6791 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3569,(R (R Z7529 u28 28) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R Z620 u15 15),Z5252,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1658,Z5670,Z1658,Z1658⟩,⟨(R Z2611 u118 118),Z6924,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3854,(R Z7806 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u84 Z904 84),Z5356,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,Z5788,Z1831,Z1831⟩,⟨(R u121 Z2955 121),Z7075,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4327 u102 102)⟩,⟨⟨(R u7 Z1135 7),(R Z5457 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2169,Z6338,Z2169,Z2169⟩,⟨(R u126 Z3302 126),(R Z7305 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4921 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4945 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1248 57),Z5487,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6716,Z2233,Z2233⟩,⟨Z3382,Z7408,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),(R Z5041 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1496 u125 125),Z5593,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u79 Z2437 79),(R Z6842 u28 28),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3635,(R Z7643 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5284,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1735,(R Z5708 u102 102),Z1735,Z1735⟩,⟨(R Z2664 u116 116),(R Z6969 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4071 u78 78)⟩,⟨⟨(R u84 Z999 84),Z5383,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1897 u53 53),Z5827,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3033 57),Z7158,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4439⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4968 u78 78) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5516,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2250 44),Z6742,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3451,(R Z7442 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z476,Z5209,Z476,Z476⟩,⟨Z1564,Z5617,Z1564,Z1564⟩,⟨Z2500,(R Z6872 u116 116),Z2500,Z2500⟩,⟨Z3718,Z7707,Z3718,Z3718⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),Z5315,(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨Z1773,(R Z5732 u102 102),Z1773,Z1773⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7016,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4215⟩,⟨⟨(R u117 Z1056 117),Z5411,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),Z5970,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3119 u116 116),Z7224,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4992 u78 78),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R Z1365 u28 28),(R Z5540 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6769 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z7471,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z547 12),(R Z5236 u102 102),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5652,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6898,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3795,(R Z7756 u28 28),Z3795,Z3795⟩⟩,⟨⟨Z882,Z5340,Z882,Z882⟩,⟨Z1819,Z5761,Z1819,Z1819⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7059,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4279⟩,⟨⟨Z1104,Z5436,Z1104,Z1104⟩,⟨(R u121 Z2115 121),(R Z6162 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3237 u61 61),Z7272,(R Z3237 u61 61),(R Z3237 u61 61)⟩,Z4643⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z5015 u78 78),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1431 84),Z5565,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2386 126),Z6800,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3575,Z7549,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z641 79),(R Z5259 u102 102),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u1 Z1672 1),Z5674,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6932,Z2619,Z2619⟩,⟨Z3861,(R Z7830 u116 116),Z3861,Z3861⟩⟩,⟨⟨Z909,Z5362,Z909,Z909⟩,⟨(R u44 Z1835 44),Z5794,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u121 Z2962 121),Z7083,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4347⟩,⟨⟨(R u7 Z1143 7),(R Z5463 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u108 108),Z6522,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3306 126),(R Z7343 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4926 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4952 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1271 121),Z5493,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2237 u108 108),Z6724,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3388,Z7423,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),(R Z5050 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1530 126),(R Z5599 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u79 Z2446 79),Z6848,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3651,Z7652,Z3651,Z3651⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5291,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1746,(R Z5712 u102 102),Z1746,Z1746⟩,⟨Z2680,Z6973,Z2680,Z2680⟩,(R Z4089 u78 78)⟩,⟨⟨(R u84 Z1007 84),Z5390,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u54 Z1927 54),Z5838,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z3047 121),Z7190,(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4977 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1328,Z5523,Z1328,Z1328⟩,⟨(R u44 Z2254 44),Z6749,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3458,(R Z7447 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z5215,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u79 Z1582 79),Z5624,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2504,Z6885,Z2504,Z2504⟩,⟨Z3739,(R Z7733 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z823 1),Z5320,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z5738 u102 102),Z1790,Z1790⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7025 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z4229⟩,⟨⟨Z1076,Z5421,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5990 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3202 126),Z7232,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4997 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1387,Z5544,Z1387,Z1387⟩,⟨(R Z2321 u61 61),Z6781,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3545,(R Z7486 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z5241,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1633,(R Z5656 u102 102),Z1633,Z1633⟩,⟨(R u54 Z2567 54),Z6903,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3823,Z7769,Z3823,Z3823⟩⟩,⟨⟨(R u84 Z891 84),Z5345,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u44 Z1823 44),Z5768,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u57 Z2941 57),Z7067,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4289⟩,⟨⟨Z1113,(R Z5443 u102 102),Z1113,Z1113⟩,⟨(R u121 Z2123 121),Z6198,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3259 u125 125),(R Z7290 u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩,Z4665⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5021 u78 78),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1447,Z5571,Z1447,Z1447⟩,⟨Z2403,(R Z6819 u28 28),Z2403,Z2403⟩,⟨Z3591,(R Z7589 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z654,(R Z5263 u102 102),Z654,Z654⟩,⟨(R u65 Z1695 65),Z5680,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6937,Z2632,Z2632⟩,Z3868⟩,⟨⟨Z935,(R Z5366 u102 102),Z935,Z935⟩,⟨Z1845,Z5800,Z1845,Z1845⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7107,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4377 u102 102)⟩,⟨⟨Z1182,Z5467,Z1182,Z1182⟩,⟨Z2189,(R Z6550 u28 28),Z2189,Z2189⟩,⟨Z3328,(R Z7359 u28 28),Z3328,Z3328⟩,(R Z4930 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4938 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1219 84),Z5475,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 Z2198 44),Z6602,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3353,(R Z7381 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z339 7),(R Z5029 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5586,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2415,Z6831,Z2415,Z2415⟩,⟨Z3613,(R (R Z7595 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5270,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5691,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z6951,Z2656,Z2656⟩,Z3883⟩,⟨⟨(R u84 Z945 84),Z5373,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1867 u116 116),Z5810,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3020 57),(R Z7130 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4399⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4957 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1280 121),Z5508,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2243 44),Z6733,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3427,Z7431,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z428 65),Z5199,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1544 126),(R Z5606 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2463,Z6857,Z2463,Z2463⟩,⟨Z3690,(R Z7689 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u12 Z771 12),Z5301,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1759 u102 102),(R Z5720 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u117 Z2761 117),(R Z6990 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4119 u78 78)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5398,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,Z5852,Z1937,Z1937⟩,⟨(R u121 Z3058 121),(R Z7200 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4479⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4983 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1339,Z5531,Z1339,Z1339⟩,⟨(R u44 Z2259 44),Z6755,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3491,Z7456,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z503 12),Z5223,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u79 Z1591 79),Z5633,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 Z2535 121),Z6890,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R Z7741 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z849 65),Z5328,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5752 u102 102),Z1805,Z1805⟩,⟨(R u120 Z2912 120),Z7039,(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z4255⟩,⟨⟨(R u54 Z1086 54),Z5426,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u120 Z2073 120),Z6110,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7245,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,Z4587⟩⟩,⟨⟨⟨Z270,(R (R Z5006 u78 78) u102 102),Z270,Z270⟩,⟨Z1392,Z5551,Z1392,Z1392⟩,⟨Z2336,Z6786,Z2336,Z2336⟩,⟨Z3564,Z7513,Z3564,Z3564⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z5249,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1654,Z5663,Z1654,Z1654⟩,⟨Z2596,Z6920,Z2596,Z2596⟩,⟨Z3835,(R Z7789 u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u84 Z901 84),Z5353,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1828,Z5777,Z1828,Z1828⟩,⟨(R u121 Z2951 121),(R Z7072 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4315⟩,⟨⟨(R Z1127 u118 118),(R Z5454 u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2136,(R Z6310 u28 28),Z2136,Z2136⟩,⟨(R u126 Z3293 126),Z7298,(R u126 Z3293 126),(R u126 Z3293 126)⟩,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4942 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1235,Z5481,Z1235,Z1235⟩,⟨Z2226,(R Z6702 u116 116),Z2226,Z2226⟩,⟨Z3373,Z7403,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z343 7),(R Z5036 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1481,Z5590,Z1481,Z1481⟩,⟨(R u79 Z2431 79),(R Z6839 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3618,Z7635,Z3618,Z3618⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5279,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1724,Z5697,Z1724,Z1724⟩,⟨(R Z2661 u116 116),Z6962,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4059 u78 78)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5380,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1871,Z5822,Z1871,Z1871⟩,⟨(R u57 Z3030 57),Z7146,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4964 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5512,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2247 44),(R Z6738 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3446,Z7438,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z453 12),Z5206,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1557,Z5611,Z1557,Z1557⟩,⟨Z2488,Z6864,Z2488,Z2488⟩,⟨Z3710,Z7697,Z3710,Z3710⟩⟩,⟨⟨(R u12 Z777 12),Z5312,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1763 u102 102),(R Z5726 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7004,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4203⟩,⟨⟨Z1023,Z5406,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5954,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7209,Z3071,Z3071⟩,(R Z4519 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4989 u78 78),Z141,Z141⟩,⟨(R Z1362 u28 28),(R Z5535 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,(R Z6762 u116 116),Z2295,Z2295⟩,⟨Z3505,Z7462,Z3505,Z3505⟩⟩,⟨⟨Z535,Z5229,Z535,Z535⟩,⟨(R Z1601 u87 87),Z5641,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6894,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3776,(R Z7749 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z856 65),Z5334,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5756,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z7051 u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,(R Z4269 u102 102)⟩,⟨⟨(R u54 Z1095 54),(R Z5432 u102 102),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2089 57),Z6126,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7258,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4619⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),(R Z5012 u78 78),(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102),(R (R (R (R Z297 u69 69) u72 72) u78 78) u102 102)⟩,⟨(R u84 Z1425 84),Z5558,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2346 u125 125),Z6794,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3570,Z7539,Z3570,Z3570⟩⟩,⟨⟨(R Z621 u15 15),Z5256,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1659,Z5671,Z1659,Z1659⟩,⟨(R (R Z2612 u116 116) u118 118),Z6925,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3858,(R Z7810 u116 116),Z3858,Z3858⟩⟩,⟨⟨(R u84 Z905 84),Z5357,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u44 Z1832 44),Z5789,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 Z2956 121),Z7076,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4331⟩,⟨⟨(R u7 Z1137 7),(R Z5458 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,(R Z6342 u116 116),Z2171,Z2171⟩,⟨(R u126 Z3303 126),Z7313,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4922 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4946 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1265 121),Z5488,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2234,Z6717,Z2234,Z2234⟩,⟨Z3384,(R Z7413 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),(R Z5042 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1497 u125 125),Z5596,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2439,(R Z6843 u28 28),Z2439,Z2439⟩,⟨Z3644,(R Z7645 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5285,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1738,(R Z5709 u102 102),Z1738,Z1738⟩,⟨Z2668,Z6970,Z2668,Z2668⟩,(R (R Z4079 u78 78) u102 102)⟩,⟨⟨(R u84 Z1001 84),Z5384,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1914 117),Z5830,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3034 57),(R Z7161 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4441⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4969 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1322,Z5519,Z1322,Z1322⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6745,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3452,(R Z7444 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z486,(R Z5211 u102 102),Z486,Z486⟩,⟨Z1566,Z5618,Z1566,Z1566⟩,⟨(R Z2501 u108 108),(R Z6876 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3733,Z7715,Z3733,Z3733⟩⟩,⟨⟨Z811,(R Z5316 u102 102),Z811,Z811⟩,⟨Z1787,(R Z5733 u102 102),Z1787,Z1787⟩,⟨Z2825,Z7019,Z2825,Z2825⟩,Z4219⟩,⟨⟨(R u117 Z1058 117),Z5417,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1992 7),Z5974,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u108 108),Z7227,(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4993 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1366 u28 28),(R Z5541 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6774,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3522,(R Z7472 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u12 Z548 12),Z5237,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5653 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6899 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3799,(R (R Z7761 u28 28) u116 116),Z3799,Z3799⟩⟩,⟨⟨Z884,(R Z5341 u102 102),Z884,Z884⟩,⟨(R u44 Z1820 44),Z5762,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z7060,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4283⟩,⟨⟨Z1105,Z5437,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6178,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3242,Z7275,Z3242,Z3242⟩,Z4647⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5016 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1435 84),Z5566,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6801,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3577,(R Z7568 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z644,(R Z5260 u102 102),Z644,Z644⟩,⟨(R u65 Z1689 65),Z5675,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z6934,Z2620,Z2620⟩,Z3863⟩,⟨⟨Z910,(R Z5363 u102 102),Z910,Z910⟩,⟨(R u44 Z1836 44),Z5795,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2963 121),Z7084,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4363⟩,⟨⟨(R u7 Z1145 7),Z5464,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2186 u108 108),(R Z6534 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3318,Z7348,Z3318,Z3318⟩,(R Z4927 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4953 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1274 121),Z5494,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2238 u108 108),Z6728,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3390,(R Z7424 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z418 65),(R Z5056 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1533 126),(R Z5600 u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2448 u103 103),Z6849,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3663,Z7655,Z3663,Z3663⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5292,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1752,(R Z5715 u102 102),Z1752,Z1752⟩,⟨(R (R Z2689 u20 20) u56 56),Z6975,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,(R Z4091 u78 78)⟩,⟨⟨(R u84 Z1008 84),Z5391,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1928,Z5841,Z1928,Z1928⟩,⟨(R u121 Z3048 121),Z7191,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4978 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1331,Z5524,Z1331,Z1331⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6750,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3470,(R Z7448 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z490 u76 76),Z5216,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1583,Z5625,Z1583,Z1583⟩,⟨(R Z2505 u108 108),Z6886,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3741,(R Z7734 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z840 65),Z5321,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z5741 u102 102),Z1791,Z1791⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7034 u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z4231⟩,⟨⟨Z1077,Z5422,Z1077,Z1077⟩,⟨Z2030,Z5994,Z2030,Z2030⟩,⟨(R u126 Z3203 126),Z7233,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4561⟩⟩,⟨⟨⟨Z247,(R Z5000 u78 78),Z247,Z247⟩,⟨Z1388,Z5545,Z1388,Z1388⟩,⟨Z2323,Z6782,Z2323,Z2323⟩,⟨Z3546,(R Z7491 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z5245,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1639,(R Z5657 u102 102),Z1639,Z1639⟩,⟨(R u54 Z2573 54),Z6905,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3824,Z7777,Z3824,Z3824⟩⟩,⟨⟨(R u84 Z892 84),Z5346,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1824,Z5769,Z1824,Z1824⟩,⟨(R u57 Z2946 57),Z7068,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4291⟩,⟨⟨Z1114,Z5444,Z1114,Z1114⟩,⟨(R u121 Z2125 121),Z6202,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3260 u125 125),Z7293,(R Z3260 u125 125),(R Z3260 u125 125)⟩,Z4667⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5022 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z5572,Z1461,Z1461⟩,⟨Z2404,Z6820,Z2404,Z2404⟩,⟨Z3593,(R Z7590 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z657,(R Z5266 u102 102),Z657,Z657⟩,⟨(R u65 Z1698 65),Z5681,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,Z6938,Z2637,Z2637⟩,Z3875⟩,⟨⟨(R Z938 u20 20),(R Z5367 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1848,Z5801,Z1848,Z1848⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7108 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4379 u102 102)⟩,⟨⟨Z1184,Z5471,Z1184,Z1184⟩,⟨(R u44 Z2191 44),(R Z6558 u28 28),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3333,(R (R Z7360 u28 28) u116 116),Z3333,Z3333⟩,(R Z4931 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4939 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5476,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2202,Z6618,Z2202,Z2202⟩,⟨Z3357,Z7399,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z340 7),(R Z5030 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5587 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2423 u15 15),Z6832,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3614,(R Z7596 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5271,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1706,Z5692,Z1706,Z1706⟩,⟨Z2657,(R Z6957 u116 116),Z2657,Z2657⟩,Z3885⟩,⟨⟨(R u84 Z947 84),Z5374,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5817,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z3021 57),(R Z7131 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4415⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4958 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1282,Z5509,Z1282,Z1282⟩,⟨(R u44 Z2244 44),Z6734,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3428,(R Z7434 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z436,Z5200,Z436,Z436⟩,⟨(R Z1547 u78 78),(R Z5607 u102 102),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u44 Z2472 44),Z6858,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3691,(R Z7690 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z772,Z5302,Z772,Z772⟩,⟨(R Z1760 u102 102),(R Z5723 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6992 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4191⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5401,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u54 Z1940 54),Z5855,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z3059 121),Z7203,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4984 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1340,(R Z5532 u102 102),Z1340,Z1340⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6757,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3498,Z7458,Z3498,Z3498⟩⟩,⟨⟨(R Z519 u15 15),(R Z5224 u102 102),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1592,Z5636,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6891 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3759,(R Z7743 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z851 65),(R Z5329 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5753,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u120 Z2913 120),Z7042,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4259⟩,⟨⟨Z1088,Z5429,Z1088,Z1088⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6114,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3211,(R Z7246 u116 116),Z3211,Z3211⟩,Z4595⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z5007 u78 78) u102 102),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1393,Z5552,Z1393,Z1393⟩,⟨(R Z2342 u125 125),Z6787,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3566,Z7517,Z3566,Z3566⟩⟩,⟨⟨Z599,Z5250,Z599,Z599⟩,⟨Z1656,Z5665,Z1656,Z1656⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6922 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3837,Z7798,Z3837,Z3837⟩⟩,⟨⟨(R u84 Z902 84),Z5354,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u44 Z1829 44),Z5778,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u121 Z2952 121),Z7073,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4319⟩,⟨⟨(R Z1128 u118 118),(R Z5455 u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 Z2151 44),Z6314,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3294 126),Z7299,(R u126 Z3294 126),(R u126 Z3294 126)⟩,Z4691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4943 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1239 57),Z5482,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z6713,Z2230,Z2230⟩,⟨Z3375,Z7404,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z344 7),(R Z5037 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1487,Z5591,Z1487,Z1487⟩,⟨Z2433,(R Z6840 u28 28),Z2433,Z2433⟩,⟨Z3619,Z7638,Z3619,Z3619⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5280,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1726,Z5701,Z1726,Z1726⟩,⟨(R Z2662 u116 116),Z6964,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4063 u78 78)⟩,⟨⟨(R u84 Z997 84),Z5381,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1893,Z5823,Z1893,Z1893⟩,⟨(R u57 Z3031 57),Z7147,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4431⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4965 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5514,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2248 44),Z6739,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3447,Z7439,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z456 12),Z5207,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1560,Z5615,Z1560,Z1560⟩,⟨Z2489,Z6866,Z2489,Z2489⟩,⟨Z3713,Z7700,Z3713,Z3713⟩⟩,⟨⟨(R Z782 u15 15),Z5313,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R Z1764 u102 102),(R Z5730 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7007 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4207⟩,⟨⟨(R Z1046 u53 53),Z5407,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1986 7),Z5958,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7210,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4990 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1363 u28 28),(R Z5536 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,Z6764,Z2308,Z2308⟩,⟨Z3506,(R Z7466 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z538 79),Z5233,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1606,Z5642,Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6895,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3789,(R Z7751 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z864,Z5338,Z864,Z864⟩,⟨(R (R Z1817 u67 67) u103 103),Z5759,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7055,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R Z4271 u102 102)⟩,⟨⟨(R Z1097 u30 30),Z5433,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2095 57),(R Z6130 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7262,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4623⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R Z5013 u78 78),(R (R (R Z298 u69 69) u78 78) u102 102),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨Z1427,Z5560,Z1427,Z1427⟩,⟨(R u126 Z2377 126),Z6795,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,Z7540,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z637 79),Z5257,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u1 Z1663 1),Z5672,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6926,Z2613,Z2613⟩,⟨Z3859,(R Z7815 u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u84 Z906 84),Z5358,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u44 Z1833 44),Z5790,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2957 121),(R Z7080 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4339⟩,⟨⟨(R u7 Z1139 7),(R Z5459 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R Z6362 u28 28),Z2180,Z2180⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7322 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R Z4924 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4950 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1268 121),Z5489,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2235,Z6719,Z2235,Z2235⟩,⟨Z3385,Z7414,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z398 1),(R Z5045 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1498 u125 125),Z5597,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u79 Z2440 79),(R Z6845 u28 28),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3645,(R Z7649 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5286,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1740,(R Z5710 u102 102),Z1740,Z1740⟩,⟨Z2669,Z6971,Z2669,Z2669⟩,(R Z4083 u78 78)⟩,⟨⟨(R u84 Z1002 84),Z5385,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5831,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z3045 121),(R Z7170 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4443⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4972 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1325,(R Z5521 u102 102),Z1325,Z1325⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6746 u116 116),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3454,(R Z7445 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z5213,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R Z1574 u15 15),Z5619,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2502 u108 108),(R Z6881 u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3735,Z7718,Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),Z5317,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5736 u102 102),Z1788,Z1788⟩,⟨Z2842,(R Z7020 u116 116),Z2842,Z2842⟩,Z4223⟩,⟨⟨(R u117 Z1067 117),Z5419,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1995 7),Z5978,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7229,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4995 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1369,Z5542,Z1369,Z1369⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6777 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3525,(R Z7477 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z5239,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5654 u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2560,Z6900,Z2560,Z2560⟩,⟨Z3800,(R (R Z7766 u28 28) u116 116),Z3800,Z3800⟩⟩,⟨⟨(R Z885 u20 20),Z5343,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1821,Z5766,Z1821,Z1821⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4285⟩,⟨⟨Z1107,Z5438,Z1107,Z1107⟩,⟨(R u121 Z2119 121),Z6190,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3255,(R Z7276 u116 116),Z3255,Z3255⟩,Z4649⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5019 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1438 84),Z5567,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩,⟨Z3579,(R Z7578 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z5261 u102 102),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u65 Z1692 65),Z5678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6935,Z2623,Z2623⟩,Z3864⟩,⟨⟨Z915,(R Z5364 u102 102),Z915,Z915⟩,⟨Z1837,Z5796,Z1837,Z1837⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7085 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4367⟩,⟨⟨(R u7 Z1146 7),Z5465,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z6538 u28 28),Z2187,Z2187⟩,⟨Z3323,(R Z7353 u28 28),Z3323,Z3323⟩,(R Z4928 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4954 u78 78),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1276 121),Z5497,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2239 u108 108),(R Z6729 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3422,Z7426,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z421 65),Z5196,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R Z5601 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,Z6851,Z2454,Z2454⟩,⟨Z3665,(R Z7658 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z754 79),Z5293,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1753,(R Z5716 u102 102),Z1753,Z1753⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6980 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,(R Z4095 u78 78)⟩,⟨⟨(R u84 Z1010 84),Z5395,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u54 Z1930 54),Z5842,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z3055 121),(R Z7192 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4469 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4979 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1336,Z5525,Z1336,Z1336⟩,⟨(R u44 Z2256 44),Z6752,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3471,(R Z7450 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z491 u78 78),Z5220,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u79 Z1585 79),Z5626,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2506 u108 108),Z6887,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3752,(R Z7736 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z843 65),Z5325,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1793,(R Z5742 u102 102),Z1793,Z1793⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7036 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z4235⟩,⟨⟨Z1079,Z5423,Z1079,Z1079⟩,⟨Z2052,Z5998,Z2052,Z2052⟩,⟨(R u126 Z3205 126),Z7240,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4563⟩⟩,⟨⟨⟨Z267,(R Z5001 u78 78),Z267,Z267⟩,⟨Z1389,Z5546,Z1389,Z1389⟩,⟨Z2326,(R Z6783 u28 28),Z2326,Z2326⟩,⟨Z3547,Z7501,Z3547,Z3547⟩⟩,⟨⟨(R u12 Z557 12),Z5246,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1643,(R Z5658 u102 102),Z1643,Z1643⟩,⟨Z2576,Z6906,Z2576,Z2576⟩,⟨Z3825,Z7779,Z3825,Z3825⟩⟩,⟨⟨(R u84 Z894 84),Z5350,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1825,Z5772,Z1825,Z1825⟩,⟨(R u57 Z2947 57),Z7069,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4307⟩,⟨⟨(R Z1124 u118 118),Z5445,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2126 121),Z6294,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3261 u125 125),Z7295,(R Z3261 u125 125),(R Z3261 u125 125)⟩,Z4671⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5023 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1464,Z5575,Z1464,Z1464⟩,⟨Z2407,Z6823,Z2407,Z2407⟩,⟨Z3595,(R Z7591 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z663,(R Z5267 u102 102),Z663,Z663⟩,⟨(R u65 Z1700 65),Z5685,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6939,Z2651,Z2651⟩,Z3880⟩,⟨⟨(R Z940 u20 20),(R Z5368 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1851,Z5802,Z1851,Z1851⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4383⟩,⟨⟨(R Z1203 u20 20),Z5472,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2193 44),(R (R Z6562 u28 28) u116 116),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3339,Z7363,Z3339,Z3339⟩,(R Z4935 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29050 ok29050)
