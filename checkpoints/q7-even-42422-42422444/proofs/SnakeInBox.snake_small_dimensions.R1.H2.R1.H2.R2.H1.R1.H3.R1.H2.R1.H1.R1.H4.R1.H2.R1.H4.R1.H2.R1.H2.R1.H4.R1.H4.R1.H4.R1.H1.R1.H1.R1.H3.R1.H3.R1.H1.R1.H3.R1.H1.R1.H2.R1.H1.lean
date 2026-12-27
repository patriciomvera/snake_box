import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s33246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 29140078338083) (lf 15033663546) (lf 29140078338083) (lf 29140078338083)) (node (lf 1646665) (lf 126452293746746) (lf 1646665) (lf 1646665)) (node (lf 132507192090855) (lf 16845717546) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 13490004101) (lf 1080963973643681803) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131661) (lf 8412535047308448284716) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353737) (lf 125358687682646) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577781975) (lf 855766401699463176) (lf 16577781975) (lf 16577781975))) (node (node (lf 936845489248239752) (lf 819740904289386520) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132503030833297) (lf 819754096684089396) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331803290) (lf 1080989269927788644) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211535) (lf 1071961174851829780) (lf 3211535) (lf 3211535))) (node (node (lf 10330573015638421454868) (lf 125354526933016) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105565935550638) (lf 125356540198966) (lf 105565935550638) (lf 105565935550638)) (node (lf 16577847527) (lf 16845537300) (lf 16577847527) (lf 16577847527)) (node (lf 3473729) (lf 792726998811541546) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597573) (lf 1053925882802143243) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 14362574934) (lf 15369347237) (lf 15369347237)) (node (lf 14027399367) (lf 12885934144) (lf 14027399367) (lf 14027399367)) (node (lf 16175194349) (lf 134701986283568) (lf 16175194349) (lf 16175194349))) (node (node (lf 1206988890464952330) (lf 13422362635) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 6936768500368374268044) (lf 981890283426283564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 16107962480) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 936853185225162760) (lf 2105581) (lf 2105581))) (node (node (lf 3556941843) (lf 7895981166252251250712) (lf 3556941843) (lf 3556941843)) (node (lf 12282405043) (lf 864790092957876276) (lf 12282405043) (lf 12282405043)) (node (lf 122610245099679) (lf 1053967665586847844) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178785) (lf 7674755344256643710998) (lf 3178785) (lf 3178785))) (node (node (lf 711654513434574986) (lf 1053965468308422680) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 1080987068085960758) (lf 4765294659) (lf 4765294659)) (node (lf 1892553) (lf 1130534358420930582) (lf 1892553) (lf 1892553)) (node (lf 3244369) (lf 13557547082) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 10470014987) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 117658214187094) (lf 11745419427) (lf 11745419427)) (node (lf 1053962173398212746) (lf 14631370824) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023669) (lf 16846274670) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 16107044871) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 131952938975276) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 16107159664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1157561459784024256) (lf 93467883945996) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1237015) (lf 7896026202248525037592) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 123159933517876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181492323) (lf 1103472077786349576) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 13556596768) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 1116976278928293912) (lf 2080595991) (lf 2080595991)) (node (lf 55530236715075) (lf 13422362682) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407411962027) (lf 16845881376) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391845) (lf 130855843250256) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 1080992563899269226) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966989007) (lf 119860190232648) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 1130514570432561222) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 125359358771207) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 8855464070661142249516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901719) (lf 1080981566769725526) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 9932374036) (lf 3514795) (lf 3514795))) (node (node (lf 118209782210711) (lf 1008911879848329240) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 1116992771199549494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 1103512759717183496) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424565) (lf 93469628776486) (lf 3424565) (lf 3424565))) (node (node (lf 1297071879269580816) (lf 100066027585590) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 98530627489893313900199942) (lf 15034171450) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574827) (lf 134701180977188) (lf 69826572574827) (lf 69826572574827)) (lf 3408241)))) (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 12886179904) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 109964048269376) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411994799) (lf 1130514568553513002) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7379382255801213173892) (lf 125351036928007) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351106279510458380) (lf 819749698637578284) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1008921229322158224) (lf 136353804124246) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 747672310840082440) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 963856092365504536) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 1035926877187293236) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825364418639) (lf 1117019166458445926) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 10066591766) (lf 3326223) (lf 3326223))) (node (node (lf 84122774184073) (lf 10201579544) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015575691422) (lf 136351656640566) (lf 105015575691422) (lf 105015575691422)) (node (lf 15503777959) (lf 1130496975025029142) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 11409227818) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 98966516621364) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 15436316774) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 9150548936441364922432) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177937) (lf 2056382) (lf 16175177937) (lf 16175177937))) (node (node (lf 702640716170477700) (lf 1053952273296474184) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709974640019669132) (lf 864785694911365164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 680005) (lf 128658162139236) (lf 680005) (lf 680005)) (node (lf 1941693) (lf 891787498916200456) (lf 1941693) (lf 1941693))) (node (node (lf 99516071190675) (lf 8855211858086892765208) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 1008916279773954100) (lf 12282388627) (lf 12282388627)) (node (lf 1008928926440472734) (lf 9150666050922397696102) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326241) (lf 7453250302382673575962) (lf 3326241) (lf 3326241))) (node (node (lf 103914386186389) (lf 8486529178191163850776) (lf 103914386186389) (lf 103914386186389)) (node (lf 13356277955) (lf 8855473083357955145782) (lf 13356277955) (lf 13356277955)) (node (lf 2040049) (lf 1130496975293464602) (lf 2040049) (lf 2040049)) (node (lf 3490133) (lf 108864805060676) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 819749693805658123) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 136354072854648) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 128656283091016) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 138002669486160) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 16644137080) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 9150548925446248644652) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631447) (lf 119861129756758) (lf 122609976631447) (lf 122609976631447)) (node (lf 3219847) (lf 792710506137124876) (lf 3219847) (lf 3219847))) (node (node (lf 47832447000599) (lf 9150404799263056248856) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 1117012566435889204) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772459235) (lf 1130500272620437512) (lf 15772459235) (lf 15772459235)) (node (lf 3375405) (lf 12751405088) (lf 3375405) (lf 3375405))) (node (node (lf 12819095707) (lf 11544002604) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 109959619084346) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224444023324234301610) (lf 138002668584992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539301) (lf 936856487383924804) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 12080021515) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 810742494819418156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1117015866312949832) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 1130534361642156102) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 131956428857456) (lf 2214731785) (lf 2214731785)) (node (lf 11216124835161333661712) (lf 8855473077860397006892) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 66526426882073) (lf 15034171518) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 93468420816916) (lf 3211529) (lf 3211529))) (node (node (lf 7896026205551489900678) (lf 8855301930079440338968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 172627285327898) (lf 7896071254737473241142) (lf 172627285327898) (lf 172627285327898)) (node (lf 15369543845) (lf 1130494775330652172) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 108862791794726) (lf 3408183) (lf 3408183))) (node (node (lf 3422855203) (lf 963870386285101110) (lf 3422855203) (lf 3422855203)) (node (lf 118210990497987) (lf 131956025983034) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129856897103) (lf 16443031590) (lf 62129856897103) (lf 62129856897103)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 1026926278626541632) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 117660629778496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317913600174) (lf 1130534359763107882) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 614411) (lf 136348770959418) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 963864884029112364) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898621072) (lf 15436824678) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 25233924184) (lf 108860778528776) (lf 25233924184) (lf 25233924184))) (node (node (lf 12013707411) (lf 1035913686403563544) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 105565196386356) (lf 3959857203) (lf 3959857203)) (node (lf 12913288357382309134366) (lf 1117024664016584816) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293463) (lf 111060741341206) (lf 3293463) (lf 3293463))) (node (node (lf 84122707067016) (lf 8634040080386325397528) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926222913568) (lf 8855401025763917086774) (lf 175926222913568) (lf 175926222913568)) (node (lf 16175128805) (lf 138001461198870) (lf 16175128805) (lf 16175128805)) (node (lf 3342663) (lf 909820589123387434) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 117658214293590) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1278078) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1117015865776078912) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 16845979722) (lf 16174948529) (lf 16174948529))) (node (node (lf 139271) (lf 1785995) (lf 139271) (lf 139271)) (node (lf 3288719399) (lf 8486403088396713525292) (lf 3288719399) (lf 3288719399)) (node (lf 5973254165) (lf 128658296356966) (lf 5973254165) (lf 5973254165)) (node (lf 210015244697694) (lf 999873890375893000) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 99516071190661) (lf 98966247473176) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347856932) (lf 15033860148) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101313232) (lf 1117021358905032810) (lf 15101313232) (lf 15101313232)) (node (lf 3309861) (lf 114359544709146) (lf 3309861) (lf 3309861))) (node (node (lf 103364630364308) (lf 1026904286380720152) (lf 103364630364308) (lf 103364630364308)) (node (lf 13624729795) (lf 1080963974583681078) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 1130512368456482842) (lf 1925227) (lf 1925227)) (node (lf 3342681) (lf 114362497499206) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074084997) (lf 11543085067) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 136354475507832) (lf 1368229) (lf 1368229)) (node (lf 5302214727) (lf 1008923977697640520) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 138004682752110) (lf 2056419) (lf 2056419))) (node (node (lf 1302663) (lf 126458468032614) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1080983768879988780) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 8486529212276024311894) (lf 135804653068439) (lf 135804653068439)) (node (lf 3285391) (lf 9395961868) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279848181766) (lf 1026904284635545624) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 8855473082258443518004) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007363) (lf 1103489669972656136) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 792723700276658212) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 12080873524) (lf 14966841503) (lf 14966841503)) (node (lf 1026930679425286276) (lf 15301640250) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726117) (lf 1130494776941264932) (lf 15906726117) (lf 15906726117)) (node (lf 3457383) (lf 108864402554950) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122313) (lf 100064886734902) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 981883686356418604) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 8855473093253559795784) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 1130534361910591562) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436088337) (lf 1117018061242564708) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 1080958477025542188) (lf 12953460911) (lf 12953460911)) (node (lf 66526426767385) (lf 1080990369036763238) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 12751896596) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 1008916277894905880) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 8855301946572114755638) (lf 12953559197) (lf 12953559197)) (node (lf 61029808365607) (lf 138001461116940) (lf 61029808365607) (lf 61029808365607)) (node (lf 3391803) (lf 122056931524646) (lf 3391803) (lf 3391803))) (node (node (lf 11476967587) (lf 1035927980323160118) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 15033417786) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826438324327) (lf 1130511269750145062) (lf 69826438324327) (lf 69826438324327)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 963853892201398296) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 119860190478408) (lf 99517413499043) (lf 99517413499043)) (node (lf 12101460473106039095304) (lf 126456722931776) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129856716849) (lf 1103489672657010736) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1663115) (lf 963875879145439243) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 1080958476085575724) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698602707) (lf 1785982) (lf 14698602707) (lf 14698602707)) (node (lf 2105595) (lf 122054918258696) (lf 2105595) (lf 2105595))) (node (node (lf 14161207443) (lf 85772108546072) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 8412580087702768582708) (lf 3691405347) (lf 3691405347)) (node (lf 123710025195679) (lf 8855473108646722584676) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 130851950936086) (lf 3195163) (lf 3195163))) (node (node (lf 10404224882845061103626) (lf 123159933288472) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140750441922748) (lf 1080983769551077430) (lf 140750441922748) (lf 140750441922748)) (node (lf 16712081639) (lf 1130517865746268182) (lf 16712081639) (lf 16712081639)) (node (lf 3195211) (lf 130853695766576) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 126454307315814) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1035945572509204566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 1035933475868033088) (lf 129207314800843) (lf 129207314800843)) (node (lf 974899) (lf 2056280) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 15301640203) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 15033794604) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 131957099724906) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018049) (lf 7453178237092054122508) (lf 17249018049) (lf 17249018049))) (node (node (lf 810733705035423890) (lf 9150395792063801491480) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 99517816152213) (lf 131953475846196) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859683) (lf 1130485978969063432) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 936839987327189024) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 8855491081263790243864) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1035933474257109050) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 137999849668640) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3277151) (lf 114362765934666) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 1035922481624170540) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 125354795581540) (lf 11879620745) (lf 11879620745)) (node (lf 7449731143) (lf 9150548940839411433544) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 134703328460868) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 131956025982983) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 1117015864433901612) (lf 35737416605713) (lf 35737416605713)) (node (lf 1108003719927611542) (lf 9150621006130030886998) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3350935) (lf 104463000600588) (lf 3350935) (lf 3350935))) (node (node (lf 100615985504407) (lf 7379562404179991855128) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220161190) (lf 12214288438) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8634112179769926238370) (lf 1103496267042521096) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260721) (lf 11006574628) (lf 3260721) (lf 3260721))) (node (node (lf 1297054836638023696) (lf 1053941279321047092) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1630279) (lf 16643981370) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 16845668388) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 936856480538820676) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205143286557491204) (lf 123157517262902) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053936882281627786) (lf 819749694074175532) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1513271052884099088) (lf 1053952272424058952) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986667575) (lf 1130534362313244752) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 1080992562758418538) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 7896026217641687826484) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 128657491214442) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 114359142055956) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346057) (lf 900803496814116888) (lf 48929945346057) (lf 48929945346057)) (node (lf 864795044384964764) (lf 900819989488533558) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 13208400242012121219110) (lf 1103472078591655956) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3350935) (lf 882796792335859750) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 109961632350266) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 1117018059967332410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324271) (lf 134701315194918) (lf 69826438324271) (lf 69826438324271)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 55528357404707) (lf 125354795368506) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453701) (lf 1080992560946430010) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090831) (lf 138001461362730) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268844169) (lf 109955995090955) (lf 10268844169) (lf 10268844169)) (node (lf 24741897609229) (lf 8486322023603420708908) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 126458199326806) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 675614716802023432) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 85772107989016) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 900818886352912436) (lf 12953460881) (lf 12953460881)) (node (lf 1126020317460381850) (lf 125359358984292) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244303) (lf 891794095985967124) (lf 3244303) (lf 3244303))) (node (node (lf 10330573011789929414664) (lf 126454038577176) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565935550622) (lf 126456051843126) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040911047) (lf 1130488178931875862) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 12752076842) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138823) (lf 1053925885017407512) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 1786012) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614601) (lf 8412679173491640680512) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194321) (lf 138000521166896) (lf 16175194321) (lf 16175194321))) (node (node (lf 95118293082253) (lf 963880280480464968) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 8486367059599694495788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 981902380672499858) (lf 16644833400) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105533) (lf 104462732165128) (lf 2105533) (lf 2105533))) (node (node (lf 3556974613) (lf 8412490000317058220056) (lf 3556974613) (lf 3556974613)) (node (lf 12148170915) (lf 109963242962996) (lf 12148170915) (lf 12148170915)) (node (lf 1008928926708973774) (lf 1080989263351119972) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211553) (lf 936831191771381782) (lf 3211553) (lf 3211553))) (node (node (lf 8043492070650799079562) (lf 1080987066072694808) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 8634103147273783115830) (lf 5033730115) (lf 5033730115)) (node (lf 1974501) (lf 137999044313114) (lf 1974501) (lf 1974501)) (node (lf 3260753) (lf 13960200272) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1409392645) (lf 10470121598) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 15034171548) (lf 12282290339) (lf 12282290339)) (node (lf 1053962173196812426) (lf 15034024008) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007267) (lf 138001864179780) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 16107044875) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 136350985551916) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 16644030584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 30238247673875) (lf 8412535036313332006936) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857884217955877012) (lf 1026940573888315444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7181459523) (lf 1103473177297993736) (lf 7181459523) (lf 7181459523)) (node (lf 3244331) (lf 13959299104) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 810742501396086828) (lf 6375596059) (lf 6375596059)) (node (lf 6778560579) (lf 123158724673594) (lf 6778560579) (lf 6778560579)) (node (lf 131407411765419) (lf 134703328296992) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424613) (lf 14898937944) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 94566456066055) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 128653330464874) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 1026943873765376072) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 1130517868967493702) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 125359359058020) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678124) (lf 9150611975841031946284) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5973401625) (lf 128657894621290) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 90169885884436) (lf 3547567) (lf 3547567))) (node (node (lf 6715326495144419672198) (lf 8412580072309605793816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439015923739) (lf 100064014319670) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603336999258325028) (lf 1130485979237498892) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473717) (lf 96768163708966) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 864791194482769974) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 125358956118074) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929871) (lf 1130534359360454692) (lf 62129856929871) (lf 62129856929871)) (lf 3441009)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 55528894275589) (lf 963875883843240000) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453641) (lf 7896107289032050409536) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317913796814) (lf 1130517867088445482) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 106507) (lf 125351036928011) (lf 106507) (lf 106507)) (node (lf 1351104630041640972) (lf 864785690750566444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080978823360086160) (lf 14362329174) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 206716307161176) (lf 7453250292487068925960) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570224147) (lf 119857237655576) (lf 5570224147) (lf 5570224147)) (node (lf 8855301943827497320592) (lf 1080962874132086836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825364418591) (lf 126458870612070) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162391) (lf 91269531746326) (lf 3162391) (lf 3162391))) (node (node (lf 84122707067016) (lf 1008923974476415000) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 12214845494) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 1130500273559961622) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227975) (lf 882809991978319914) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 10469457931) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 15704752234) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 963875881829974080) (lf 13490495625) (lf 13490495625)) (node (lf 16175177905) (lf 16443277380) (lf 16175177905) (lf 16175177905))) (node (node (lf 774698310208405636) (lf 1117002667811340360) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 109962706092076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 679957) (lf 131956697071716) (lf 679957) (lf 679957)) (node (lf 1153058959936815292) (lf 8191246156226359771144) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 99516339626131) (lf 9150359763266782461976) (lf 99516339626131) (lf 99516339626131)) (node (lf 819754100241744018) (lf 900818889976905780) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1004422578034032798) (lf 1117019159881777254) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178789) (lf 765696604954247194) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186381) (lf 8634103130781108699160) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 1035927978309894198) (lf 13624713411) (lf 13624713411)) (node (lf 1974473) (lf 1130500273828397082) (lf 1974473) (lf 1974473)) (node (lf 3359063) (lf 114362363281476) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 94561892663303) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 14631010430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 131954818023496) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 16845881432) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 123159664312331) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 123159933452332) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 1026943874704900182) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 12751831052) (lf 3227907) (lf 3227907))) (node (node (lf 47832447049751) (lf 819738703521300504) (lf 47832447049751) (lf 47832447049751)) (node (lf 1396180759362289702) (lf 1026943872423198772) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15369789635) (lf 16442785800) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 91270471270436) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 963864888726962220) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 14362001466) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224435015574619766954) (lf 16442392608) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3359079) (lf 107764890927172) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 1026919677798285319) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 7084360466799689891884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 123158725115976) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 1130517869235929162) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 136354475335800) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 1035922480751755308) (lf 11879702701) (lf 11879702701)) (node (lf 8120901705) (lf 1053967671760863332) (lf 8120901705) (lf 8120901705)) (node (lf 3227913) (lf 7453250299084138692628) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551422750854) (lf 9150449835259330035736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414162721943142426) (lf 8412580088802280210486) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003074083391570215076) (lf 1130496974353940492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424567) (lf 111061815083046) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 119858982518838) (lf 2886000675) (lf 2886000675)) (node (lf 118211393167559) (lf 125359358771258) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856897071) (lf 16845684774) (lf 62129856897071) (lf 62129856897071)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 85772108652568) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 1053947876390813760) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 14631305280) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317645164718) (lf 16443113520) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155211) (lf 8456192011) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 119858310627372) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 15705260138) (lf 1728595) (lf 1728595)) (node (lf 140754200477940) (lf 111059801817096) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14161191059) (lf 1053928084913078296) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 7896071253637961613364) (lf 3557187619) (lf 3557187619)) (node (lf 12913288357382309134366) (lf 131956428750960) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3326231) (lf 114359276273686) (lf 3326231) (lf 3326231))) (node (node (lf 10268885128) (lf 8855401009271242670104) (lf 10268885128) (lf 10268885128)) (node (lf 106115691421873) (lf 9150548930943806783542) (lf 106115691421873) (lf 106115691421873)) (node (lf 16711999717) (lf 1103489670912180246) (lf 16711999717) (lf 16711999717)) (node (lf 3408201) (lf 111062486171696) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597587) (lf 14631010443) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 119861130002518) (lf 56628540137507) (lf 56628540137507)) (node (lf 1486230763019452426) (lf 8634103152771341254720) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 141303419117745) (lf 16443375696) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 253969) (lf 1835015) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 8855337969871575646252) (lf 7449485359) (lf 7449485359)) (node (lf 565269) (lf 131956831289446) (lf 565269) (lf 565269)) (node (lf 210015244632158) (lf 1071931485487562760) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 99516339626117) (lf 7896017195049270280216) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347856916) (lf 125356405981236) (lf 169328347856916) (lf 169328347856916)) (node (lf 17181712606) (lf 1117024657439916144) (lf 17181712606) (lf 17181712606)) (node (lf 3162407) (lf 10335485978) (lf 3162407) (lf 3162407))) (node (node (lf 103364630364300) (lf 8855473066865280729112) (lf 103364630364300) (lf 103364630364300)) (node (lf 14161600707) (lf 900825483422728250) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 1130514567479771162) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162463) (lf 13288276038) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221568645) (lf 963864884028997643) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 1053967667600113764) (lf 11879637129) (lf 11879637129)) (node (lf 6375989323) (lf 8412679177889687191624) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1103490773510832196) (lf 2056403) (lf 2056403))) (node (node (lf 1433735) (lf 126458468065382) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 119858311184428) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951430) (lf 8855464093750886432854) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293443) (lf 130851279847436) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279781031942) (lf 1053925882802421784) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 1035926878798266420) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007331) (lf 1103490769484300296) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 12752027684) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749209) (lf 123157383184436) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026930679425286276) (lf 15435874362) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726061) (lf 1130496975964553252) (lf 15906726061) (lf 15906726061)) (node (lf 3359083) (lf 114361960693840) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9739988966106397196292) (lf 12214255623) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 8486313016404165951532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843434569) (lf 1035937873914544200) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800631) (lf 134704133767248) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 1053968765970890854) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 7084369478396991160372) (lf 16174686383) (lf 16174686383)) (node (lf 12691900403601495359512) (lf 126458467958886) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3178765) (lf 107762072190996) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346069) (lf 8633977029991542095896) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 109963377180726) (lf 12685058221) (lf 12685058221)) (node (lf 65428391780391) (lf 1130512367516958732) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440955) (lf 130853024677926) (lf 3440955) (lf 3440955))) (node (node (lf 12013838499) (lf 1053942378832674870) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1035953265466703930) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076833871) (lf 1130512369261789222) (lf 61030076833871) (lf 61030076833871)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 1026904284635267079) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 123158725361736) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455614661) (lf 128655746220096) (lf 114912455614661) (lf 114912455614661)) (node (lf 202317723713616) (lf 1130512369932877872) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1155085) (lf 119859653468224) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 94566456180780) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 15302656100) (lf 14430134467) (lf 14430134467)) (node (lf 2056429) (lf 130851011411976) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 6715389545532692463640) (lf 12013756563) (lf 12013756563)) (node (lf 3691405331) (lf 8486367063997741006900) (lf 3691405331) (lf 3691405331)) (node (lf 123710025162959) (lf 1035953267077333092) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244315) (lf 104463671689238) (lf 3244315) (lf 3244315))) (node (node (lf 1270031589404983306) (lf 119856969007128) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 140750441922736) (lf 119858982273078) (lf 140750441922736) (lf 140750441922736)) (node (lf 16175128777) (lf 134700241453078) (lf 16175128777) (lf 16175128777)) (node (lf 3342667) (lf 104465416519728) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 131951865233419) (lf 872488965) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1053959971018719318) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314768067) (lf 8855491103254022799424) (lf 129207314768067) (lf 129207314768067)) (node (lf 811091) (lf 16443490398) (lf 811091) (lf 811091))) (node (node (lf 647199) (lf 15435874315) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 125355869110316) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 136355146301546) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248952545) (lf 9395503116) (lf 17248952545) (lf 17248952545))) (node (node (lf 810731505810817156) (lf 810731504266543128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (node (lf 6913040483) (lf 1130488177992351752) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 909820588183601184) (lf 3309863) (lf 3309863))) (node (node (lf 2214846491) (lf 1053925884144992280) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1053947873035026490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407546245347) (lf 138000118136864) (lf 131407546245347) (lf 131407546245347)) (node (lf 3318163) (lf 13556711498) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 1053936877918584843) (lf 11074183301) (lf 11074183301)) (node (lf 1450149) (lf 1053968767111741542) (lf 1450149) (lf 1450149)) (node (lf 7449862223) (lf 963880279876485192) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 138001863344196) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 131956026204272) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 123156846067756) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553853078) (lf 1035945570495938646) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3416479) (lf 891789697939456012) (lf 3416479) (lf 3416479))) (node (node (lf 118208171548823) (lf 105563317338136) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974220161174) (lf 119858981716022) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876069) (lf 1130517864806744072) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 130852890460196) (lf 3309873) (lf 3309873))) (node (node (lf 1297071879269629976) (lf 1080962877085319220) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 56630151028807) (lf 1032250) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080994218402152620) (lf 138001461313572) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3285391) (lf 1071964470836396100) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143287027277830) (lf 1026920777309929479) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053937981793255562) (lf 7379517379178834346028) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396716465226540187664) (lf 1080973870188331080) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130791) (lf 134706147213400) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 1117021359777448042) (lf 11879456905) (lf 11879456905)) (node (lf 16174686381) (lf 981884786404933684) (lf 16174686381) (lf 16174686381)) (node (lf 120410684874907) (lf 131956026097776) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 9932832788) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 117657945423896) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691372719) (lf 117659958689846) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400238163494748198) (lf 1103473178103300116) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375425) (lf 891803991590617126) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 1278010) (lf 15235113123) (lf 15235113123)) (node (lf 8486466154191170060422) (lf 125352782102586) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438291535) (lf 1130525563401519142) (lf 69826438291535) (lf 69826438291535)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 128653330300986) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964805) (lf 128651317035066) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090799) (lf 1130511270018580522) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13490069641) (lf 475147) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 8633895976193365557292) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 128657222615126) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577650871) (lf 9127067656) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 900805697582202904) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 12080070708) (lf 16174817457) (lf 16174817457)) (node (lf 9224371956382669815962) (lf 1053968771675144294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 1071938082557329428) (lf 3260687) (lf 3260687))) (node (node (lf 10330573015638421454856) (lf 128653061865496) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105565935485086) (lf 128655075131446) (lf 105565935485086) (lf 105565935485086)) (node (lf 16040911015) (lf 137998775877654) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 111062083518506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 1116976279532273688) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 1835164) (lf 15369412773) (lf 15369412773)) (node (lf 13490512009) (lf 8486466149786613104704) (lf 13490512009) (lf 13490512009)) (node (lf 16175194289) (lf 1130525564072607792) (lf 16175194289) (lf 16175194289))) (node (node (lf 95118293049477) (lf 123158724673543) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 8633941012189639344172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 729171) (lf 1835134) (lf 729171) (lf 729171)) (node (lf 2007277) (lf 7674728314962298044424) (lf 2007277) (lf 2007277))) (node (node (lf 3556941829) (lf 8486276976612030644248) (lf 3556941829) (lf 3556941829)) (node (lf 12148170899) (lf 7896107282434980642868) (lf 12148170899) (lf 12148170899)) (node (lf 1008928926708973726) (lf 8855491124144743727206) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244321) (lf 91269800181786) (lf 3244321) (lf 3244321))) (node (node (lf 981871590588432522) (lf 1117015863091724312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 8855464076158700388406) (lf 5033746499) (lf 5033746499)) (node (lf 2040037) (lf 1130493676758532122) (lf 2040037) (lf 2040037)) (node (lf 3342673) (lf 1556568) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 810742500255236140) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 125358956576868) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 125357748158536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007251) (lf 138001998397510) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 16643981319) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 11543756844) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 123159933796438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3187075) (lf 765688908372852748) (lf 3187075) (lf 3187075))) (node (node (lf 47830433718291) (lf 8633895965198249279512) (lf 47830433718291) (lf 47830433718291)) (node (lf 1098981675319459988) (lf 1035947773143072820) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7181459491) (lf 1130496974085505032) (lf 7181459491) (lf 7181459491)) (node (lf 3260715) (lf 720928) (lf 3260715) (lf 3260715))) (node (node (lf 6375596055) (lf 819749700650844204) (lf 6375596055) (lf 6375596055)) (node (lf 6778593349) (lf 1035937872303685690) (lf 6778593349) (lf 6778593349)) (node (lf 9224444023324234498250) (lf 138001997414432) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457381) (lf 15972810840) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 94566456066059) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 1117024659453182064) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1053965471529648200) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 134703462678598) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 125359358771211) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 1026915281496997932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 131956429504624) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 738671708655091732) (lf 3383707) (lf 3383707))) (node (node (lf 7895918115861830975622) (lf 8486367048604578218008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 172627285393450) (lf 7379562420672666271798) (lf 172627285393450) (lf 172627285393450)) (node (lf 195719848296484) (lf 1130488178260787212) (lf 195719848296484) (lf 195719848296484)) (node (lf 3522869) (lf 12752044070) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 900819991501799478) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 126458467762234) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856929839) (lf 1130496976098770982) (lf 62129856929839) (lf 62129856929839)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 119859653607488) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964745) (lf 1008916280579260480) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080995317913796782) (lf 138000118513706) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 221195) (lf 131948912001031) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 900814488306401324) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 1835226) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 25233924214) (lf 12751798280) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659219) (lf 123155772538904) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 98964502691892) (lf 1466419) (lf 1466419)) (node (lf 1576312102153994270) (lf 1080992568462671978) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3227927) (lf 12751912982) (lf 3227927) (lf 3227927))) (node (node (lf 84122707067016) (lf 8412679151501408124952) (lf 84122707067016) (lf 84122707067016)) (node (lf 21475369008) (lf 8412679167994082541622) (lf 21475369008) (lf 21475369008)) (node (lf 131407143297191) (lf 16442900502) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 7453367404769078444074) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 10470121530) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 16107405424) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399305) (lf 1026940574693621824) (lf 14027399305) (lf 14027399305)) (node (lf 132507057660081) (lf 16443293766) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 774704907479523466) (lf 109960223506504) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 7896107278036934131756) (lf 1433647) (lf 1433647)) (node (lf 729157) (lf 136354743648356) (lf 729157) (lf 729157)) (node (lf 1720444884563640414) (lf 936823495189987336) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 86321931657349) (lf 774702707247513624) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 141302345490641) (lf 9150666053121420951658) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195173) (lf 12751945754) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 8855464059666025971736) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 8855491097756464660534) (lf 14161584323) (lf 14161584323)) (node (lf 2040009) (lf 16845586458) (lf 2040009) (lf 2040009)) (node (lf 3424599) (lf 13154058308) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9463472261) (lf 94561892663307) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 126458870857830) (lf 11879637157) (lf 11879637157)) (node (lf 6376005711) (lf 136352864600136) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 138003609010270) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 1026938369496236043) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1035947772606201900) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068487) (lf 1053965472469172310) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 111060070252556) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 10201022488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1396180759362289686) (lf 8855464075059188760628) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15369789603) (lf 16845438984) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 93469494558756) (lf 3440941) (lf 3440941))) (node (node (lf 12819095703) (lf 1080958479038808108) (lf 12819095703) (lf 12819095703)) (node (lf 125357748953282) (lf 1785914) (lf 125357748953282) (lf 125357748953282)) (node (lf 9224444022773874507946) (lf 16845045792) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3408231) (lf 1071964476205285444) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1368199) (lf 1116991672963498036) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 7379508371979579588652) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 9150611991234194735176) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 134703731114058) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 1080989262411497483) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 8855491092258906521644) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973286937) (lf 125358956331108) (lf 5973286937) (lf 5973286937)) (node (lf 3260681) (lf 96766955749396) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 8486367065097252634678) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 1130500272888872972) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 114360350015526) (lf 3522871) (lf 3522871))) (node (node (lf 3422871587) (lf 123157517402166) (lf 3422871587) (lf 3422871587)) (node (lf 127008023060679) (lf 128657893703738) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574799) (lf 138001461329958) (lf 69826572574799) (lf 69826572574799)) (lf 3473779)))) (node (node (node (node (lf 548899) (lf 10200743943) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 13423050824) (lf 12148056227) (lf 12148056227)) (node (lf 48933703852041) (lf 15033958464) (lf 48933703852041) (lf 48933703852041)) (node (lf 1076488969238724782) (lf 16845766704) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269899) (lf 900825483422728203) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1035922479140782124) (lf 95119232770189) (lf 95119232770189)) (node (lf 712787) (lf 16107913328) (lf 712787) (lf 712787)) (node (lf 2056427) (lf 114358336749576) (lf 2056427) (lf 2056427))) (node (node (lf 10403111059) (lf 1080949682677350424) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 981890283963154484) (lf 3557187603) (lf 3557187603)) (node (lf 123710025195735) (lf 136354475262072) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490073) (lf 10067050518) (lf 3490073) (lf 3490073))) (node (node (lf 10268868744) (lf 9150548914451132366872) (lf 10268868744) (lf 10268868744)) (node (lf 106115624304816) (lf 963870384271835190) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504023753) (lf 1130512368188047382) (lf 15504023753) (lf 15504023753)) (node (lf 3457353) (lf 114361021104176) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 15033663627) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 123159664885846) (lf 56628540203047) (lf 56628540203047)) (node (lf 1486246156383641610) (lf 1026926276613275712) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 9445818464107209818288) (lf 16846028880) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 647185) (lf 1835019) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 900814491930394668) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257321074708) (lf 136354877866086) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17249018097) (lf 81373255860236) (lf 17249018097) (lf 17249018097))) (node (node (lf 6641530511650192507012) (lf 8486313005409049673752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347742228) (lf 126455917625396) (lf 169328347742228) (lf 169328347742228)) (node (lf 140752589668560) (lf 1103458883646619656) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211559) (lf 891797394520850458) (lf 3211559) (lf 3211559))) (node (node (lf 846763051944411276) (lf 9150620972045170425880) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 12885426234) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 1130517866014703642) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3211615) (lf 122059079008326) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10000375941) (lf 119858310512647) (lf 10000375941) (lf 10000375941)) (node (lf 1450151) (lf 1080989265364385892) (lf 1450151) (lf 1450151)) (node (lf 7449731147) (lf 8634040106774604464200) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 1103492972534120516) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 128657491050503) (lf 1695879) (lf 1695879)) (node (lf 62125695688749) (lf 1026943871886327852) (lf 62125695688749) (lf 62125695688749)) (node (lf 999917328870719638) (lf 1026938371241181270) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3318163) (lf 882809989965053964) (lf 3318163) (lf 3318163))) (node (node (lf 100615582834835) (lf 1080947480969297944) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 1080962875072053300) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772442819) (lf 1103492968507588616) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 111061680865316) (lf 3211569) (lf 3211569))) (node (node (lf 35736342700049) (lf 1026919681556774964) (lf 35736342700049) (lf 35736342700049)) (node (lf 125357547602052) (lf 15704342586) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177957) (lf 1130500274499485732) (lf 16175177957) (lf 16175177957)) (node (lf 3391851) (lf 130854635290712) (lf 3391851) (lf 3391851)))) (node (node (node (lf 79791760533807327459983364) (lf 12214255627) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 8855247897879028072492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513254010252492816) (lf 8855491107652069310536) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798679) (lf 138002668650576) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 1080990361923141639) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 7379517383576880857140) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066955) (lf 1080992568060018794) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 108861583835156) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768329) (lf 8855337958876459368472) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058205) (lf 8486403093894271664182) (lf 12685058205) (lf 12685058205)) (node (lf 61029808136231) (lf 1130517865075179532) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473723) (lf 882809991709884454) (lf 3473723) (lf 3473723))) (node (node (lf 15235063971) (lf 1080963976596946998) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 1053967664244621370) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076833839) (lf 1130514568285077542) (lf 61030076833839) (lf 61030076833839)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 1026904287253135384) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 1035937875927810120) (lf 12148121765) (lf 12148121765)) (node (lf 13490512069) (lf 131954281152576) (lf 13490512069) (lf 13490512069)) (node (lf 202317723713584) (lf 1130514568956166192) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 9887652990688889487364) (lf 123158188351552) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 7379562415175108132908) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 15436873830) (lf 14430134419) (lf 14430134419)) (node (lf 2056381) (lf 882809989696618504) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 774702702684110872) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 8633941016587685855284) (lf 3959840803) (lf 3959840803)) (node (lf 123710025162911) (lf 8855491123045232099428) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277083) (lf 882787996242837526) (lf 3277083) (lf 3277083))) (node (node (lf 120407194837147) (lf 1026943870544150552) (lf 120407194837147) (lf 120407194837147)) (node (lf 140750441906352) (lf 1026943872557416502) (lf 140750441906352) (lf 140750441906352)) (node (lf 1974503) (lf 137998776336406) (lf 1974503) (lf 1974503)) (node (lf 3178833) (lf 13154893892) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 131951865454704) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1080981568782991446) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982089117834) (lf 1053947874377547840) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 16846143582) (lf 811059) (lf 811059))) (node (node (lf 647215) (lf 15704342539) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 126455380754476) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 15704506474) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952513) (lf 738667310608580620) (lf 17248952513) (lf 17248952513))) (node (node (lf 810733704834072708) (lf 7084369463003828371480) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098981675319574692) (lf 12080627764) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7181475939) (lf 134699301470216) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 1556512) (lf 3326247) (lf 3326247))) (node (node (lf 2214846487) (lf 9150666008041444212760) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1080969471201902650) (lf 1613893) (lf 1613893)) (node (lf 130307900334283) (lf 2007072) (lf 130307900334283) (lf 130307900334283)) (node (lf 3514795) (lf 130855440597066) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 1053936880133685292) (lf 13221666949) (lf 13221666949)) (node (lf 1351817) (lf 1080990364876013670) (lf 1351817) (lf 1351817)) (node (lf 14027448523) (lf 1053962172994764872) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 1103512763743715396) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7600842271574581133446) (lf 14630838398) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672337) (lf 8486529189186280128556) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798001593970114710) (lf 8855491115348650704982) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 82473304375316) (lf 3449251) (lf 3449251))) (node (node (lf 118209782161559) (lf 7896071238244798824472) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107986125593821334) (lf 1026920777309962294) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 195719848542276) (lf 134699301928968) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375413) (lf 882809991575666724) (lf 3375413) (lf 3375413))) (node (node (lf 1297071879269629968) (lf 1116991674104348724) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 56630687899719) (lf 119861129429050) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1103489671851704356) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 7674755370644922777670) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9731907717) (lf 1026920777309929483) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 14631485526) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130775) (lf 81372987424776) (lf 16712130775) (lf 16712130775))) (node (node (lf 14026940553) (lf 774704908015599640) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 8412535051706494795828) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126021967331868874) (lf 136354072608888) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326221) (lf 130851816718356) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233365) (lf 14630977560) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691372703) (lf 14631223350) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911075) (lf 1103478675661520916) (lf 16040911075) (lf 16040911075)) (node (lf 3408193) (lf 936839987864404006) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 117658213859386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 1053968763756265530) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826438291503) (lf 1130500274902138922) (lf 69826438291503) (lf 69826438291503)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 29140078338053) (lf 131951865233466) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 131949851967546) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994831) (lf 1130512369530224682) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 13490135177) (lf 117653516009483) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510458404) (lf 8855256905078282829868) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1080987069898670280) (lf 131955757547606) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1117028512710705334) (lf 91268592222216) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1812111379) (lf 10470227992) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 119858847498292) (lf 16174686353) (lf 16174686353)) (node (lf 1826911) (lf 1080990369439416422) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 6272586621870053474326) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421438472) (lf 136349643374616) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 864796144030826654) (lf 131953610063926) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577781959) (lf 1130494776001740822) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 114360618450986) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 94568470110252) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 15302099044) (lf 15369281669) (lf 15369281669)) (node (lf 14027399365) (lf 8855401031261475225664) (lf 14027399365) (lf 14027399365)) (node (lf 132507191877809) (lf 2007230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6346382602072256233604) (lf 1026930675532202056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 8855301941074556616748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973368901) (lf 126459138850916) (lf 5973368901) (lf 5973368901)) (node (lf 2007229) (lf 882780299661443080) (lf 2007229) (lf 2007229))) (node (node (lf 86321931657363) (lf 8633850929201975492632) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388643) (lf 981894682009731124) (lf 12282388643) (lf 12282388643)) (node (lf 1008928926708908190) (lf 9150639029324633423974) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 7305676349792728727578) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 123155503890456) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570650179) (lf 1026920779055136822) (lf 5570650179) (lf 5570650179)) (node (lf 1876169) (lf 1130494776270176282) (lf 1876169) (lf 1876169)) (node (lf 3391829) (lf 15973466222) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 819749693805658119) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 128657491460202) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 126457259802696) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 138002266832970) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 16643981323) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8412679162496524402732) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 1053962173934288982) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195139) (lf 7674638245168773726220) (lf 3195139) (lf 3195139))) (node (node (lf 47830836387863) (lf 8855256894083166552088) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 1080983769416859700) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 1103478674856214536) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 15972810784) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 900814493943660588) (lf 10671579287) (lf 10671579287)) (node (lf 6778560517) (lf 1117002666804314170) (lf 6778560517) (lf 6778560517)) (node (lf 9224444023324234498218) (lf 138002265882656) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3506533) (lf 891820491110137924) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 98965375107124) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 131951865348208) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 1080987069293920328) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 1130525565549002822) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 126458870685798) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 8634112148975479734316) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106505241) (lf 136354476015736) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 91269397528596) (lf 3178761) (lf 3178761))) (node (node (lf 7896026202252887867526) (lf 8633941001194523066392) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 172627285393434) (lf 105565330604086) (lf 172627285393434) (lf 172627285393434)) (node (lf 15906676933) (lf 137998104789004) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 107763280150566) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 12215091254) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 128657491050554) (lf 113812943986883) (lf 113812943986883)) (node (lf 69826572574823) (lf 1130500274633703462) (lf 69826572574823) (lf 69826572574823)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 10773348927599370608674) (lf 123158188490816) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852101) (lf 900825487046672448) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855513644349823500462) (lf 1130525563669954602) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 352267) (lf 131950724382778) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 11543199788) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855446076609906933904) (lf 15302606948) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 206716307161176) (lf 107761266884616) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403094675) (lf 1026906487148806168) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 7379562419573154644020) (lf 3691421747) (lf 3691421747)) (node (lf 1576329145188204574) (lf 128657893867626) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3277079) (lf 108861718052886) (lf 3277079) (lf 3277079))) (node (node (lf 10268885140) (lf 8486466127796380549144) (lf 10268885140) (lf 10268885140)) (node (lf 21475368992) (lf 8486466144289054965814) (lf 21475368992) (lf 21475368992)) (node (lf 9076870067985174806694) (lf 16845553686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 882798991359115306) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 1278091) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 16644276344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936859236700815496) (lf 1053962172457893952) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17248952529) (lf 16845946950) (lf 17248952529) (lf 17248952529))) (node (node (lf 774704907278172292) (lf 14362001419) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719403) (lf 1008916279237083180) (lf 3288719403) (lf 3288719403)) (node (lf 729109) (lf 15301853284) (lf 729109) (lf 729109)) (node (lf 210015244697710) (lf 8191291192222633558024) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 99516339658901) (lf 7379508360984463310872) (lf 99516339658901) (lf 99516339658901)) (node (lf 29140480991253) (lf 14631206964) (lf 29140480991253) (lf 29140480991253)) (node (lf 140752589668560) (lf 1080992561886003306) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227941) (lf 111061009776666) (lf 3227941) (lf 3227941))) (node (node (lf 86321998758028) (lf 9150611964845915668504) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 1053942376819408950) (lf 15235326147) (lf 15235326147)) (node (lf 1117024664420122824) (lf 138001461231642) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3277145) (lf 130855037943876) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000343173) (lf 900814488306286599) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 131956428996720) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 13422805064) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 134706147868782) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 15034171531) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 1053962171115716652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976533143) (lf 1117015867252473942) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 114358605185036) (lf 3260675) (lf 3260675))) (node (node (lf 84023517438318590189256710) (lf 963853888912834584) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 1026919679543509044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772475619) (lf 138001461084168) (lf 15772475619) (lf 15772475619)) (node (lf 3457325) (lf 765702102512386084) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 900818891990171700) (lf 14966579351) (lf 14966579351)) (node (lf 109964384813188) (lf 1835066) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175177963) (lf 138003608223776) (lf 16175177963) (lf 16175177963)) (node (lf 3424615) (lf 936857586895552582) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1630343) (lf 98964502642699) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 98967589650476) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 8634112164368642523208) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 1130525565817438282) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 1080989264223535204) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 1053936879261270060) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901657) (lf 1053968771272491110) (lf 8120901657) (lf 8120901657)) (node (lf 3293449) (lf 792714904183635988) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 7896107267041817853976) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559213) (lf 8633941017687197483062) (lf 12953559213) (lf 12953559213)) (node (lf 61029808365639) (lf 16442818572) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359035) (lf 11140792358) (lf 3359035) (lf 3359035))) (node (node (lf 3422904355) (lf 1026920781068402742) (lf 3422904355) (lf 3422904355)) (node (lf 118211393151171) (lf 131956428636218) (lf 118211393151171) (lf 118211393151171)) (node (lf 69826572574767) (lf 1103489671985922086) (lf 69826572574767) (lf 69826572574767)) (lf 3539315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201653272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 963880281889751112) (lf 15369281699) (lf 15369281699)) (node (lf 12101460473106039095364) (lf 125357211287616) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1974385) (lf 138001461411888) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 12885426187) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 1053936877918699564) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839151171) (lf 16644784248) (lf 5839151171) (lf 5839151171)) (node (lf 2056411) (lf 9127526408) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 1116978479696379928) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 1008911881727377460) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 8634112179761805312100) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162395) (lf 122055857782806) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 963853891597418520) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151792) (lf 123159933534262) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 1130514567211335702) (lf 1892581) (lf 1892581)) (node (lf 3162443) (lf 11811881008) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 125354795688036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 1026938373254447190) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 8634112159970596012096) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 2007128) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 15301640199) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 117659287601196) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 15436071014) (lf 1761367) (lf 1761367)) (node (lf 17249018081) (lf 6272586616372495335436) (lf 17249018081) (lf 17249018081))) (node (node (lf 702645114753925252) (lf 8855247886883911794712) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103915996995733) (lf 128654940913716) (lf 103915996995733) (lf 103915996995733)) (node (lf 17181712592) (lf 1103464381204840456) (lf 17181712592) (lf 17181712592)) (node (lf 3227943) (lf 11140382752) (lf 3227943) (lf 3227943))) (node (node (lf 103364630315148) (lf 1035911485635477528) (lf 103364630315148) (lf 103364630315148)) (node (lf 14161633475) (lf 1026926274868150330) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 1130534358689366042) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3244383) (lf 130855172161606) (lf 3244383) (lf 3244383)))) (node (node (node (lf 11074117765) (lf 119858311290924) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 1117018062383415396) (lf 1368201) (lf 1368201)) (node (lf 6375989319) (lf 8855401035659521736776) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1103496271069052996) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 128657491320938) (lf 1433759) (lf 1433759)) (node (lf 62126769446959) (lf 1080987067414872108) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 8855473100950141190230) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326211) (lf 909831587729326092) (lf 3326211) (lf 3326211))) (node (node (lf 118207768879251) (lf 1116976278525132824) (lf 118207768879251) (lf 118207768879251)) (node (lf 855784546461073558) (lf 864791188308705334) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15772442787) (lf 1130514566271811592) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 114360215797796) (lf 3244337) (lf 3244337))) (node (node (lf 10625612834976808763408) (lf 1035926880811532340) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125357748953220) (lf 16107044922) (lf 125357748953220) (lf 125357748953220)) (node (lf 16175177901) (lf 16443015204) (lf 16175177901) (lf 16175177901)) (node (lf 3441003) (lf 891820484265033796) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 119858982379574) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053937981860438154) (lf 810742499382820908) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12396716465226540187664) (lf 9150639012831959007304) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798647) (lf 1130525566220091472) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 1080992560946429963) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 100067638165556) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 1117021365079048298) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 111060607123476) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233367) (lf 9150485864056349065240) (lf 48930482233367) (lf 48930482233367)) (node (lf 12684992669) (lf 8855337975369133785142) (lf 12684992669) (lf 12684992669)) (node (lf 13208400242012121219142) (lf 134699570364428) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522875) (lf 104464745431078) (lf 3522875) (lf 3522875))) (node (node (lf 11476983971) (lf 1116992773615976502) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 1080989262411497530) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438324303) (lf 1130517866820010022) (lf 69826438324303) (lf 69826438324303)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 1053925882802143239) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 109961632792648) (lf 11611185285) (lf 11611185285)) (node (lf 110514274869385) (lf 136352327729216) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317723467824) (lf 1130517867491098672) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1206973497100812292) (lf 1026926274868150283) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 130303739076749) (lf 105564659515436) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 15705309290) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 891817188951375880) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 7379472332187444281368) (lf 1220629) (lf 1220629)) (node (lf 3959840787) (lf 8855301945472603127860) (lf 3959840787) (lf 3959840787)) (node (lf 122610245099727) (lf 9150639028225121796196) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293467) (lf 891795195497594902) (lf 3293467) (lf 3293467))) (node (node (lf 120407060603027) (lf 1035951069798907928) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 1053965470321688630) (lf 1597507) (lf 1597507)) (node (lf 2040039) (lf 1130525562327777302) (lf 2040039) (lf 2040039)) (node (lf 3211601) (lf 13289111622) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 136349911965816) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1117010365802020950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053955576127045770) (lf 117661166649416) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1666396739890462770) (lf 16443621486) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 15704612970) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 128654404042796) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 136355548954736) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248821441) (lf 91268860657676) (lf 17248821441) (lf 17248821441))) (node (node (lf 810733705035423876) (lf 100065759117336) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1098981675319574676) (lf 8412679166894570913844) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6778806339) (lf 137997836353544) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 13288128544) (lf 3162411) (lf 3162411))) (node (node (lf 6375612447) (lf 1080947481909264408) (lf 6375612447) (lf 6375612447)) (node (lf 4899512387) (lf 105561572507706) (lf 4899512387) (lf 4899512387)) (node (lf 131407411962059) (lf 2056224) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375461) (lf 13959364688) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 1080958477897957420) (lf 13221798021) (lf 13221798021)) (node (lf 1450121) (lf 126454307209318) (lf 1450121) (lf 1450121)) (node (lf 14027448519) (lf 1117012567778066504) (lf 14027448519) (lf 14027448519)) (node (lf 2040053) (lf 1130534361507938372) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 14630871166) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 8634103141776224976940) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973401673) (lf 9150639020528540401750) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 84672327663636) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145171) (lf 981890282084106264) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220062870) (lf 1080963973643714614) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 195719848542244) (lf 137997836812296) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391797) (lf 104464611213348) (lf 3391797) (lf 3391797))) (node (node (lf 10625612834976808763408) (lf 98966516514868) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 56630687948871) (lf 1026938369496236090) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856929895) (lf 1130514568150859812) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375473) (lf 936857580050448454) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10268778629) (lf 1080963973643681799) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131685) (lf 7896026213243641315372) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 15034138710) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130743) (lf 82472499068936) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027202705) (lf 810733705034629144) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 8855256909476329340980) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868826) (lf 1053967672163516516) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162383) (lf 882809990501924884) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233353) (lf 15033630744) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144030826654) (lf 15033876534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007367) (lf 16442884116) (lf 15504007367) (lf 15504007367)) (node (lf 3440961) (lf 96768432144426) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 14631010362) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 1080990361923141690) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110620845065368920025317422) (lf 16443064362) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p33246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc14a8260a20b1a5c72dce5b1c15434686880768163024c86086490ca2163c0e681a51c82385434d869901ea021c0589109085a18d4882910aa21b1fc43c5510b810e26cc2d68d2909de38e2882c401220e073403582b30d2a194c32486191cc6382c22c82c5220a09ec269803102c94426200842d016936d639d87bb0f1d02d604791070c9219442c782b30d361a6431a80b5221239d439987370d8a1b343a98703221618647318db51cee11640e180bea2171a546928bff04ca0b92884c08f05661a546fb8da71bf6113c30c81c31a4a2ffc05f82650e0e1d6c172510780ca019c6f940b585661a5c05a8e5b8c3233c205ac6971bee398c73a8459221102c607a8093080243040e68e411c2a0acc34b80b1016a03bc0798e5b220e10b46fb8e631cea442639d86d50f1e0f8c1f283a5096e39ac233852aa20f0734035910508c203741628dbaa20b07340358e0b1bee398c162838901ba0d1c233823d1cd61cec1d286d50f1e0f8a72dc0f30162024c1598695220a441c72d842d1c1637dc162823903c609ea883c42d1ced44160778dcf01de02c41598e5b1b7239d60f582389cb703cc07780b501621cec36a878f1b8a10041f183e5074212e473a84291cb5388e25c8e22a2070e941f1510184fa02aa87fc09321fb1a5c34a8440a1f709945ff50f98d3a1a6432a864906ba43de1ce8380a1eb1a5c87650f38b6633ba878c2c520fd43be0328695046e42440f18dfd058a09ea876c4cf0a55431e2d983a5086d069604a81a4a1830b2486081b92169430672090c105921a7434c839d07020e141a3835303a2072470a808f1b1e095c86350eba06e399a860d0c12162427c70050e98206042472f8da8a1cf01cc002814ca1cb027417090e38dea43864018754a1bf026422e80dca1bb435c05f50db8fe21c3286cc4bf1b1d435e38690d58fe21c0a863cd4d00c60acc0758dbf1b5a431c0ba81090e0a40a40a650c184a243023adc6d50eb5434e0e081c31b3d434600483e2a19f02340478da89ab703cc0758d5aa19b024c05550c185921a7434c90c120fd432e400870aa18337648608e14a187018c853508b80e602fc84586e6a183390416480932182380406c869d0d360a8c13f90c2a19312fc0a950c79b1e38f4031845b017d430e04986970d2a430c2208e30a18b1f6c38e50c38d2e1a542d98acea1831a540fb827aa17f106c1e850bda0620b8285dc2b100ca02fc847870307161b341c08737068e08da054c093015142e61709031046d42de4008732a16b1a7434c907ea167200c38c50b18d3a1a6c34a82a70556025c16290af83e209ea856c8010f0d42ae4018700a1530e2415f839ca1071954324806b00da0d7484150a7817e425637f86c50e42076272fc1c920f11b46077909500ca075c39087250e4e1b1436686d10dfe1ccc3758759017e08e403d807305ce15b41ed8473008239a473c85251cbd42960a6807321471c2c40086e6a14320243f4509f8d2a425e04b9096a13b117429a509b90161f5640287d4a1331cec05f86d50e0d069634b81a4a12f0b1413b509583721a5c0dd81bd1b6e3684849c095034942460f58236834b04540d2508f85c2423605f87532117200437f508984b60e72843c6970d2a115c22990859cd240dc738508381a2034c1c45081818a031c1c447e5901e187436fc6df0fc941fe1ce8384a0fb199c83086aea0f7089481a50798d2e41de04a81a4a0eb11ac2954ff18cce3fc21c1c46b0a5d0e061c180d707011db634a82cd0c2a03641c246e38dc61db2839d05120c3418440350718106064a837c15d06b941b6334868aa0d7199c3585049a0921dba834c31120cf1a3c832c33320c71fd43afc8050ebd416e331905a8dbb1fdc36e877f07191eae3d590618dca1fcc347505f86ea1aaa82ec67507ba130282dc321067d416633f90578cbe1ae434950558cce1a3a829c1f5006d1dee372877aa0a319cc358504f871e0d343bd876790121d9a3b0c761071e1b743bf504d900e20243ae504b861e0cca38ac14906991b863708714a09320243f95047890a14da822c8090f550c263fc876085eb0c2417a80dc8c4318843555043806200cc2ac5041858a09ca81fc2df03aa0e4281ec6ad0c36124640388090fbd121e24380c9092140ee339834aa073007401983ce852707c41498272a01f0ec48075037813211941d88444a06b198c1b6833ca0670b94818c733205f20043a9502d86de1aaa815c06f07f21a041fb50298fb61c3a813c06f08ca15fe1fc857f0b0e1972812c0cf01aa00da0fac1f303ea197226ac68109aa01bc23283f8a04701bc23283f6a04311bc06e501f8c96195c26b47b390021eca80ec10d026d406e230848ea03311d480bc787202b20043ce50138252086401b50118582184a807c09908ca10f226dc4db0c9a1352806c6990a6d402e29686aaa00f02641d590068a4b117c037841b07520fe2291c52501b2148a804c06901fa10a4044500788ba10f2802c49b093a196c322833d200708b410d8036a0030dc43554fff83ee09ca7fec68d0abe3fee3fa8ff9900a1f027fbc65b0c9a09241ae4ff58cb619340e381c906b511f623e848301b93fce333858f0bba3fc634686af1fdf1fcc7f6c809100d3fae33584e90d1d3fa6336868e9fcf0b6c30f4fe5862e0d927f1c1f70586092a7f0c2db050d) (ReplayFast.packedGroup 6 0x301a1b1c6cd039a069486780b11c2a4304720869b0d321a5c34a85b306c6369c2b7827d04fe0a046d28d6500ae15cc055863519e902ae04980aa8ae71a7434c86950bce0b6c1ce8c3c8adf07340d281eb00ca0acc34a826b0e7e1d0436286c90ea61cd4848834707020e2c17182e10bce03ac5778e051a750d8e72086cd039a02c470a90c106c6069486785b30ae637ec6ab8df30ade16cc34e869b0d2e1a543c981ff04fe0a8c567457388aa15b4159869b0d321a5c34a81c319f2179c67a86350b4616ac6758c5d0ae637cc29283c51be115ce34b869511aa0e9421b87990d921c0405f80ef1b710d8e72086cd0b6607340d290cf016238542b883630ae609fc3c9c6970d2a33e42f38cf50b52168c67b8ceb0abe41ac372cfed0f7d1b6e7318d571ced15ce0f580650b660acc34b869504d61cfc3a086c50d921d4c39a9091068e0e041c582e30bce33e2252c63f21421efa1b1c0b11c8215d42b885730d9a16cc22a81cd034a433c70a869b0d321a5c34a81c319f22f9c2f3836319ea18d42d485a30b5611c467b8ceb18ba351407584a5159e38146a644a584fe157c3df87c10dca1b6c3f487930c7e129420c4d4583d642ec13f8ffc8d9b07340d290cf0162390470a82b321821a5c34a8de51b5201942ba8e07206e355c6ad8e091c1e11540e180bf0dfe1c0438186c50d921b343a987190e6e383411b834707020e2c17385e70bbe33e236ac057014d02c60e681a51c82385415990c10d2e1a5405890371aae1b5405a8de51c1e36a4704845b0122356c03281cd1aae383c0e18d45017e423c381838b0d9a0e0439b83470479356e0778dba9a8b07346ab8e0f0386024403281a504fa43c405f80df01e603ac0728e0b1a8a35ac84f84231ab543c604880650e021c0c36486cd0e321cdc11c8e0d8022066a05ac695012e0b1413b80b51c0b073434e869b0d32097487882a28dab07340588d57034a390470a82b321821b5470285b321ea369c7068dfaa1eb023c03281eb1cea09ac879c73521ab200c3a04e0d9c82430470a80b1039a1b5470285b308aa098c04782b30d3a1a6c34b86950386235456782a304ba444405f87030d9a37ac39b8e749c0b023c0e68d570d2a1a5c81b81a51b6637d473781c303d6116c70246d5811e355c34a8697206e069415986d505b60b747068db31bea39bc0e180651cea116c84c4e5ba1aa1cda706c5b30d3a1a6434b8695073a30ba6e9c09300ae02ae07c80aa8dab1b542d98dd29bbf019473a4dd38d2e1a546b3859d19dd359e34b869519e91b560478d570d2a1a5c81b81a5056636cc6fa8e6f00ca39d422d81c30e6e1b3438180bf01e61b547354d5788d643d236ac6950d2e40dc0d28db30566117c87a8e6f08b6070c6e980be8163390470a90c10d361a6432886490b1e02c46b380930daa09f413f8e0d1aae18d407c90ff1cb616cc6ba8dde9cb71a5c34a8cee9c1b1a5c34a8e5b04ca33ba6bac0570155355e34a90fb1a491b5634d80b1011e430488386490ca2163c7208e1505661a6434b86d50c6a35d430c8df703d639d439a86c90e8240cc13546d581621b546b3808f2182441c32486510b1e390470a82b321fe355c7068df503d639d439a86c90e8209ac6ba8697206717846794e0d8d2e1a548794d578d3a1a6c13182a305661a5c34a861704ba43cc6fa8d571cea03ac81946d5a1821924328858f0da9381685d8dd381de371a6b3c0b12182441c32486510b1e07340d28e411c2a0acc8588dd31ace0a0436a4d67811e35a46b28d671cea03bc0dd90989ba71a5c34a84472206296e04c84408dab1a5c56640b1a182441c7208e15056602c405a8de51c0e351422c80eb1ba635ac52d86d49ba7374c05890c1016a35147038093220a102c2038e0b1c0a03e402c80aa9ba702c486080b51a8a381c858910514b7103470640b58d2a025c1628277221642c2058c1cd0d3a1a6487880b12182441c32486510b1e07340d28e411c2a0acc34e869b1bca02d407e8d5b14b609741518dd303ca08e439986c50ea6427c6b5910981ca0a14172509f812601340534a5b8d2a296c2f08a5e9cb71a5460085e117f935d634b8cf09ab701ac34e8d5b011206240d84d5b8d3a013402781b4816b390470380b121821924328858f1c2a1a6c34c86351c16186463884091c1902c686091070c9219442c78e411c2a0acc34d86990d2e100405890b1213e02d46b58de51c0e039422c86d51a8a10b431a8e5a8dab00ec868807704721b9c00a86c50f0e0f8a05ac1cd034a02c420090c10c9219442c78e411c2a1a5c34a80b51ab6442436a8aeb813211742204ae995d617845744d5b81de03946b340b5816a03cc0728d748163100486086490ca2163c0e681a51c2a390405891052226356c05a51138daa43fe22e90fe8dab0acc88186d5222303bc0758d3ea207115422c8e608dab441c34b86950daa43cc73046d5a22239d439d90d10daa355c3c79102a2231a5c34a90f31be91b6605f86d90e114346399873b0d8a1b54373878f21a14416860910b0126441c32486510b1e390470a82b31bca381c6a2845901d6441407c911101b643fc70483a507c61e1c3c786c50daa1b9c39d8077000e08e2888c1cd034a36a4867806b071203741a38461047a383c39b81c30d9a443e38180bea20b1a6c34c86352209442e0498695058a)) (q (ReplayFast.packedGroup 6 0x1a5415a8d851b421854308856d04721cec3dd8707017e429607580ed1b16189c6cc4d858da2361c15a8dad1b3e45048a38d83011a06e403091491b2e16cc6c280e9017e1c0440187190f32425621b80130335376634a91369b5b1b440e781d11b211fae06b80cb0d2a078c0f5827b1b111d6611e903105cd1b463688dbe8dab20143f5863e8da31b547148deb03a205d407480611b5a376484a87250e4e1fc43ed86eb0e1a1cdc382875900e605d40dc8061000a053c25b817501d2036406b80d100c201ec20086d11baa389415a8e75097e15b41fe8e1a8da3001c00180e90372036406b80610d2a0ac417380bf0472185c2f486110da142560ba80e90372075a6ecc17501d206e46ce8d689b5b07440ba80e9228e06e40308dad1c7a042484a8dd91ad21b9c400870b029e12ec71c5095a28e36b4046817501d206e406c80cb00c244c47009095056a02fc22990fd1c6135a60308d689bc704248934da39a8a1d5a36ac38b1b461b526d5c6eb0fe21c940ec477b81ae032c34a81e303d61dea6d2c4131c95368e8a38347070236bc084817501d206e406c80d100c2076439287f10dd61c346d1814f080212dc72584bd0826391472183a907ed368e0ba8cf781d21c46030807a8dab05d40749147037201848a787111b4e0234896870b0e1e20043ed86e70e0a33dc05f86d51ba235a601f80728dab03a406280cb00c201cc01c803b1ad21b540538de7052a42826b6c03b013933de67b8da28e2305d40749147037245546b68dab0e22369489891531b511c460ba80e9228e06e406c80d700c21a540f290a50e220ae43dd8db70e76455a6b6c1b922aa45440ba80e900c244b438588010dce378c6b6803b00e545560ba80e9056242926f1c06102ea06e4896870f0fb61ce438588010dce03a406c80d70d2a455485280730572001c01f8de322af08ec708c56d0c29378e70891311bc545560ba81b901d2454e15a90a4a29f453c34e914703664546030817503724544896870b10021b9c38787db0e7205d407481b901b2035c0308695214a01cc15882b50572001c01f8dd5047644ec2b686151c2145460ba80e9228e06e406b90a505620ad46d5913b1b51453e8a38175037201846d3808d021244b438687f10e36066a6d1cdfb03a237b2465c6970c921a6434a8653011e022c0488d6b1c12368c81b90ff097e137429a88caa1170184845514d855e385a8a5c58d0c2933de34b869519ed452606c80cb21f9451e0cb8e14a28b16cc701514381b2035c34a90e78b0a1852852c0610e221eec39d82370022001c852471180c21bbc38890e6a10f116c8434e5b9cb608f26b1d13b1ac5450634b869508a6115c6cb90371b2944fe13e809d1ae144f686d871aa157005c05f90ab0d8d1d1e3dd8746a15f07341ac4dd58d2a37546fe8097215d44c60f891308f231de43c8513b81261a541478276a2730b0489bc6250c2144d638080bea02b02fc23d90150dfd34fe04b8d3ea26737341c851318d2a025c14682789b3b356c0eb4d399a723672897cd450ded44b6084814ca2570afc1c24269811e09a258ec6951776446458e4d3f8d2a34fa894c80b0ee320143b8512780c203a40de81d7029a449686d87248e8b1f6c3a251238f4a1de437e46d5812603dc14d86d49b9b1fdc3bf46d98db21e9269fc1f7058609ea4ecc9d90246244a69ccd3f1b0a05fc69c4d3f82f205dc69f4d9d9b3a37340ba8d5ea243189c30847f78ff21fda88fc707017d44766d781a51b211e9e40287a6a05f0c44199477b84f6380a39fc73f205e0b823b7c38d0ef61dba88dc24d06b1444e8318330a0ff185c3064e158caa19247148dad034a444c83f835d04aa385288cc3110661445e3c98e46a22b391c22a8e50a217025434a910aa22743e4888c1c90711442e13c82770062035c83c510783c609e2882c6670d1943ee29d8ffc834b071c0d250f9859a0afc058507f83921a7434c82d101620b3483f50f7862e0d9a878c695059a118c874c6230c21201e404880720d5433e3b788090fe61a323b6c2d10d3a1a6487b876d05a202c4166869d0caa192434c835d039a41fa864c5830c2942ee34a8e04a163118c06e50a1855e0ac46f2476d85a202c434e8699073a1db284fc0631c1e381c87481c521911db61c082490ed942363c98e6099ef115c2298cf6a0cb03d484f4e0d821e397a702c6150b3a1842364c6c91b0606ec6c245fb80ca1c1439c80bf0bf608fa6f8c26b017e42ac3a04db990021cfa6d1c6970d2a382481b8e069ae7025c162869504ee09ec13e81e32175359e72d90909acb1fc439b4d5b8e4a35163f886ea8ae701942b94d3b82ea075a67bcdf5206e37ca62ec063017e435c0a948d590121dba3e0c0d907111e4e34b86f58d2a296a366d0630d191b260de81c11b451b163a090e105c902c686080b121f115ce01e8072816b419434640b1a18202d405842e39bea15d473040b181620b8a2b7c8030de90d8e84682e485c743046f540b1839a069405883630d9a433c34b869505c640dc71842e39c8215d40f580651c2a0acc730856f0ae609ac39f87410d8a1b243a9873521220d1c1c0838b05c60b8430c80e51cc643fc6b945739c821a5c2ef85f10ae643fc8588ad28ae71a6c34c86970c6a33ea2b7ce410aea385434d8699050235cc87f86351cc618646b385f104ca) (ReplayFast.packedGroup 6 0x396a6d7c4631b5e38d272dce5b017d36be2368daf1c5d435e0e1915c9c970ad48484daf85c611a415f8e4b1c620e948a7808d22fd2f962b682ef8c1a185c23d42e38a261a5c34a82e31c9203fc5f28447224244541778dae97cb0b8c72480ff011a144c030869717ca39346e08461037644842958d8305de12dc05f8e450e06355c3f88d910e1a435a5f2c2e31c9203fc046851300c21a5c34a81c3229244846c18e41017e1c04401879905de391403790371c8e234406e82bb227d234634b8695012e451446b42ef9c8237b434b86510c921a541ec85750b1e23444698cef17ca33cc06e85e1057633c470182ef04ca2b32890c695058244828a4c2e31c9237b434b86510c921a5422f84631c8a163c720857519de33cc2f0863119e139c634b84470d2a296c84c4e4b8d2a45e2171d1491bda39c4046851300c21a5c8c3852b227212dc6c18e411c961a5c32886490d2a0f6420582e30aea163c3c38cf3230633ba8c3c08d08d611bc2338e451c82391c2ba83a522fe453a8c2c78922cf200c3cc5149888e112c22784492272421289dc5370a4d0b8e030840b05c539c604680610d2e1a54738913b0fd639346f68e45038601bc81b8e472272360c05f86ff0e02200440186e70f3210cc1cf801522ce10048a447eb8d2e1a5422684490fd545268a483f8a303018405f86ff10021b9c03b80071b0944ee738808d00c21a5c34a80cf01b6111c7268e45038640dc2368e471b06390405f86ff0e02200440186f30f3210cc004913b227f380c21ac5b3086944ee34a913b227e09da738c08d00c21a5c32886490d2a0f64225840b230244e46c1858f1c9a37b472081c323090b8e1ec83e107ca0e7c1d2917705c639c28c0c40b08960f6404680610d2e194432486951c9a37b40e191811c82360c2c791858aea02fc6798cef0dfe460e2f088010f3a11ea8c0c0db0896023434a84691c8e0e948bf9179229d45fe3c488030f3210ca8bcc56d0c4a183286bc1090e0d42d616685132169403634b900d0a4d392e7228d571b22392c08481c102f21d6605f90d7029d1b4628980610d2a0b341c283890c2218541c583470c2e15b42c186d10eb237ca220c4411c8d1cee1659178855b102c225806122f20ab416682c71c0637b40f5873b07c20e7c1d291771c8d1cee34a87870f1e20043dd879d0e7611ec11c86170ada182a364c19703761b246e0917d86a60e228bdcd3f0d2e14ac32486531c060e241a984d8a2f3112c34a86110c2a185c80bc56d202d45de34b8695088b0264222501787ca405c23d517585660ae46f3517397aa2f6c2f88bd2a2bf1a54227915f210945c62088474a1fb0b2c87e516f9b3a01ea8b6c69522bd45ae15e8dd8a2d301848a4516780c2002403b51638132458a8b2c0990d2e1a548b1c4670881458634b869908d6149c06e80ff0a6d457e16590e6a1931a5416390c8a2731a5489c513b857644ea8aec1bb1b9d454e04c86970d2a117407f91530889456e0309090a2b30b9c8189090a29f112403083a5229d455e030914f88160f8a399d0910e6643443a9c8010ada1d4c8ab860c85eb420c17a50bb88c642ea013c695012e09ec013869d0d361a5404b827704f603740f8914ea2af185c1735153805203728a8ca5b1c8d453e07c82aaa297025c34a82c704f600d434b8469088945262b68d84a1d3118c34a82c721d144de05f803f226d189e34a861121fa386c3138e62a28f34fc70047098e1202fa728cdad056e391487e8e50a10b1a5c34a9084a287380c15b8e50a23b111488e83ab1c85450605f91378dfe200437380768e0f01840ba814e8a27144c12a8706a26312fc6cb51278b6610da88ec6ff10021b9c0308041080e01da881cd450f4143f634a914aa1d705d489350a582ea44b284cd1031cd211447384dad9a7e380a6d0c6ff017d1c1e2898707218238a23bdd14d1c051c1e8a185138e0e07342898dec8da3160c70d45139b42036406b86950a2618542b68707039a36b436881b900c244746e0877b1c9a02340748d85212b1a5c34a845308ae391c6d7d0371c89368606c869501ae144c3088707039a032c6d782b1056a380c6d08e169b5f1c1c0e68dec9b430bec13b45138e0e07342898d839ca20ae46f645138e0e07347288707039a36b42898e4c8fd743ac73745138fd61c1c0e68da11b0636bc6f68513039a1dea289c45b0372018404680bf0e0a1f6c3dc86ff10021d4c0e68d850aea15b422d81b901b2035c06880cb0d2a39147018e1704f609dc01a827d07fe0b9425b85e70a2536be38381cd228e36ba6c1c707039a451c6c18dae9b43385422d87eb0372018404680bf1b061bfc40086f30e0e073404680d701961a547018277227609f46b68d709b07116c3f581b900c2023405f870110061e6438c8707039a036406586970d2a11046c14d878aea39d26c1c08d08b606e46b1ce470b6642523f5c707039a03a46e047079b5a1b448a381b901ae032c03086951b06361c6cf808d0fd645043838d8904f600d484c8da1057242946c280eb01c2358c6c550a581b2034432486530ada15d46ca84d707fd426636891471b0636b46cf80cb01b21a5406b87071b12361c13b91410fd602340dc80610c2a18442b690a51b0a0ac417d8d8a9b0b426411c47078da236b46cf91411b0e1fac8a38d83011a06e406c80d700c2))) (q (q (ReplayFast.packedGroup 6 0x385a364c6970d2a33ec67a85f119e1189e0308de70c4e15d486842f5a2ea3902174c0db08160b8c28980610d2a11bc17480b90386355c6fd8e25070a0e241c5834705ea1ccc70742f581b6033c34a827b04ee078c13e90b885d311bc06d82e3011a144c03082f507120d1c1748dfb1c4a0ac405f8d670d910ba617182e904c61bac850873b856a379a375c2e90a26036c17a8389068e11a40468061017e1c0c3f88737086a456c6fa4435811a018405f87030fe21e2c37f88010f3a102c34a8be5229d0ba606d851305ea0e141c58469019e102c171808d00c21a5421a827b04ee07c413e86c90e760ac46fa8dd1007e01dc37386eb10021fc43c38757229e0ba42b6907e8e77036c17180611c3a37541d2803f00ee1b9c40087871c460f82364c69501b6033c2058513070a0e2c21a827704fa018405f87030fe21cdc84786278a26036c1c48347019e43bc6f3443580c21a546fe8de5056202fc8c087530dfd0bd606d80cf08160b8c04680610d2a0bd4701827b03e237b470b8ddb056244da17ac46901b6102c171808d00c21a54177d14d017e1bfc36d88010ada1e7417742e38a261a5c34a82d105c601b415e82f5088e10d439d86271c82115436480ff01ba237c2fb88d68e7710d422382bd07b21144364915322424262364c7931cd510d6223844b089e112484290fd21190bd617182bd0a261b2417a82e3057a34fc03682d1011a065c28980610d3a1a5c21a873b070a0e241c5834706a6215c3138e41119e0adc05f87030fe21c3446980ff01ba024c0d98832919f36ec6c481751bc5215e0468061119e215c15b80bf0e061fc438688d308be3652469c0611b9242946cc473b886a0bd417182bd00da0b4428988d10c4e392472080ff22a61cec06e48d19c92117c722485790ae39e422f8e68919f382c22f8e0690af118c2368e62886b0bd417182bd011a144c34b83d9086a0e241a3835310ae33a472088d30212233c71e852b22f612dc15b8c5c90af10d41718513057a0e241a9834705ea34fc046806110ae390446988cf1c7a11842338e0b1cd60adc46848cf87b21924329850709ba233a469c43505c6144c15e838906a60bd469f808d00c236646c49153056e365c468c0bf218e459c38048cf811a1a5c34a8109097e331c66485f918b9215e1ec808d0d2e192434c86950ca611bc23188cf0a6a13747058d991bee042425f8cc704ce317221ac2f505c60af469f808d0a26018421a8dd910ad233e23784631ced10d617a82e3057a34fc046851300c210d442bd143017e1c0440187991c0639247209153218e391a21ac4631c910bd617182bd0a261b24662847105c60af469f85130d2e1a6421a8389068e0d4c17a916d1c8244ec04680611c1e233c15b90dc85eb10d46cf82e30a260af41c48353068e0e1466284711a7e1a5c34c86950a0e363c29a8e411bee184417a82ff11ae099442b473b91a2391a21ac08d00c2331417182bd0e76394405f870110061e6469f86970d2a10d4662916b05c51cee66282e31a7e023403088d30e76450c05f870110061e647018e41218e445a39dc2e31c9a102c28980610d2e14ac25b873a91a733141718d3f011a018434b869511a6450c05f870110061e647018e41218e391c04c911c91a7102c66282e3057a34fc04680610d2a184430b850711a64052662c2e3057a34fc2898e2907121b241a38353198a34ec6c78e409b2b36548528dc4919f01844678dce9b1f02340308e01056e02fc38187f10e1a363c89681751b7d34ee2368e2e998b38a41718513057a0e241a9838507161b2469f808d00c236bc7208cc51c7a119c6cf82b7017e1bfc380880110061c843cc90c71b8e34ec6cb4e3187c2004c1d281531b2d367e8a382e2998b102c1ec808d00c219243298507198a137415b80bf0e061fc43c590d90d2e1a546cf4daf88de38f471482e30a260af41c4835308de11c434c85350d9234fc04680610d2e1a546628daf017e37dc1338ce29bef1a5c5f04daf88d238a41718513057a0e241a986c900c21c0c3f8870d1b5e371c6cb8175021212fc0a74daf8e02200c3cc808d074a10ca662c6530c920f6426e84710d3214d434b8d89097e331221ace031c8a390481b84351c8d367e66383e50be233226abc1c31c99234e23886990a6a1a5c34a8be119c6099c70148cfa14a367a36dc7030fe21e2c8a78e4685c7144c32a864905c60afc1c4835d119e111c4699139057e3904843845908aa1b6c8a990991aae39ba469c44708e2112c80687ea919f0b8c15f851321061a5c34a8daf119e234c6fb80ff22a6448406e8df51c82025c46b85b31bc9234e1718daf119e33a472082bf0a26420c34b869511a638bc71a903701fe38c406e809711ae16cc7004ce9a24238d2469c8cf1b5e0b8c15f851321061a5c328864907b244e4720858f0aea38d446980ff01b9233e6d782e3057e144c1c286970d321a54238900d0a6a33a467188cf05ea184467285e11c8136be6d78e5b0376435c2308dc89cb736bc88a8e2f08be38d26d7c0cf05c60afc2899083227e36bc0dd90d722c237126d7d13f05c636bc72080cf1bd60afc28990831cb645847174e5b88e2144c15f8389068e1a6429a808d00c20ae434b869519d2338c2f88e5aa27f44540dd8dbea22b36bc7208deb0a260b8c15f8389068e023403082b90aea) (ReplayFast.packedGroup 6 0x5aa044c0690111029e04980a6815b024c056416780d6059a0b2c06b02c915ae330856a8b931a542e445cd8d2a17322e2c6950b890cfe331833e868b198c1a2433d8cc60cf2349c65f0d25068e04a81a2834302540d045058d2e14121fdc06f07f50ff603783fc87ef01bc1fb47538762408a3a7c06d1fc5009e0138d5e8e8b009c6a4473f8e7e09aa2b9c0ef037605ec6d585728e8305fc0ec473b9b3a01ca39bc41522dd1cce2aa80368e3b1f9c3a7471980aa02a238bd0e10e811c4e02680f501511c3e049910087ff01bc1ff470d8a4e14a424c850287371d1438e439587361a8c1ca470b8ef21e6a382c8010e2d1c0e848826521791c0604580e5050a011404e46ff804e353a375c0271a991b6e01a83d48da30fb426c46c980a640222ccc28501ca423a11cc0650471144e337903c817f1c1405f4435809a03d486642f381fe117c06e42ef81fe0b8e23080dc855b00cc1ea41e385e20372069c2f301b9009e0138e1480f742b43734027804e03a46df402785c601ec01380b0817b01848ac4027804e01ec34a8447059a381203dc027017a1a5c34a807a817b0bbc05e82cb217502f617781e3004e02ec05e84470a2601840388697055a42546f68e4d1c8a14ac6e084cf096e364469c81090e0e1c2c38788010fb61b9c39c80731cea01042b680d2855b009c22386970d2a11448a841e3804e1a5c34a843500f7390422a82ad1ce1009e17180270162009c17190b4804f0b8c04680610d2e1a542cc80271a7e1dec05f870110061c643cc81e30d9201ec7208e45206e358a03dc6c903c601ec2cc808d00c20b8c0138d3f0ef602fc38088030f321a5c34a8e491c82431c5758e468d9336b4013444180da10842c483fc83c701ec01386950596392423190e6804f01ec2cc808d00c21a5c34a84411b0602fc380870310061fc43cc87370d92009c7248e451bda390481b8e471cea449c2b683a301a7149472140278d9201ec2cc808d00c211046c180bf0dfe200437380d305c6144c7248e4511a237b47018027018e078c2928e430082369403b41e3812e1a542b68d850842078c13c827d06c6185c24546c98b32023403084411b0602fc38187f10e6e1b246f68d871c811b2632484410ca20f642c78d830b32034c04680610d2e1a546f68e031c82025c2ba8cef1b0a33cc0f185e104f209f41b14627884e122a220c4410b3306ec6e04441886a0bbc171914d011a018405f8ded0e061fc439b846300c21a5473a856d0c46182a21ac2ef21d2380a177c07b1c91034e17182ef01620bbc03d82e321e2387a03dc2e30d2e1a5403d8447017a112c2278449210a457c36880d3055b40dc72340d3889611243f591651cc101ee17182ad016211c417186990d360ab431a807b05de1b242cc82ef08e20b8c34c869b055a18d403d85130d2e10d406981c10882355a069c2ad1b060bbc23882e30d321a6c31a807b011a018434a8e411bda189c30c80d3012e15b41b18d8504fa441a2ccc2ef08e20b8c34c869b055a18d403d85990d9334fc313c6970d2a39047228e030c3240dc313459985de11c417186990d360ab431a807b086a11ac6ab86950d2e01ec156847105c61a6434d863505de10d481b8d8301b6033c04680611c82391c30c8cf506c616cc13e82771c0510d632886491cd2163c06942ad80f60ab421a8d3b22d910d617184350b321b4485082b1219237ca2ccc513059a0e241a3808d00c211bc2368df31cce0ac40e18d73017e359c70344359c3611b486490fd0da21cec6fe42ad80f610d4156916c886b01ec2898697055a10d40e08d571c8a11068768d90886b01ec17782ad011a018434a8e451bda43241588e0303d645a430a860b019a031c30b836304fa0a0413f8d711aea376a174c5770daa1f32156c46d1c8901ee23882e30d2e194432486990d361a541ec807b0c6a0ab48608e410b1e034c3648de70aea40cc67742ad88e20b8c34c869b00f618d4174840b0a26018434b8e17055a355c720852b0c32034c25b9016855b01ec1568d3f22860b8c23886990d3618d470b82e9011a018434b8695017e1c0440187991c82380c30c90c711b61102156c47105c61a6434d807b0c6a0f6432886490b1e390470b80d38c321b2203dc2e908161a5c34a85dd00f60b3430886150b3616646308ff118bd01ee174916d0a261a5c03d8d570a5612dc156407b85d2102c171808d0a26018434a8435229a02fc37f870310021fc4373878b0e6e37b48c0909100ee01ec2b68347001205b430a83e101a612dc0a481691b2110d61778435056237b221ac2e9011a018434a80bf1c06452c1638e110db50bbe1718e1685d311c417186970d321a6c34a82e91a7e0bbc86086351c2e10d46ab8e411c06119c30c86279c8e16cc67a443585c60ba469f82ef2182385c8a1840b011a018405f86ff10021e7472082f58c3211ea177c2e901b6144c23782ef1aae45f486942ef88d211bc1748d3f01b6102c1ec82e30a26018434b86490d2a194c1778389068e0d4c26e82f5086a0abc3138cc704ce2f7221ac40b011a018405f87030fe21e2c3868e311c7a10d489846279c4a12fc6c542f587b2383c7048d89074a427c25f87130f220f82177c46901b6102c171808d00c21a541778dad05d3102c1ec847105c6194432486990d360ba431a858f05ea390436486190c4e)) (q (ReplayFast.packedGroup 6 0x399e342835a9cc70db411283449cc31afc2974e5b8d761aaa728c0870329393635d84810a6d392e187834c9c930db43554e4786420d02722c36d067d1d263dc87489c871dcc184902e9c7b1a140ae835a9c6b141c27f4e318a921712717c68502ba135a712c6bd060a0e72711c2c50709387e3fa868e9c3b1af43554e1b8a9a152c01b4e179b9a0e3a144c2db05113846188836a84eb07c413a4e0b8122023c7004e078fee1f5a702c2f7072d380e3fb868e9c0314f42dc4dfd858a44426fdc0f91bef01640544df581da03840758ec69be70f8c03d80769bdb153c2e24de78082101c1f18de580f601d26f1c51f1bb7126427e4dd9838e04540d04d49813a35240ec411b823606826eac4990a2a13f26d2c19502c5360e1d484cf1b051bee2e886fa8d8b09fc0f386c48ae70164866435f86be15cc6d247338aae1cca2b9c5731e81374615f830a9b9f0ed41d9865c9b930dd419e46d38e621b4a1afc35f1b4a03a47a04dc7875e0f3a6e2c29d21990d7e1af8f8487b70c8419e435f9ed60f6c6d2835f1e5d370623583fe86bf0d7c0dd8f409a9b10741fc435f86be35326dcc44d0f2d35366a686e90ade3b346cfc03b013d0d7e15a8d9f0dce07ac6dc826b04fa37041af8ef69b8303dc6dd4dbf80d6073406e4dbb80aa43326cfcd691b3e3d526dacd7500e936be0e781629b5b18c42464da587b618ce12f8e928c5b18cc31686aa9b43038401d80729b3f03dc02b829b2199366615f81d105dd365e0e887368e5f079c135872f0421365609b813f02220cf26c8c6130c22363e2a785ca9b170e841f04d878c0603721edc3db1f253616086816a8f271b7c3c94d498ade1c8a1edc3db1f09232e1d783d28e7f11bc6af4737859a4082387c46b099e0ff237dc5490b9517a62e785ca87b73dac0f582b107b60a0413587470df6039405043db9e5e3b347a08f6b1f421c3c74983db0ae705fc7dd43db837615cc1ed80ef05623c440e685e9018e1cda2f4c1cd00aa03bc86681eb011e0ac4032827d04d61cfc36287cf0e8643541c58d65226a1e2c2f4834711950f6e0dd80ef05620f6c06380c50e6f03e47dc87371f750f6e2b98055037635240a083da9b0711ac1fb45738ae63bda387cf411ed63e8402680f5037603bc38781eb011e0ac4032826b0d8a1f3c86a86170ada44d422385e91abe3ef26bac6e90ade027a6b9c31106c933a624a8ce89ae3117c1fb4d6d866218be3af877d071918a631786290d55359e06380c50709352638780ef01f207ac03282af011e09ac362874321aa185c6a291350e22111c200848a8e6f1cdc20a838b0e22352437343db8e1e06ec07781eb00ca0abc047826b0f9e359c3a190d50ada3c846a290db226a04243888707088e0f6c20084b707fa3f726b3c2af011e09ac362874321aa351489a84730e21358e25d81d9224a053a6afc2cd0c25355e0958215006d353e2e585490aae08ba6a6c07300763b326a4c1eb216e08dc1a3837e9a77132c2bf41f583ea08ba69ccd4500ed33ee2368cf187520fe2674c6d70eb9232e4658fbc998f174c1514cc5839a0a96086816285430a9435482a08d8b0abc362826a98bf0b341c24c5d875210741e94be58f3a11d25eec031022e0cfc1174aeb87520f4a46dc055015d234e07c848a86bf041c01e835f00e50a9e2e982a691a31e0c1c743af875e0eb432e48cf83861e5a465c2cd070d215e3b3875c8e5f1cbc3a1480985621fe60728045050a1fe2402c05b02750d7e373870503350d5e1ab864f06bd200e6da83e28e07019438148018386430a39bc0610e6d1cfe157873e8ff3022c8724599811616623f8c0651b0917ee15c85fa8aff01bc2bf47ef809e04ea05ec2b101791fb603390d089ab135426b47eb8762409a3f4c13120251f9e07691708fbb113423d47db8a0e232a179c06f05e51c1e0de87068fb306f48aa47d38896455a3e8c08b1ad91f3e15a90f480ef018403b407380c201ca03cc06100f101d60308074833302340cc423780ca08da135c08f04d5066e046819a87c7019c1f1409d811602721f0c06707c10f9603383e48477019411d423f80ca08fa11ec0650479054e0318152829f018c0a7415180c605420a6c063029910ce0488432813f022c04f40a18116028221bc091086d1f0e3fc87ce8f5b1fe43d6476b8ff21daa3dec7f90f851d2e402874a8d971fc4365472f8fe21cba3cbc8011b411b0e40086c28f0b20043cb47838f0a1e0a3bbc7850eed1d963c287648ea31e143a847a98f7a1ea23e5c7e70fb11f163f387d08f2b1f9c3ca47bb8fce1f1236bc8090dad1ee640487d28f6320243e547798ef21ec23d2c7790f491ebe3dd87dc8e631eec398479b8fb61ee23ccc7db0f5d1c9e3ed87268d8f200c363472d90061cb231fc7ef0c7d1e4e3f6863e8daf1fa431f40178dae005a369c6d3002d1b3e36780168d971b2c00b46c78d8e005a361c6c3002d1cee07480610e751e2e0328e4a8883117c2204787812e4102149c097052510f604c843c815f024c05743418cc60d021a1c663068510fe04c843e8887026422145c78d2a171a125c06d049509ee04b827a84e7025c1394275812e09d213bc09704ed1dee04b8ffe84f3025c13c44ff8d2e13fa2e5c6950b95140634b85008a071a5c28144fd8d2e13f21fcc06f07f1058e035816282d301ac0b4416b80d6) (q (ReplayFast.packedGroup 6 0x356036852700de01ac034852d1d2239fc74b8e8503263b748d490e109d62092061c72d0ea9006606180188053030c200801981aa122c01480192339239e2eb86aa91c719b4366904a8a4f100406a80c300de01a47588eab08123abc29986bb091501b675488a311d6100406a80c300da01a42758fd71d1246b47538403078a3ab4471848f223a164429388e69faf228c47584eb1d5210040148019079e101c205840101aa030c0368fd91ef23f6c8d7848e9d53228c475840101aa030c0378069235a13ac7548fd708220f147ef88e30b46123a8d8c7f50ebe412a8d7c5750b3a239a8d6c401005200641e751ab8dae1fca8d4c177097a2062006c78d221a40a4887800d029d469e32b864b09b13f6e7ec911d1fb546963af8334a347456434851a18cce1ab28c1c1e52305467e1d28432a1a70704869519d8b460f4a8cdc75f0661466629d855ca1e343c43484df3841215923b0d1991d2100563b0902e800f00540038df2a0bb125482e42ff86de0bfc1ce5199881610447d451978dce42b41f04eb38bb21aaa6b6c30f1ad9379e1d08de69d3339c47dd452780de01a475985751d51034606a80d100de01ac29491970a4d228e03491991d324664451503d8cde3c5e2f3903c914701ac03784db1f863ed478b840d097a16b4451519981aa0344037806b0a52149c33e9197893213628cac06b1dba46540bc817f1e11465676e806b23273c540ba8f449dbb3b74035806923233a5c0bb8e7ea31f05bc73f4edd80d23a120b8c17102ea05ec76e41719dc205c4784518d871a1e0c408518b8ebe0cca8c4c5d9045639be737833ca23b0354061911ca30f1bb43c6840b07c2002403a518385621fc23f6c7ed0471413e0e0904ea3030e8420283e0a2ff07948bec2b9047134e623a8d390f41013602680f5011145ee23683f8a2f3153c2e65175859245f28b8c0c9018e18528b7c3ab087945b627b907682a707040848152a2d7126c8b4c3b90cb9459627c900e847f0ad411f5161a2ba19728afc52f210a11f28aec4690b7e0ee421f515b93aa048c48751598fea3fe42ae51578a7a150465351558d0a1972816c6bf2059454e1e291518a7a15728a6c68509ad452624c84fd1d9a13728a3c6390d1936ee35481b31b7606c28a2c68509a53a4e29e8e930b690f2e2ef85410b690f261e483cb006d450e0438190855b0074156513f80b202ba6c7c099012e363a89dc2d10c3944e67438f67080e3da289bcf611ed616cc7b947bd8f7a1f8a738ce710f9144c604980970bb208ac154512f8126025c17b912d843a0a82893c21d068944962f88f18a2431a4c06780cd0132025c325867b21f93b061428ec0a23f026404a8500a23b188c2475117a1de20ba88ac087032544467f686aea20f175435551018412446287ec5cb0b9a173c30950f58bba1aba878c7f50ebe40ba833c4ef0246419a0dac093012a06d2368c6810da143be1b88866a1db1fd43af9118a1d3204c09188288e2b19e438a457d8afa197282fc37320bd439e3e5877490f30d3443c868ca1cb14f42af505f843a0aa2724c66d1c913e0e43c834c9c930d3434788798dc61ffa438c259073920ce3318e4886ff032c015816b108a0dfc419484581320254416c4990a050dfe416802b019605ac0a08093012a439443c837f10e221121bfc0cb019a024c04a837f113b0dc40d94845908a226e1b8839890f3024c04a88778d5206ca422ce29108a198c82f4845908a0ddc4334845813221dc422889d1baa226a422c66d062e024c04b80951f063b2c1a687690ed606bc3af877f023e0e341998281108921de04c88791baa21da872c02b019620b40b580cd10ce1aa4351837706e20dd41bf80990126006c04b90e110c23e0c7658265050623ec6a78f5290cf024c04a81b2905b00ac065816b01260254416886711224384438c6a30365219e416802b0196058c872812f10ce21c4336830f023e0504199875d0ece0d32872c82d012602540d750e18cfa1a4a7c9c36f1f25415e33e9056829b428c0a650dd83f207ec32e50d9811e0abc88f50d781560ddc05450d5875a0f542ca83ce9a9b0ea46a650d382121d62868c1310689432607b828f2199431e33786aea1873eb42088fbea1833be42088ef2a17b11b41fe50bb8c6242e622f848a851b0aec14690b583e209ca852c0510111201e40387f2a143159484fcffb0d1942661f48036a10b01ac84250958a7a158a848ce070b6d423e30e86df0ff5423670b8fe89bcb37941f05087887a17323bcc4f30ef21bc2842c06f09b53c7620a84111e39420e2c6824a833307040848198a0ff44bc04e5041812e0b1406e503381d601ca813c6c70dd11d660318758a0471544341865ca043032406386108e2f0abc170871704d1405e0e3811502d5404e23583fc9d9b1194766500d86420dd419f500983920b141bf4fff8cfe1a4a14ec29d01ee43327f1c2bf07113ef67de839c9fbb11bc8084fbd9b3214da7ddc53b0abd3e863d887be8f271e4c30e4f9385ee0e727c2c12f067d3d5610e833c9e831ae43554f2f893213fa09fc10f034104e609f801d02713c862f086ae9e23173c3554ecd87620fe2763c5370a660e746cc83989d27157473cc7bd0fad0f5e35a86aa879b0f3401083d69cef016473ac3ab079d39c63b283309cdf19642b54e6b84560d0a734c68509b9) (ReplayFast.packedGroup 6 0x178492c528d89be13b44c5528b8bc247ea944c2db0c394a1e3d887dea50b0b6416980bea507177c6855281824625fa93fc5e10ce61ab293ec5e1237f46fc8d0527b88ce10fa92dc5e124b549e62ee8507234149de2f0861aa4eb007c01a83cea4e70b6c36e526fa4de2692938c4eb09de25c2848d0910d1949be2768c68a4db0c3c336834aa4d3119c2945267a4d2499a935c1b1202e063a934c4e109d63142933cc6909be333a932c6670cda19a45d552638a9a085c2b5525d88ce4972930c5410bbe16da901d20309d213c4628520392e213944c550378cda19ac5b44a5ba06e296c90184dca4bf0b6c1c6525d875610fa78bc6671e2d48b6341922ca31b4634357525b85b649668479104a4af179c30d525588da0fda929c3dd1d1d49461048667220a466e7fe87f50c7a466a31cc6391ce1493e02a80a6a49b058c26e524b8abe49267fd868aa48f01741e852458be2487c84d90c68dbb1b7434652438bba0b4431a509fa13e45428c3d187243d427684e8a5aa34b048c8d252418be219bc3564e1f861e1b5470f523d87ba139491e868ea47f1ec43f9523d8ff61f142bb523b8a7619a47fe52398a8217c48e952378d060d7291ac499228948ce0918904a4630824889d1131fd10c1e2758fe881a70c1c069522f8d020fb4269522d84920d62915c6690d1948a629e917ca44f015c05752258412488e1878330a2d30edc8b4522189c2332a90fc5410be216d290ec45b06c5486e17d82a2a4330b44151521781f202a2615c66b185548561dc8558a42711742348634a423117421f44658762119421f48d191a22042907c221054528d62708a34a2270c3c889520d859a18d2905d02f06660c3c5ae52098d02163a63ac36f18e946968d2868ea40f03641c34e038cce380a902c36f1cf122ae00c88aaa40703640b14445806200cc13d80db088947c606b80d923e148060e48384a3ff197c35b86aaa3fb126c01b5133a2661a3a8fdc6730d5d47e635f852f08e2186a8fbc68109a53f6e2a086691fb547d62388534a3e744148248d72a0c740bc8319104a3e309ec01a8444a37319a48dc83caa3df478c8dfd1bf101931962758c6498cf13ac63351ed8cae192c26951eb8bce41f28f4c34d23cf050426d51e58faa1f8430d517585ee45d28f1c66f0bce1ab2860d0c11cf931c62f085f118e1341e2f085f11a0d47860918918a34b46943fa51df893a19722dcc53d0b72454a8eec49d02be39a28edc5f120f947668618e9687af197c1eb51d78d7614d28eacd8503253d0617e82aa9cf3197c7a045b99cf216e2403c8070d1d474e1ee857698eb0bdc1554c6f98de31d28e8cfed1d11473e2f0907ca36346c47f451bf8fee4412486c123121946ce3b88fe4a30f381c83650a1878a42828bec6671ff945d611082aa858707dc161827aa29743dc89486ae96a32d442f88b54a1af0b1c3084d3981da34e2839c67320e535260718d489b4b073c6d24d578446355a6b1c1bf1ac52f760868bdc9d1f19bc74750bb81da461a3a0c0e90e8102f607580bca10719ac8d9473781261cda7c2c0e7013d3c3e07f90ba8fbb03c43ee47db82821f6a758c44922f937160e58f0e9b6f010c75842ff8d7a0bfa6d9c1cd22e936c61ba8f849b530b2c8414da781f2435a69fc0f91b89192604686950d2e02446d990371b62023c6d48d3f1b4e452c6db86510c9246fa718c5d11c6104760e5811ca2630dcc89851cd8d6e43828e5c12f20191dee161877aa393015c11751c78b3a16ac1fc40078aea001a8e2c08d011e38428e1c46f23830b1c06e51bf8aea163c45d51bd84120a2a8ddc7f70d1946e6703868ea36f196c1ae4d8582d236140ca47ed81f202b2307c469058e170c3074007800e1fb211fc1eb047d46d602d813ca367138424a84c4a35f24142758916a35b19d433586711a5546ae6378c730bbe31e2637c5e70bc231ba8b6c685099e0d7283fc03b20fd41d62639074823b04748b6473780d203d439b51a9809e04340c48136a33b072c09f51938aa600da7dac6671f69462635e8634a2fb0e8c21951598b0645ea88ec0fd085a022283fc0e120fe01ca27dc11d09f641da86cc3732311239e1bb86bb11cd40ce01e90328c1b07341c3460b8c16036c3065085881e039c22584e320324602830c053085602227efc6690a7645643464fdba3561a327ebc57522f93ed683086ac9f531cd411b4f0f89f2068a76ec1bd01de1d623a3c2690e8e4362251c4a30cb90e4616d83908e7706f439d47ab8cd61eac2604eaf837a03a47574eb181c6027a757c1751b5601ca36cc7fb0d2111e636c84789d57079411b4ea984ca3f92747c5e70aed3a262f390c69cff39fc74884131f5139fe20684051d1d377e2038fac903303ac15887970eb21b9c00280728a4f1a8c29940d58d7e14ca00cc0190a0e4214037806b00d203547488e7f1d2e064c8d48e8481ab141c842806f00d601a406a8fb31e1e12ec0bc819310310356283908500d601a42068f15097e064c8c9881880db102c7df4029882a3ec200cc0d500da149c29b80d50032103420380291f5923ae0f587f0803301b406a8527003214da412c2b51bbd00660378fb301aa1004037841300323ea2293c06f0a4e102c2068fc30a5a3efa293cfb31f6a10542968fb081ab03542934755900e4412293c06f00d23a4474b84091d29))))) (q (q (q (ReplayFast.packedGroup 6 0x5740c94639a33618dc31c519ba3361a3223bc44908ed4eb6980803702520cfa356c6690be21ab21dcc65709fe140c1dc927aa757119c21e53a98cb6193c26b492ba59e24aa3dac50d033642cc3da53a78bce3fc23dec61b0f7a15729d2c37d072947462ae91d10f7d4e8e3e2880ea7430db41ed539f86da4e7611283daa73710ec27e46e59d121b947dd537d8a7a1eec3e5937d0abd47968f285b4a733017c76448578ce6215a17ac0f305e9068e0d381a2a28301848a0518188ae4602171c0fd00d20744171539788a20e941f05395820e06ec0cd4db5882636d20fdc27704e607ec2e25393837e1d029c8c1151b89435e2e190d6a71f15242e35387a70e1df29c6c0eb00ed4136826902ea71708d42bc480388b2079440153898b8610fa9c3c771270b0c441b341d781d2075c6ad8074a707065c87b538186221b5a7fdcfbb1ff641b2813d02700ed4dfe18b834aa6fb1f240ff826305454dee05482aaa6f30dcc82d517586de45d2977c37525dd38961b68e248e6f074439b53778d6e14ca787c4211e1d4dd635b8692a09f06ec8274ec78d7e3b1a381c2670e0520060468800801b018c00648038aea200c7eb50bb8822010403a4de582ea42ec20590290e0e004c0028de4a1a70234869537380a2414a17ed3011b610bb617e82ed01b94dc602e9039026d4dbe02780889eab0dcc7aa536d81fa021c245536b86e61aaa9b4c05d079d4d9e70b868ca6cb0aac15482ed04f53d060518f40a6c7016402e81aea6c3035c06c8610a6bf171c3bd858e90133e5c7ac8ed110123dba9aec0950132140a9adc4bf1f654c1e97c93068e1b025404c80cb0e1a447a9acc15506b94d5e1b88e24a6ab1964325835aa6a7090c0fe5351a1661ba29a7c371036d4d362838532a69707441c2534989fa140c6f181cb01b94d1e27e8c8c900b06dc0d9810f10094b7e02e813aa523211498a8036a35b1a149485003a35a4b7a116c22d20053dfe1ba81b7036604ac7bf53458a2a14ca8c7c4e109d6302a3b6c5151e5d05c60b88e85231e39f23a2c76d0e894cc613f838ca3bf09fc6b94f818d02477a7bfc095006d3d3635181b69d833dfc7608f4c9ea33e247cb82811da13d3e83b81b29d9302649984ec58d2e4d1275ecebd1f023b241418f509d7b3af413f82851d893af675e82811e9d4d1697c9154a687118429452e1833e4b8215dc2bb04ed455624c9154a6830aec16085c6a67f0aec139533d838e05927c2c0471f094cee0f88278a673071c08a8162a66f0e6499ac1c920ed4cce0d981b71c1a38a2998c3ab006d4cbe2758bc2a65b141c3aa532b81b609ca994c105029d4c9e162827aa64b00c472f8e28a6470edc21e532186ba0d640e68164a5bb152496e52a7818a4a9a801c37520054c7e1ba86590c96469c6d8833f09a6073c0958162a4d349a4281531d834e065298dc2cd0c294c6623583f8a62f19cc7254f9b864245523eccf771f363a8c7a487d91e354c56250819f262a49ec281531589fa13fc21f819f20493b760848edc90af488c42b8e4aa627067427f530f9e2a3a5c7cb8f6f0fb23d127c1c6671f064152801d00326024c3a988c68325f21972987c12b067d4c361d49300a6172efc1328c3c9b4b36940c5530986ba046608c865ca60f1a148ef53058b9618141395303825600da980c323064a00da97cc32725f14bfe27e9076a5fb073c0c952fb82aa063296ed2dd0b8d4be619480369033019440c52db86ba4b6c1ac52f78d6244a41b452db858a07341c2496ba5b625aa24ec685093a0ca432e52eba5d6345297ac15d1c5e136c24d83f8a5e71a1483752f182ba0d5a977c12f06894bb632d8358986330c42758c0ca5d713ac63552e9833a140a734c1611cd14b9e08881130cb94b968769104a5c7043c0d952dd8a92174c2e5846906ee0884151862525b94b8625084fea5bf19a466d52dd86ee0a8c2cb9010a22b445427684df132d4b6696c84ed09be257296dc4e109de257296cc95909c6302a88acc5b09c625e262cc15d222930a627084ef132125de4bb84ed09c631624b5cc2909c625aa96bc66725a54b562f08ff0a5a712b484f52d189d613bc48f497389d613bc4b952ab80564aaa967c4e109de2482966c4eb09c22ab262ac4eb09c23152564d017031925de4bb84df132924ae56484e312554b2e26c8daf09a54b26333866b19c14b1e333866d17614b1607c8572a587176c8ff52c18d6e3ffa95fc30b04c14af615d8260a577031c0628386a5730ea41fd52b78a7a16d295ad2650d154ace0a48f14a5634a7c19e516b893645ac1dd52af8bc2423c82a52ad818e4332955c01b027606d28e9c5df23a54aa6128835ca31b0b6c8c652a7819214aa952c50723ad4a8e1e28c4c94b7458c52d46398c72157a950c6810cba464e2a89192900f199c40346d98db2157a701ce03101939c67389094a53f08541118036a53b0fd42c752838936408a36cc7bb0db11d1e15787469c3f19b470f51118d163fec872498b89de13844c547dfa2221f7a689c0bf0f361432683cd072506344a94dc30f02460cca94bc209252d4a660cb81b0a1371b948724df38f92426c35947c98a7a16da3a8c2091be60a2c3a887c8a5274a4c1c65297861e3a62946c5db0d5531460d881b300aa04ea4b8d28d18a2138c4b85295819214a2949c6df0f014a4624d865ca51f) (ReplayFast.packedGroup 6 0x99493051fd822647f2938d27106ad4ff628d853108be136a873c5b721ce0d92416d3fd1059485e02a9216a96b373c1fd506f8d76361a028c681049241bc978815d0cb61954323865909ae13646b3846b03a20fcc06e9311057e01fc0288260a967172c234916e9e2314649894d878d2a3c42302c6051b0d52c61b68344a10f036c84354ad86da4e8402d905aa3470c84098834099930c8471e499b84c60d9246fc3770361237633586690cda199c33288dd19922e6c67988df2346266c0ae82491fee136497983f325f201fc0c951a389de199c3348cf30b42199ca568ced0c6e31841e291a283031a440c086e10ff950a6351942880a3016c0288190a95f0c8497954ad8cce19a42cb8cf2a5274a4c30e54ab86e608741ed511b86da0c849d0911b072d52a62388530a94f048c4ed54a389de528aa52c6a10d520e5aa51c4e3199d262e4c589a4a943193432d835a91371afc44d549f8a9e15242d751918bae122a3dec53b0f7923ae15a88ea9e1346447844e6b86e60c940958e6aa6d7198c9b5549d8bbe186a87cd0f90709526e2ec856aa93317749c7549781de0d8a1cdcfe521ee09ac1cd819a9f070c5c0a484e91f0538d687b81971c6a201a89dc5d328160a8c2ee913aa31714f470f4feb861e462c3fa8feaa92b074429454938cb2192c1ac549182da04e40b84e1d86e238720d1c10f0345275e07789d6a4230ea49b440ab815600849084db981e236e2a47c36d20b55236305861308d2172aa45c041082201daa44c4211d990b9613e82e4a90f102c03b548583ca00fc03b82110e621bbaa41c06f01ba00bc1fc49d78566443a006c44b037a05dc20484bd001a003c4eb400d82ee10240de84bd001952062a4856a9fb30ea47ec50b181fe42c2a3fc2c728fd428e851814ea8ff170c13d5015837e4052858c2c1216151f6074817f00e9003600683e0a8f7008404454798f4a11d2a3bc4031b15428e8518710a1bb437413d44bf897e0f92a3ac0ed22810ffe23683fea8e707340b55471874610da938c2530729046608b8118a02b113480a5031839e059203bc0ed00ed23ae04788ea847b40c411e515984fe1f3a89ec54f0771066614d92c482a7054c89e81988afb16042be4fd9883a4562756c377014606da753cead1d4e102c7ec4ead8806101c756526fa4e249baa37c33d20b6016c09b546d8bae0beca254f099e8a3a140bc8f08a8d7464479e54699fd22e9a2c6c58d076211b48e3546791fa048c4e1461582c245322c6c58d059611b4a3385cf0c29519e2c682cb08da18542e583b5238d51960ba81508d8b03bc362546380aa04f223bc4770b661e7c8b38436a8c3017409e545f81da105423d910300e9506e02c941a93af1d64006801307c12446488812313ad47868f089dea8bb03f49b7483590660dc409c45e98132025c2f44831812a1384418876d1069516e16d93e0a0933fa48248fe4a0bf024c04b905ea2eb17648ba545981e64f12011c023012600bc015801b005a04dc7bf813a854f024c04b82a68e1b1a5c067870ca8af1a8c43351798126025c35086a3055143f604c809722f138166c885c891f3033c0668099012e43f2447c36f1c09217e42f88f904ca223aa2ac21d25dd0f5e2eb83d6a793140c9e484fca49349248a854538d2e2f9aa28c09701321beaa27c2a9289b03dc054544b86e608741515387a70e0e3aa24c69f0a6d511e33086430c82197c2d7944584aa163aa21c4691abd510612485aea87f163c2d7543d88d213f20f6c1e503da0cc2366c66d0d9a488aa1dc63d066150e6216853680f701ec9cb543781f2117424544a5894a1572a1ac25f0739395e20984151cad50ce0f28239856208e2a18c44b08e9394e20683cd1ca550be1e68e2aa85b092c13050bb81da42ea8e8c53b23a150ae34f94298a3a14caa13c6230a6d50961648384a84719841e654218cda4d9aa0fc77121ed50760298aeaa83719845755419879a35428afc51b22bd504ea09869f0a6614dc28e847ca82f13bc4cf49dd82462772a0ac4ef1345504e320864500d601bc26c541189de2632a07c4830a6d0d863418360a81b0c44132836aa137426c790540b8ba650262a785c6a12315042ef9090a80f043c6e254059fca0e3490cc2632431500e168937ca8034b9c01b53ff8a064ff68ce84fca7f7082431c53f981d635a2983d307006d4fde24c9322a7eb0c4c19953f380c203ac15780bea7e31a5c35553efa2a613ac92453eda78a1f229eec46f27b90bd622782f4a7d7043c08984fea7d318046f653e78dca270266cccd909c626d2976c64d25d9001e22c8006a7cb038403b53e388be0ff29f0c76f1fc921b64788861041221b29efc03f00e94f761668610a32346440bf81751e294f6e084814ea7b304240cd53d7a1ba09ca9eac03b1d5d4f4e14082af05c10f8e1d2845107c54f4601d8074a79f031406c848aa79b10c427e53c3803a4f0a9e5ca75205e2a629e4c1cb034105a60e78168a78f0d4c1ca4eb7811e023475b53c583ce09fc38b53c380660f429e0c03500660cac1d753bf8d9214da9dec3770ba647fa9ddc5ad00994ee635b8536a67b03c40ec4115822a4cf29dbc16902ce031400e8088a76b102423a538f8ba24e3a9d9c06300ca0d3a9d8c61b1d624ada994c04d04c1125e86d86cb092e4ca29d7c10d02cd462e091918aa337)) (q (ReplayFast.packedGroup 6 0x41b47039260a03f528480f540189d62aba9a9c069009e5002906c555087617328c2c0870b5d2e4ea5389148b7b195c2de850292932e4c4a484e112812e4e27184ef172545de250813680e700f4074817b00e5442604782af221d34ae07f848e98d3480c63442e59f8a3d647df8fb305ca3dba694cd291a55438ea7a9185272d23464688e88a0f3072c2339079006645da803c22129353b760ff911899fb09bc2ab93529693020c1304a51a986163a3f5c70121c64422293c5270fd60ddc52149dda00e1712293c9dd095e149ca818a51062e27748e687eb096e0dcc9068b4906661d743af8fed0ece23543be8fe521ee471467e8673002a1abc8289317071a116c15b81771db948362938a510d460ddc1b9904d0cda1a343f985331fda141c83589dea09b19b418b80b48a4f149c3f5837713d5185628e86149c7b0e1415f920c9b9b1a8c22f838292170e3c6e691048a4f0dbc293942906ee0dcca1283291c79149e3f58c9906e60ddc3f589dd2a06542c82689d30a4e141c83588110f060e3c0be890aa09b29441b983770fd62774a8586a3269a41345a484ef11fd41368268a48aa171a8c870550789d62c0aa82c033004204f2752c6851d4950960ae818f2336013c09e4e3d9c7a5094979550386de0ddc3f58a0ca9434c648d354898c1237b2507ca0f0e4944a6807932309b13a9626c94a105923a92528c7eb06ee27fa527c213043e00da526c3811f49283e86d93da940340e4a3049ed819a0e124eec6a30a4e0ddc3f58a4b0a0e201c8708a4893a7277448b47eb8d461fac1bb876d1bb214546ea849909ae14bc26d868129111fae1b98b31179e274c342836f2a0a0ddc3408ca514a2283c52689ed274e540c52787eb095e40ba4e9cca52a0e274c1b98b3093a712644e984ff0a0e2f3c8358311100e202c3af84af0665274e0cb950b0a0e541c652837706e6274c500906b22524e12a85c3771bb2542624c84d6aa0f54141bb8a2eaa0b0ddca82867d2a0312643b685152a0154161bb8a2489ab126426a4e179c2e4152a81c673100e1a3c28387f51e5e1dc49c144d589aa13f2a80cdd909ad1fae33984990d4e1a7435186a90eba1d7c7f687670efa41443579317071a141c2ee814105a213f431a93a909b610843f554ff84aa0b0c15044d589323cbc6ec84d4a9fb1d3c12582cb271d4136826906aa9f70abc39754f98a2a14d2a7bc64f0c8e195432d90dca9e7045ca394b958cda199c5ca5465837653ca25fc457097d0036078800ca7a706f4a3240e581ca4f4a9f9c08f27e54c5601893149e830dc47a054f588a2467aa5ac6432969051e35c8146a8ef112ca3b53bd8d2a4ef29e8c0e127a14f9601d93e4a1af11a486b518189724602801c6892005514e34a9452a7d3173c9f44eb781163ada849c1c721254dce0349372a69312649a4530986524c229b2c36f26c94c162e79304a47b19ac91e5315803a4c52999c69d26652f7600e8bdc9f37198c7cd51558d2e4552801c667200525dea678976a38317142e5846d2381414e02d9052a9e7038c0ec53db83824f6a3e8c2810fa10b96a7982e51da153ce0f28fd7216e1b9c02294871d2e537c8dbc25f1f2d0b960f28fd71aca1d5c15c81ff046246dc7cb826101e618641728434a9e301641d583d0a36f15d48bf90b70dce53c40049487236d53c62ba917f0e7a1e443e991b784be3a5a753c1c92081358e0bb8d629d4b19348db47618ec23a9c2068409080a3a923b0c7611f6152d632586590ca252d285fc3a9217d53be3b5834a830305240c054ed9be20d92883c661220d53ae1bb83d6a9d30c5c38a54e7a58205aa7dec6bf06e23ef444d508fa11e1a32308c46f0c214a6608f9298a9cb09241ab4805900a0aaaa71c5e70cde1f7a0a3c67b0d2505160a3814521553ace3308eb2a9c313a49594e99832e1db2699d37f0f9e3f92698c5d906de0bdc90747e585b6179c3f291e29a5b082474c4d299a6234a42f88d2c9a6317842f38d269a5734ac69985df1a61537e39a856f0e0153769d6813120b5536e0df8806a9b34d2421c80dd0a43148498945538a9e154c13d54d789de265aa6ac53b23c64e8c74754d38b9617141638612a9a31afc41947df8fbe186a3dec5e70f79533e27584ef09c225ba6f8c08f1be1533626c810d2595532e82c8a9ca9933cdc78581751d0d531613094818592092aa1dc6b906da509e19e931b8c9e1a4a986c5e724b143b60978e509c1b1744a4048ad862e1b52455c2091ff21d7ca1d855e8c4314e431b90f50b8d034687690548033034434f8019298a22ac1b8862081a30b340e8838900325314455837108de0344a4a88a38d7e1886181839c81a30b340e8930d11560dc40db8e0d01a21af431040d18d0a0b340e8930d11560dc40db811d1c1a1cfc2c1857d06a2136200cc2cd03a211bc00c852907121a14068401991561afc00c94270e7d006645588a30bba168400c48a386e2141c32f88a30b3e4c6a455c2cd2695006600c88ab1fe222b298dc46f0e7e41bc98d4de588963792a63c1bd03b153160e882cd1b2e0254986c89d07091cee0ba873a8c7f14ec33a863ea29b1ae41b68398a13345348a2815f213101be037930ca987373c1fb54c1803e00c409b54bf8bc21f22a5ed00f085e52ee22e843c9b5b03640628daca32f521c2259196a97306cc02a81b0a96f) (q (ReplayFast.packedGroup 6 0x5666938818aab2f41f464c50018d7e4002acac2f72a3548d66ea84652469564e7de9566ab23089c10b8036a79b141c9e6558f873214cc6cc8536aa3b1764a8e558d818e036c246558b86ea396a6dfc48508fe36faac4d3032019127633086950a92127297dc15906ad049e09392faab0f3a5c77d817b1e89561627f8a42a3bf152c80f4ca9a0aa1ffc3c187f50ee203448ef838c8b6f329c55d8ca90be215042db826517a150462709410ab0713bc270898eab03410c24e557f80ba0f52abec01d219955ee1b8819d2af352e4abbd0cd1139148624c8520aaeb07ec2e45573aade0d727facff50a014a560629294aae301640db4553858a154aab7c32102ca043419f4c5389c2314aab6c12d031524be27784eb125d55ae2758c40926713842778932a9af1384a6b556988be530aab3c1391df555960e880dcaac711f429b52358a2a48d2ab0c3030729556629b85330a3211f29acc32926b118be3179118aa1330cc7908c34a65b0c84a47932d021a0d729bcd3092641468e11191a2a65b4a7c9d047e986e60c849bc87e90679486e24d92a0a0e7543c7df4effa0962cda6d2c2d107191ed619287b498c7050c6264c0d8a2a54220a1c14314292ca624c8e34955f10c46ea414382864d5c77f4801887617123dac1b711ce374c21a8da523ad050e5b983811dfe313c5e0932d18c630340a1926f10022ca43da875f0ee2489488c8fe5155e07fc13185d706ee486a400c143025e55623dac7f516f1050e18b8fe920e63fbc70b8e4910021fd422d81bf1f06050c3b887b506cd4cb677f932d189d557e299851518254cb635d932d0a65200618b8fe920e63fbc70b8e490fea1ffc22d87710f063f941b3838d055e2002aaec1bf08b617e40ea8d12aa2f13bca8b480181de2002aadd2af04fe52fa77fceff189948c613186209dff2f0477f8c4516e6310462783172462199c25780b5164548c63339055100e1fd43f985070ee21d9c87b8fe5032e13fc24988ad0a7614f459192310f9e49b277fcc4d1dfe2852aacc4af1de1554e18b86671fde3fa484687f50fe61ffc83981bf0ee21d9c3c1845b1fca0d2c1c680ef11d53bfe1ba95591dfe3ef4aa9926f025e06dc21a81949dff55641c084ef079a25b409784af095a3bfaaacd559189e078462155599782312c6279055239e47ac3fa87f30ffe1dc43b387830cce30245b995579fca55561c6937f05b61f3aa01c5e12805554e7de945524dd55464058f209f7b43bc7de80d483c307843aa4f778362424c0c74b798d1a44143368b788c0f181c30480dc9d5f00fc75744e99faa3f2c7bb8f5f09d23f42a9ed53d1bd91f2613287c8aa9f14e4a89554d84ca3802aa5c2eb2a930be406e55478e661732aa2d0771139423e16d908e94a3195c32d8a50aa8707240d85541a9820d0a0f1c30303c554fe07b80aca38707fc7dd406980d2470a329c0690ca5544e0349512aa2301a4a88530780d24c1a829c06920a5293e0348a4ea38301a48e054d980d25362753c0691d4d537603494dc9f7b01a47de40d380d2034a8fec06923f9464e0349192a54301a4950509980d24262028c06900a118160348604a1bf01a486f539980d24e62858c06921614c4603493109c3701a470d41e380d2078a176c06905d90bf603482fca75b01a49d6529180d24a429a4c06926913b260348ec89d8b01a47624f7f80d23dfa116c06904594c060349300a5f301a497c529f80d24a7a1e4c0690791410603490409d8f01a47634d5780d2355a6cbc0691b2d36660348d9885df01a417747e980d21fa2802c0692009037603480dc88fb01a423e403780d200da3e6c7d50f9954f63a9858eaa7707fc872553984ca439aa9bc4a9115954d63b2863ea6bf153c9af553384c6171aa98c1ff25dd54be188909f096602d2a01c6df28061872951c7e1251131b69518c6ca73701a4a88939b006d1cce0348732a56301a4958552d80d2085494f85552a2552661319498906b1aa441a552b8ba61aaa981c06902664c0aa94c10d02c9046608c8164a3a715048e955278d720db4844552589524662401c6bf0a6d13a61d08802830313a40c0552386da548635f8398aa3f1afc1ce551d84560aaaa8dc6bf2a330dc41ce5517824641a20f0c50701a9076e2e985c68167078405981daaa2b1aec88353318bbe4a228cac2d700d5452628a9148902f4cc47f2406b8cd2177c8474069a32a205c0358069032550fe11282609f4314ec1ee855d1f423a3a9b5c5d726d544ce128943e858f17142e582c727ad061e0ea913301d6061a239c5e308e6186a012c033004a40346ab83daa94733fc1328beaa6471a7c353839ca34f319c6884eb98116024475c512389ea119c991445981960e121f2c45907c9194e34284d9234e194c32d9306972b19ac5ca409d889211d4891809c9d87023c04580911d854c1e8d693069317528c4c555138d2e1974a88c4a1093e00daa87cfc50c323e5aa86c5492912534aa85c68d0fea1f54847827f0b6d4f1633485df2456424491d908f0ff64f1436f80f30c3542463349090a00f1524803539583d60ad41355351a72a4d4403955038ba6155c13785c6a14705e485154f58e9e171a893c373224d529e6838d0ca71311a49c451c3812e470a467c08d119d52860e4811aa853311c1e28ca6a84b031406c848e9fdf3fa47f791fa9c0f) (ReplayFast.packedGroup 6 0x9241ac835d039a0db4ab786671152229c278882321362072454d3a1042a52b4a4791fd1415229e454909b114d282ea5683210d0609241ac932d23260fcc8a293dd2411281648983210d0609241ac835d039a198c87c85b9023204540b286570a72043472394cf03fe41548e788070fea141c7fc84ff0abe33aa2dcc3210d0609241ac835d039a43e48958d67070a16e4066887a92270c84341824906b20d740e6866312260db49d094ad2ade2f7464c89918d2e211424c92a092270c84341824906b20d740e690f90cc644ac6b38385019a16e40ff887b023255bc29c94cf06ea1b6452c487b86421a0c124835d0cc6057c941929e8b73391c9b7826086d716842b6868918c60dac2dc891306da21ec5ca89f30d161fec36f899106da2894501c12f24d527ce96a8c54922721ec5ca84eb239e280c5ca93ad078a42840ff92ef140a554c505487b972a21ec1b684eb0d161fd43fd8ff90dbe244c4c8c6bf2a3e548c1688fe30c3e07448fa49139a06289468788e1aa764bba43dcb9509d656ac61e93ef175d16e61b585a10ada21ec3448c63132216e44708fbd239e27cc51d89131f062812470cb9513221a2c3ff8783239e2a144c891cf172a1a2c3ff87830fea1e9c3b88ff9275a0f14850855d03fe528c31d84b5023e23841ba83430cb638d456548e1972a23822dccb95132240847de8a630b724fbc5d345b98b72291a565cbbb24be2a5a523ccd513622fec0a483171c91264627284f1132e253c4a08921131a264418b82650bc214f4873487b86d616843448c6324062e5434587f51ff221ec5238b9f22a62e72523d1cf199a2fb47c189a090f72e5434587f51ff2340c8a98d0e8b732e543458417a69e1fd21b5c5a10d12318c2b68acb06d6105c27585b90cce21ec8e78a0393e62e8c97781ff214121ee82a87f50cce4eb49a790a103fe528c977876d032e280a2dcc4172b5630f42dc8bae882f0db488b94b12a3e548c4728fe307e656ea1b5cacb0d0216843448c630ada13ac20b836b20aa3ef43fa8ff90faa21ec4f989c513de556c872487ba0aa1fd43b88fbd239e28145948a4686d70dac5d78ba70b732d8c544826517362abc2dc436b8cda1a2c3fa8ff90ee20dac8a98a632a36226c67c85211fc50dae5728bfb1a42099418b8ced1d320daa20bc4b719c6408482a87f50ffe3fe43c1841710f6454c542cb6f1509105e81090550ffe1e0c3fd87950fea1dc49d6934f078a528c3b68e5f032e0f6487b84171fd62eeaa51cc2f2aa62f9a9d6d0550fe63fb43339509239e5692810d5ab187a2ebc4a583c5169530f6336868b0fea1ffc9a7878315de497c61e4ce38d221fd47fc8ce30eda065c8108a0313e6454c4f74a038ee243dc5018a05269f3fe48a950219ff256ac8a98a6299c727ac4ff8ce32aa6473c6174ce38cda56ac9f78a6295971a042d08689159628941ba8db1025e4bbc32c8325036a088c94f83f3036e4334810913295971a045128acb222e571c01a83f32b892b2e51283750b421a249378c630cc61b045f08aca972f088c02e834495972b2c5cb866d0d161fd47fc934f22a6338a9a7d04917d54b3e1f995c296df497c5b74be18d2e4a32565cacb19c609945f04feb871a18647f74a138bc24a22505ca132492138450548e18d1a1ffc3c187f30ece427c5098feb11c228127f5d25f259d2d2e8a887bb0ff613bc34849ab94564b5451848e18cda2384aaa904891cb4c049d648e1ab52272ca7488fc8d874d3c087889c8d1f3fac5a6454593564a2c4d845438cda2d2c47088e519fe444c8d8868f009212ac09087f51c3e1dc42a285430d861cac1088beb294635caaf6c7670e295716ae190351c8a088cae255eb995e57a62f08feeabcf086caa0557b818a55eaaf2cb3725162d4aaf1c87d1305578625a849519054eb69d680312561577e68e8d191a4649362f88fee9cbf145492648f791ee382c4764b5186ea546c44d95c705ee0c0c01980210bb64334a688e5f036529865a88b36940f12d424a8c86939b27d453089cd1d52281aaeed5232bb747540e68192a963088c09894b0abb3138451b522f89321454917499389c213bc4c94feb974a26b47f58cd2abaf0dbc17b951eabab138466955d38cd619b45c855d18bc2346aae7c30f16bd4dee88c922316b94d467968e8d1e7a4d44778401f803e084c9bd55cd8272456c77d55b78cd256daae5c4ef136d2fc67548bf0ab5756ac5d3499d89de2672ae4c13f067d38762ea86611c394c2e9858aa8ab8f570411182152b794936290849925c24932ae2d1fd2999570e32d8325259557061ba8dc9068a04cc98055bfa6060d0aadec37526064c0419f55bb83a2073426d55b9976a3aa460d554186465502a9cc3172a7156de335866d171d2fde55e95a917a529d659b8a752b522c2a570cd1d174a2b84ad48bf6ab6b4a9c29a55b3844a4bbaad8c1cb0a5156be33386aea6c34d841c44a119a1a2e8456b95a917dd280e508955314051ed63318db106ea04bc97786550f6956b61e68facab5734845728bfb2b53099482455a795fa250caaec1232415419e7f487ff0f063fbc22d908d071a06fca4b487d8cda0c3c833487b96d6250c43e887b1746201c70b955d20f95696aa98bf4950332a454055a386ee3acaad0c435036d567e0aa9359049e0642aced2e7026d566e02b805b036d)))) (q (q (ReplayFast.packedGroup 6 0xc6426241858cda030c7f482030ff61f143fa87d514aa01dc47b95df0cda05247f487f3208a1254261908308ae1ff43709249078e12cc0ea4181892a06142d085a7030224d48c589a8830315040c041d3936624dc1878fda830b16ac06185a11fd21fd43af929b08022ce403b8b348303387c498407782923fa43f9876729d21ff437087fb0dbe1f14336854114aa0f7c99890910bbe01aca4e857905be0194119874704d2074c3a18181030a351401e8076818740dc34587f51ff217cc0618b6522a62dac2cb8b6516d240dc34587fb0f8a2db42a285a316e1030e81b868b0fea17cc7fc80c30b2e050c107895d22a6308a107d15312c5030e81b868b0fea17cc3fd86df0f8a3fe44ac8c0b184a454c611820f065a08942d18c2701863d624acd0370d1617cc3f990450ff61f14589896512b212541a4c5411fb60f742bd834921052c4e81b868b0fe617cc8228149092a420c60c90370d161fd42a083dd115a2eca4aecb9f276e53822f9cb670b42100481b868b0ff61b7c3e287f50faa16ac2f98c25184e15042ef83cb00d652742bb8449272e03cc80c45f38b5640dc2d38c190d161fd42a085f3183a257424a88ad176d257634587f30ece53a49e2420f92ba21f458940c38a82295484885df00d652740f3950b01e60b84061820e9743438c2bb45f38a8225a44b184950be52e7ea7093af2b0d2b7e331958a88e711cc56f45f3915a4f120eac1490302060c0e981d522810f7e2a085f307be15da52ac5410bea4e2a262c68b0ffa1b843f9904502920604262818303aa0e8452a4b9b969a2dda5ccc68b0ff61b7c94485e117552dbe4d48cd129d22fca5a8c2a305561d3c99449e993ea27a42a289f0969b150484885df00d6098c2bc82d1054208c49944a1181c228425a5c54723bd1ed68e587b482871a240a1402586ea00923e8c0e10fa114462268510906b1a7441a468f81e21a3a0eec0f103b92ca60748de495c31ae44474acb80664c52563c08d1d712a161a894f2828b018c0a2449783e21e1a085c10b092d298ea5985c688ef112423b4a5580c2409a523c32128dd28460238db49417195c98f4a05893253624ecc40b232d20b624c882c919b06fc6dc4511837e144241ac6a310691fc6ac18cd8800f0ae4003468f88964ed20eec1bf03b919d62e992dc8bcb500456c45458cea474a116c22d2b81105e10184170d1216742cb8c630a8a17943f895eb0d1d1fc633693ee8bcb0ddc34887f50ee21d7c825811f13b115163368b3727de275a239c81717e90e464738a6f1d522c120b7c56d1416080418787ff0f061fcc3b38fed0ff61b7c0b78a05069f15144d6416f931a23346698473207e4a241c885e503a605bc3f8834e9417248c56387f3140b0c3caf643c1878214fc2ae49d9836e06c40268197267243dc0b88952882f168410181390d123bec2cb915b13b2318c20b869093e7377c74b49d7969e2bf4af48b4c939b2ce457b95e9167926fe02e8d9493734ebc0b383251c89264610e89911b2926ae27784eb12b122a627084ef129d0d0e12382eb04c1080e2ce8203068651544114343840652ac2cb86890b42318c1a1821d224e0bdc4c8912f0b420dcc2cb83cd115236524c8c055009e53fc130491385560aa4474c2eb04f50d0e1a182031eaa52ac327865b0b3a208c2dc92cf2b8d22a67aa86590cb6449c2d0821d2b8e04cc45485a10b3a53fc2c48257077650dc3b048a99eaa0874130804d011244b406394f690ff37542328e5e8687080c2cb94ab0b4208741b9868918c61a244bb83cd070222a41a193af1e3621fc7e548a987020c940b388a710fe3c6a453c3811f9521fe1e283ec8407165c1014823935628b22dcd35d116113c61d793688407167410143ed970232040a4898086d756e454f420387da080c8e5836b14590fb6101836b07da574c278868b0fea3fe43b88ae1139a0dd409792ef03fe06c48728197175a43dc60144f1abaa574c27084ad213e33721f6c36b0d120fb496385a118c613ac2788ae10d161db49f787f5032e2eb4a0f8c0287db284434485a1234d080e1b582030d060c84124835906ba07341f6836d274255bc5ee946f0b7223a445445b9a1de2d421f6c20306421a0c124835906ba07341b5866321f20fb4ab7816526f20dd408685391c8e07fc4c992c9249629521f6c5a10b71080e1b5856d258e0fb44c9868b0fea1dc4101911710462d444e64203a58e264c34587f50faa23dc3ff87830fe63fb457088a7175a21fc5b88947150e2e445af8bb11696444446b906b04060e3470b83c707860c7c28481bf05b20b4c85548a78d161fcc3b388a7111a300caa98c3a911b1a2c3ff87830fe6427c46b83c707860c5c18c831b177a22343658fef211a0e342fb94db13ad235e29e909f09521b5a453c9bf19c253a460343ed86d64b1c34687f50ee21a0434488a7139a235c57084f10932397c1f68c6327de2eb46978e351805235e27784ad1372427c4d648a7a58e1a343fa877110472b5c6868ba11d522fba278ccf517322fa4ad48ad086d716841b58321049213c48e592f3104628c48e78a2a904727cc40e4459819a116240ec4eb09c2316a278c36b06421a0c124835906ba07342d08663122628141b693a1295a55bc5ee84f120fa473c2ee899111ae52b41248683265a464c1f9858e89e34e840ff83210d06) (ReplayFast.packedGroup 6 0x1fec3b887d50dbe081c1df820307be0fb4af48417098637543b68431032e0f2c87b8c0089872b4c9988cf2882f2fc456d43ed8302061c10383bf04060f7c1f6924d2aa62ffa1f6cc072b522bc21efc22506ea19b434587ff0f061fcc7f687f50ee21764a0283df2bd22f6a1efc27d180e41447f7924d211a0e342fb85f9037e22ec47a9496877f081c0c38181077e165c336868b0fe63fb43fd86df0fea1d7c0e995e9069257949988a7686930c3c825929b09563f6c4db41d38692412c94d84ab03a50efe103866d0d161ffc3c18181002e08842ec85970a4e169c6d28b50869329848fd8b54840f19b40c3868b0fea1dc40c080170402080c1038349077e381c8e7930a86932a9c7548bbc840f176482f822506ea39bc116833d0752193cae14201830e060400b82010b2e19b434587f50faa1d7c1a48dd50862081c1e583bfa39e30e21c8c60b1f890806336868b0fea1d7c1004349962a4a6c4af420184022c5a103c969163e545c5de4201a53625820c3c5a3030308040c3866d03021a2c3fa8771040e080c1ef95df1d5257a45fd42078cda1a2c3fa875f13ae0efc94d95e91359060610081870cda005c25b853d03023fa40c1911124921fd43fd87d50f8a1b7c7058349040612a44568207072257a49988c00872319b44468c06840f2a541038a9886933fa43fa866d2492060c29e8a752bd212a44568b0c830f061c101834907210f7e56e924d15c9061e3368017096e1a2c3fa87f30ffe1d7c7f687830692061c1df90511fde17dc2fc908d071a536c077850d0f3622dc45c80be877f2d3c94d89b0869319b434587f51ff2454c2d5814284030d241018201072332bc9268ca68693080400b8527069257ac65543498b3a0614107c1ff0d9a2cca100c0170402080c0c1866d249244449f7853d1fd21fec293827d096e083c17d85d70b564df462785f12851083e1078cb72bd232ca107cfe90ff61b7c3e2866d249a3304103c04b0bbe4244a4e857703ce083ca3b4201830619b49f78b230b5627320c1cfe90fe619b40c1418792c64a6c58c41818302080c00b866d096e061c9f78c08830f10042d5853d0cda1a2c3fd87c5183a30642ef8ba1237106162d5807683070c3c46b41818cda2c444ad812320d22ed20b7c64f2b860fa4980414592463aa44a8407785f6175c5a8401780ee005c5c24077802e321400b8985002e01dc10195b70d161fcc3b394e917a9030e396821080ef005c5c280170d221fd459b875f2536261200bc0c300ee0514101816f002e168c0c0401782de051410195b70d161fec3e287f50faa01dc00b85d90b4606140c38b9103062e3a0c3cb830a8248f42a285f1176106165ba8b77030701ac93082d104c6512a0a2c077002e030c34887fb0dbe06142cb85a32b6e0d240c18391030e2bfc4a381452349061e34887fb0f8a15145cc8a82828b125434887fd0dc21fcc82287fb0f8a1fd43d38aff128e22045d48a87024615041ef923d07ba08041038187096a17d484183bf02890e465ba8a7b26622dda1a4c5972b6e168c2ad86910ff61f1411085d906922e445a68b8e86931a443fd87c52b6e0d247ac827d07222d441bb89e88723097c12a8e971ede00fc0f282110e5642dc11d8eab0a8217d491e434997362dd2119c14322a6569a0c2c0770d221fd47fc80170286454c0c28b8c82df1a443fa8ff9002e01dc0a19153170101de00b80c31fd21fec36f823302de080c1c880770692130c64343499fd21fcc82287fb0f8a2fdc24a866d069101de7f487fb0dbe01dc6259331188d01de558891f155a01dc559439182de0e441018233002e19b47f487f50f4e1fec3e28373044a0d1486c811f077a281c5a695e087230e440b7c16f0b2e08cc7f487f50ebe2734187904b2bc612ac7ed416f8d12005c06182331fd21fd43af866d0b5e050c9f783ed13ae488c0b7904a87db08cc00b8689082e16ba119c5a304660e461018fe90fe64114336801702864fbc65383ed19020f748414233802e168c33684c51c6e38e47f487f50ee21d7c1e682331f5a12cc8258390898b04e4ae68efb27de09a691989ce846719b462193ef0a85060e5c88b8f266229fa0c0d5b70d161fec36f8b8714fa4cc45c14017802e16ac0618203030210042d395b70d161fec36f87c50fea0cb4119849510ea2e1c8ab8b8117064654848949d0daa49241e183c707be07bc69c84b3127e1ffc3c187fd0dc240fc0a28182846756dc34587fb0dbe1f143fa82331719005e0c08b7b030224fc2d385ab0186060420085a1092a19ac34887fd0dc21fec36f87c50fea1f545c091110a7a492470583c3078e1b5457b8b8710e62e0c19781e9062a0f7ca4e818728f2005a0c2c4950cd61a443fa8b810a7a1b5457b831116b106060c0897b018606040c282030b5610042d382688987320c9988ab684d30cb47f487fb0dbe1f143fa866d190208ce3ea91110a7a49241e38c8719064cc484885df0796079c2bb9397041f0834398878e830b06047f487f50ebe4a6c59641818186060410181850b5612542d38983065a3fa43fa866d0a823f6c456831b063225447f487fb0dbe1fd43ea866d2222492470583c3078e07544aa93311239075613e820d102a1b4a0c2c5ab030210042d380c31fd21fcc3b38203030a22ec5b784951fd21fd4336853d24920f1c36a84b30636)) (q (ReplayFast.packedGroup 6 0x1dc4239866d0d1a1fd43b887f30ece0c3c05a86cd00924ecc9fd820510b62a5c87b8fe526fe1b741a6904f055e09ac3e787430a76042c9c042a98cda1a343ff87830fea1dc4366830f016a01247f294fb071908ce1198145145508ce0a280170cda1a343fa875f0466237c3b8819721ee2f52119c11f025e3bfa0eac145193d06360a28c1a82d7025c04982a88237046cae440ab825e0dd40db81b1086a06348498dd50a2a02ac298414583aa051435d816b0cda14cc28385150d1a1fcc7f690511931075633682330d1a1ffc3c187f31fda1fd43b8816b028a005c0b683df193247ec828928b071a242c2fc85f71182230c0ea43df8eda4e0c5eb928b17b5075607781d4846705140b58c131baa119428a849923ee10c433683df0d1a1fd43ea8c1d079608cc61c43df8d76557a1b5c2d1241d08ce3f98fed0ff61b7c2f0823324fd0c0623291f68467141ca54861a828b0514336868d0fea1dc455c8ea9179d0516512801728aa0514336868d0fea1d7c1ef8b30828b28941198017060256cc0a2430186d6168c65095e9194908ce512801728aa2cc40b5852706d6168c36681ff0bb20c020c3ca1909ca28ca0b5c233030e05ac00b850d082f04bc1ba81b7082e06c2119c4a70466208a286c4e1144113162708cd4894f05ac00b945503a5061e253816b0406061a253c16b06ea005c09781b1202e06dc119843503150d3e1ba8a24828b05141a74417886a2b22119c01728aa05aa0c1c4eb09c22c920b5c18302d6138459641838cda1a343fa875f209612bc0b5c16b0306208a0b5c16b0466168c4e6423382d608cc2d18417094e57a456284c38cda49ca253cac12b522f5a20bc66d0d1a1fd43af904b0d9a07fc18787ff0f061dc42ec8377280a165c2558fdb17a50c062cb8ca1193a0c0490c8e06860332740358ca08307168c0b5c017030605ac18084e1167d0c0633692d282d719b434687f50ebe0c048259221023e0fb40b595d887db13ac629418387da27440c18a2687db0fb459983ed06d6105c72689cc882f19b49f78b2287db19b434687f50ebe412c08f81830cda1a343fa877107da237c9c18bd087db2f44ad48aba86d7326c0c18b308297052c1a6434f97d656a456a431b8182033418541d386e6175c893821d05f63d5409882ab03a602a2119ca09002e0c6cad98c15002e0d3c336918f0d161fd411983ed0ee20daa1f6c77111be065c87b8bb4846719b4119868a869f19b40b5868d0467047c119431b802e305418d816b0cda463c34587f51ff2305c8a98c088637047c097866d0d1a08ce3fa875f20962c420b5d143202e06c40d786a30a6614dc0e78da7003a05aa0a2c66d0d161fd47fc88e0802f005c0a2823309de2512119c145046619b44b3868d0ffe1e0c3f98fed103e20844dd91fb20a2116c1c6942101de0acc0eac1bf214d05160a28233127d051611981d50cda005c34687f50fe61dc47f6814506363aa44a6431ba5a224b48fd85f10b2a24920a2c01703aa08cc336868d0fea1dc47fc84ad22a2051218cc4eb12e90c06336868d0fea1d7c180904a83ab19b400b868d0fe63fb411981d50b46169c27589751e4225e20eac01703aa13ac0a141d5846619b434687f31fda005c1f685ab069e19b434687f50faa0cb429e8e0b213e3ff402583c3094e1b5418d831903a90fb633680170d1a1fcc7f6823307da24bc49d91fb1e4217c449b859b12690fb600b866d0d1a1fd43af83df895e412a180c4b1213d08ce277801684030fcc96541d38bae031c18094f7054506062cb82210bb2169c5a8401783022e140c089e7002e074c1018181256a1fcc7f68b8717063a245c540178b46060400b81d3040208cc10183bf0fae1fdc8368b82877f29f45c08b5916fa09945578e008467198c47383811c51074e0c081d304660efc1ef8b01239e2bfa1efc6910ff61b7c1ef83ed0692246c654894a87db29e45098b6287bf251c1a48b5e877f2bcc49e812321e22d5a1a4c12321e108ce2d181810d221fd47fc85ab0ebe08ca0e9c181002e149c34887fb0f8a074c1a482210bb2165c2d38b5105a22e1c9328b4d255e2eaa1a4c0170302074c34887f50ebe569c34887f51ff22e1c1a4915302850d265c585e10b420e42100c18116fd074e34887f51ff2149c2d1820103fe43945c0418183a6060451541d38692080c0c081d30cda1a2c3f98fed197232c47448cbc869319b40c0868b0fea1d7c59b904b03a6005c3f98fed0ee24a04649876d10fe065c34090f7180a300c7448bfc840f0e844ec41d38b46005c0c0866d0d161fd43b881d3040e080c1a483df077e2fd487b81970eda33aa1dfc203077d0f7e67f83bf8cda1a2c3ff87830fea1dc47fc8abf19622f5440b8fba8693081c1018181186e168c336868b0fea3fe4619853b233254dc5dd420783a619b40c0868b0ffe1e0c3fa87710ebe2cdc1878331040e0d2440b929b12a50d2694d8926840f2cdc94d896683a7074c00b85270bae19b40c0868b0ffe1e0c3fa8771040e0874a028bd4840f005c293866d03021a2c3fa875f166e488c0ff82018b3a06120e9cc1b030306041018207030f28a49268a308303081c0c08201077e061c2cb866d0d161fcc7f687fb0dbe1fd43af81d32bd2297c1a4933113850efe1038181002e08842cb8527030a208a103c1810cda005c0c3868b0fea) (q (ReplayFast.packedGroup 6 0x125c844862b0b5e051c88b95c70aa200d463187610ea6160c2c4826105ee4cfc370462b86da1af40a3867b1f7a25c401388330c560e72398c761188519ee097867a8dc317342ed45859d3e100c750406d8b0a0982014c02900d917ce3a98870846708cc34544a590423a1a24bc2490dc1091e1238c6888e717cc2394247a40612920a3c7b1028e0db433188750e621e6c0a3836d048e125c9d095410a1a223470685ae892f08941e6849714291f5e7b781791e15125e0a38731048e087424b87d70ec1125e3a990bd296a17142e6849729491f5e12393e30a8739fc25342478e621e6c0a3869506da153c2cf85970a861f5c2869035068a09843278c631b2a1624123858500aa1d84440935f294a4f3c1c448818ba631d23ebc79b0b3e051c2a786950a86165c1e68c630fae087410a81470e621d843a9854f0b0637b42e6878729491f5e3cd81470a9e1a542a1836d0b2e167c4bb848711460f34245845f094e318a398c79b028e0db418282f704b64e84aa0850d206a0d14706864f0cb24cfc6ca80210fae1cc4a1d85ae8e63445c182859f18c61d8412a93cf0e611f5e3a992550b991e9e35f958e8f370db43d393a1206a0c8c3cd86bd0fad1e6e3d393a111021e6a446c6b90b3e17e2440c14729621e9c81a8659064a0c8c17b933f10fe0f349d0888118c616bcaee84870ec21d4c2c185cc91031e9ca1d487f9c1a3b2437d48758d7a361a439c48b08c6437c067954690e342f42e647a786da096c3d3485b9bea1c42411cf7b1ef2100c7be406d9f6601b474b48219ed2102c7b6481fa91a171a40ac5c70b92026439947fd86da1ae41ce47d7860a16742fc41479c4a051a33dc36d0cf60e623e6d035064617e23e0d26723b11e3e62a8cdf09be31da0a3c147145502a62ec80a8828f0db4331878f028e097481a83450caa193c32c804f2b391ee60198021026d1d1e6ca8344828f051c3c7836d0e8e579c10182251cc64e7c88b8d9500ba39bc35085f92b1e2892119c7fb0f8a08ca3c7c78f0f630db412f87a7aa3e28923cdd5db07291e3e1b6878f07b657741b690350cb60f6c0c991d5202e073cac2478f844a051c3a3c689040616ba171c2e30a651d0e34183588e6342c46b8858e8dc30db4190868306b20df419086832ae502a61a281310cc6547415180a9018e43722a1c36d0cc6150a369c2cd26c119ee19f8a85031517ce8d585f283bf03a40ef45f9a98a0e5a2fac36d0cc604dc6ca83250226410c12d865d0b671d141cb459b88c214ca252c9a509ce333a20bcfc11f7216cc7c3402980523a542048e9080531034014423983ca537c11c43d38cb20eea0a3c36d028e0f4c35f841712ee3ffca1d89b90d26193c33d9115067e182c02d813700660fec12e84a518e23c647db8e9b097a05e44b744a5894a166c74d44a58bc217c426f8cd6882f105c62683d3082e1afc25283908a87523c523868325cd12961b68597094a0c84341911b06fa0924ab944a593723c5425289f7029228fa253c5431f59105e2cf84a70bea105c4dc860b23563c6448289e50292285a253c4a70be912964848901092a19e4252890e894f167c2d284171372129c0a285f90dc228da2fcc5a5256617e44f741458da612540a285f90cf21292370d1530f7e1ee451c89cb296e27f2369c98f124225044a785410bbe54e22fcd1530f7e1ec44f44145828a248c4d485f912a1129629e83c5094a0c5c48145f98f9a52da2faca3d082e26e448a89f50292167c533860b224a29721e9c5f5145e25c41b686b90d26509c327867b067e182c1e991ab1f8917d6532897106da1ae434994270c9e19ec19f860b07a63f142f9cc7118f5051e0a38a2f06da547c35f92c1284e0964aee4147945e0db435c943b028e182c4388d071f8a3a6c50d859b882610347d792b91f6d165606d87c08aef0744a4a80db0711151619e833f00b640721c8cd290721150e74b84071f65149e1e28495094914364df8344894f0db417b8991224d11ce6378c7887a7016c09b803307f63ecc2d2825d07a627ca20bc36d2742523c190867f148e043495443df8d0a057460643bf89c213acab59235187d0c0634b8eb2855348fc346423391ba31f464c8c41247232420eac4e1184505164d685451351042e8119193262102d633486671a1502ae90f93cd2481005e00b80b51709005e05a810b028a02ac00b8b7d0a2a0754298838124ca2e2c23885a71f4a08cc135c5e10fbd08ce2758b7683ab14546ea84990601042e2d18016815702d44f38017028a02d45b380ab0b462dec5c38a7d09c20b6c9578b8a81572df434b866111ce2e5434687fb0f8a2dec5c385a70b2e2dcc2a28b82802f005c05a814503aa042c0558b8b13d6375421891050fea1f5490f820313e102aea2a80aa821702d44f380b51702042c0eac1d5016a2e020eac0b5028a07545c591050fea1fec3ea8b7d077e149c28a8dd5093214cc21884650d421aec90f91f728062ea20eac0b515ee2dec335952f16b1042e00b810b0a7a54c47fe418d83fe18e20a2c0b516fd042e10195b6816b02d40a2866d002e1a343fa8771145604bc1ba8bd5270606c205ac145166e02d42ad8c1b17aa19b434687f50ebe488c3ff87830ee2205c15440b5828a28ac05a801703aa08cc0558416816b005c0b681450466063459b86cd0cda1a343ff87830fea) (ReplayFast.packedGroup 6 0x523c19f8655045a445c98083250cb6288c126c43b2791058e0a38fbd06da058c523802b00de051c35f82a106721514126837b06fa11f445180dd044a0ab41c18900849b0e5c126835682c70a8410e836d028e228c33184972a36096437581628aef07fc2894497854209741508223028e04dc089810f06da1afc19c822500de198c24b83970e8a16842d68a230eda1a1ca6885f50b7a1972289ca27145a28a43728a30892f096c150c1470d7e0db40378663206a0f6c32a864f0cb208b4ace808105420db41ed806f0b421f32150c7a7028d08b6451951b05ee058e44d951b20020a847f1414780de16ac03781630b5a08b4a478147137216844c5825d02e215da0a3c36d02c60cfc116948f222e088c0a3416380de16ac116851310ee08b40378a2502c6125c2d6837d025605944c5857704ba3c2243bc25b0729144e037822d042a088c0b188770b421a142d682250672198c46588dd11c2195c2ac802f07d20ebc84c8507120211c4482891b1a22342468a8d290a25246ea0a94171e2e3292482cca3100e3292480c25d085d2386116887702c628940378215044604ac2d088cb0672238246ec22d10ee01bc10a822302c6289409585a111960ce433188dd11eb23e498348e186da198c8aa9307266a024c0d948dd8e661c3464648cb8d2a182c12d80b090ef058c342822d067209441ac47fd8aaa205481286128aef26944d189a723d6267a0b1c06f0b56058a24dc4ef134d058e0b1822d222e0854512930310ee126c19c82230cc6323434b9511072a1ff42bb868722d213f228fc5550b99058e0378163091f16b46514163944a04ac646852102c608b41119117042a47f4981806f07d221dc24d822503fe0db450584db1066147c247843b29a61a841ce488d8bbe574243bc5a100dd21d693484fe9067267491d94168b6710e46f1449b84b608b2150c1c91b7508b603785ab00de40d432785ad045a262c88b866306da0d1432a865906460a849a98081010a196c2d08257223a418421283bb191a10ec30582e4854301bc2d5806f206a4e8419182a104c2168443a448fa56a1fd43f987d51fda329464f80ab19390a8603793a1222e0bc418182f7144a570411689b905420f9c06e8f092af62662150c06f144a40d411693a106da0d1488b83250646570409985ad13160bc417b85a104960c0c32c865b091e182c15083bb084e0b92150c3ab0541123e13986590cb60a8476485cd1fba4d1a150c6590cb610bc1dd8dad21bd08b69d0836d00de0d1481a9117144a04cc0b7422b8c9e1084ae1414782de01be0a3806f06da097ca8f421ba14a0224027834484030a8415585d321b9051e037814704ba4e820a3ca2500de0db40a3812f28aa56820a3d1172b8e00840378089018e03141818389072901be46e8fbd00de4e840a3825b0d320db42d941479c4a01bc9cf806f028e0c84a5693a10cc6080434288cb0182033c247802f18861d8434282511a760d72100c06f295a0c840a388dd291e04ac9d0952711ed01be46e8fbd11ba01bc32a8db106da20cca93833c80df23740a3836d00de086c100822b1cd64364898900525de3724ae083a90c9e4b2a10dc6bd26d5080688b806f11ba515403788dd028e0db4ae3821d1eaa0bdc01a80330936193c446406f90ee168c88b88dd10ee08b4010836d028e40140378395040206dcaa188f4840300d40978201290250fa037c8771cc6445c46e8877045a00d499f854b004200cc1b68147025e086c178830304b641ec32795c300de11942b593490d424cdc6dd420180661a04100421b8ba221fc9c793410672086ca46487790ee23841b686bd0739238646e836d11c20cfc099812b067a445c0a3866311ee19f473c8d57093619742aa85da91ef198c2d7921b2b8d238643b88dd028e0db4470812f25de062c1ca839d1e9a056c02b88f5a55a0e22470c3250c9e196c88b88dd028e571c82b88e0911b223413092cb0b1216ba43bc25b060a23740a391172b820bc4181887707624d24646487791ba3724327836d028e445c97795c1068a04ac47a865b229a331426e81d110ed23d6327865b11c34b2c1f985ae91bb289446e836d2a3d237651287a7a22e0db43d3487790ee1ff210dc663043522de2c482608f9b0db43e648779fc6453243ad481072921c634091930b1d01be5cb806e906749bc0134821a0ee21da316c5370a6603fc31687c188c2122a221ca5b0066110a3d8c3c513591e6e7e984111f951b862a485d1238116163708585080e10447e746e19f923a742058fc68cf71a542a7867a8a8f365c8c4421b8436151c33dcf81243600da14ed16f29a5051e33d829d028e0db4a478345067e0964192839d072a3d34a39818f009919ee14e8147025e04cc04480c7018a0c0c1ca825d0c574e841c4429d853a549ca1d45f99e463c74741429d828e1b847de829d079a15a44bf829d028e1b849d0903902ce3c2214ec67b06da4e7433d8147222e08b42a5829d0d4208942b5429d8cf6051c86c9117045a008401a862b1006499c2ad836d0f3608942cb8e0d1cde17e413c829d04aa3a5c7df8f591f123b447b7828329091e6e31588030f8118ae0a38fbd0c56121a33dc1470cf61b8609781948cf718ac33d86e10b5e125c35f87c118c51b8635f84868cf7051c7de862b090e0db433181470cf625dc01386ab0b5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d4673442f82360ea42178489844a3832217c11b006a36a41da8021028e0e0401182fd1c5211b433185830b5e170480894d307d210942e9868704c243342448dce85fb02641d895c6823710bc2d4811a836b13f4281846f2b61046e21785a50236008c39588731b6204bc32d86590b5a0f341dd81b505f91cae21785ad0e551ff6a6980db02c51cae21785a5079a10bc2cf85c10436121c39845c1818e032430945bb8c161ccc2e085bb019a1ff2358c65b0cb21ac2217c0230e5610ba412c487079a2092395d2ef025e09740ca46b1877623e4ae3442f828e0e04358842e8deb15542fa46b18b5649bc7d2460185820c2a244c339036d10be08d802309121684305842f010210ac12e833d0cb6196419183bb11f256f2217c4890b4e051c2d0842f055a2e5c1ea83ad0c0207fc526898b25961994651807d80fa505a300c14707020cf432795c313163e92217c42f08c61caa244c14724de293208dc023013211a4ae38033023604bc24485a90b3e184c30580d7087641dc0d844898046046c977812f2b660264ae383ab08d2209424485ab0e55122624480830329046e01180992b8e0eac234915d028e0e0433186b11b920894221811b0c0216a42cf86132b1a24044b88fa48c031a1c412867d0c021684243411b8cc6457401180992b8e1ac40a3811b0de920964808c630e2709743b046f58a0a19f600b8ca28887008401a809922d2544c37a411b876e0eac08d867d0d2a1a5c22146b18e261ac2395d58d0b42184a389c0230132571c2d085ab0a0a182a358c64f2b86051c4b88a4c8a0b10ec64642fb8ce61abca77880c83a728a491d8a2e823719f48b540a988760eea011c02310e6051c3588f55043a449c32d865903a6168c2cb85d92262436428288e50756098c05494d30236032438c82ab05a228244f393e113fd02a6439821d0bb214147aa83230c9e195432d88e90151046e08d8e3083a71ac410e81d310262892106ce9d20fe3b520e9c6b11eaa0c8c10e8023041a0bec0e985d728da0aac136859d0e2650b2106ca25041a2242129c3b107ce534a106c5a1144a1ac4011814707020f346318877002e14342d78f550646193c32a865b224e0874439816d0cc60cb42b68253041a3d72129c90504a622dc10042538d42031c06d91910a6d083613e82eb289a09ec76a8f8b008a079c106872b0e5a42dc37488251b423dd41298e9c90ef051c01186b1043a449c7aa88730ba6417c47285af10ee318c1e6838114ae0f147ce48778ba6318c1e6838110ee241615588b78e26485c45b858490ef174c32c864f10ee37b41d8944490ef513417c8c63079a09f41c0816d0c0e06e42758fcb1db23d7c7a4804b1a911416a2782a28237534c06c846f02361412358c8770b5221dc51281470cc61ac451744d58a2a135243bc023028e21cc33188770b4a08941a2833d0252196c32a864f0cb20c8c11587a690ef289443b8891945a28c451485e70a263fc40ff8813145d21de0a383810b3e28bc7d285a109d6318a439c22321a1218621d849f07751f36019802f0f3710eca8893c88e8f3f2c286c3c519590d0e4308265112108ae70685d11d920b1a011c907004628942d68343043a449c3a380811eaa051c1c0850d064a51ac6d7822b0a611ac683780168687051c3d38a250686198c837434380460d0c11281ff0b42144a33dc9bd136a4f9c4d7452d8c1623721a1c9070686008a286d3af28d50d0e3a38081068a21dc784407da1f6267203bc0d7018a0db2011c023043601f412e87468047008c0a38381144a14347aa821d224e01dc32d864f064a204c3dc852d1f4a25dc9d4851d259611ac98c83432a9222da296c2a51b5e031406c848b0a611436512850d067e193c9ba81470a1a0cfc3278381144a14b40b8867b123514b61c0933926a114360a383810f7214b42d28225067a14342d1865b0c9e165c70688770f36005c30594cd1a5225dc7ea452d8f72051c51292470a5a47342cf85a90f9a21cc23886b70d2619948e683811e123e9488a92d90d6e14cc28386b1101e245436f87df1fce179c49248738f720fec92387458ec22852296c745028e0e042968e290cc618a233dcc0d12f914b60a3838110ee1bfc3a287b92982289433193cf023619ec00e82232562196c327887308c214b4245862d018e09841258589299a246a439c65b09fe21ca33dc745028e0e0443b86ff144a198c09b89052016176c33d891b92ee3e92482d3eb10e51d160a38c630702289429885370d7621dc784874512ee14544be48e18c16005c46ecd291f4d21ce1c0946b12f919eea6086631b2a0ce433d85ae90271adca13437f8a6e14cc95393cf0916036c13988728047008c1bf81711025232e32792ce90ef53040a38545275e0a9432783392b86031406b85f3116e0db23e6d4c1028e1514152833901ae03142cf836c8f4f005c517479b87f64c649d447458f363a8a03bc21d0b3a01da1f7d4cd07620fbc1f994d28dd719f4a66462b87f245ec76680db2ae917d62e793050b8917ce06b80c50615125e75184071fa10db6185942c85430ff499585f2828f0db40a382a12a3e548c178806f010e064c0e6825b0c550e5e2f38d048543051c03790ed1449058e139881e828f01bc2d5836d028e198c0b18e63224e0cfc32a82a10d7e4a32150c16306da051c1a282230cc6) (ReplayFast.packedGroup 6 0xdb60a3802306ea1e9c19e84890b5d0d7e07e834f8f8214ca19fc413080a3a7a19ec1470046165c1c083cd1f3a0dd42cf859704a7318c1e28a268457153ca4490b50b9508765fc826515c5086e1a7802283ef10c474941b5a6360d020c2c58507fa0fec06d80c9006a0db2097c7330b76025c40a407d8b2e3834a7e822b02c6014c9a0826080d3036c064881f061607dc130402380d216ac03e80230cc601a4837812f044a1ed40da81470b520e0400b8184836b01f403481b509021aec2978515239a051c331906f07a506d60a3807d239a04bc1128c630cc601a4837801707020f342868f9c825f008c03e8069028e198c837801707020cf432a86bb220e16a409787b50b5606161e68c6312ee1d1a097c02300fa01a419e864f0b52051c331906f002e196c1cb8c9680d3051c0348017025e16b41c081850a5904be0da807d025e0874409412f80d206d42d2807d0cc61adc5f08023025e01f40da85a500d2086c893833f0caa4b0a10dc07d036a1adc8e685a500d2051c1c0821b04a63d5437f92c284a701f40da86b7263506d60c2806902df182c0a3801707022372034c07d004601a435b816f2242571a0b7c02302de01f403485ad1b9208941e691cd042a3d540c2855505422184011816f067e01f40348dc9042a3d54111812b0369086e10d945d2b6906d62d691cd0d6e0dfa034c02302de0cfc0958dc9044a36c40a3818500d2059c0ff838104ba51ac33d83b7149901a601181b5004605bc19f812b1b92088c10a8db11eaa1a5403e802f0aaa05cc129840107d20fbc48083ab004601f434a816f1eaa37246d8833f02560fbc11185b1028e0e040c2825b04ba094403485c50d4214da034c4b70b8243341f384db28d61474034907706be3cb47cf93970f1a1e4481486f127b6216c74043ef8cc6374c1f384db0a3a208480543e7a67206ca129c02302de3724111833f025600bc34a822511ed05ce28a939a82df008c0b78a0302de008c0c2865911f2571c010832304a6087411283f3087605cc2d683e682e706141298325044a0ce40ff816f02ce051c1c08ef11f4a0edc33d81731e190f9e15083cd0d61094e03e881304a50d167c58f5d05063b52129c16f028e0e0412985a712350a3e211853684a7008c0c2865911f2571c0108325064601f41a285d304a64e6c21d851729a5094e32c8023030a23e4ae385af068a174c129840102de051c147842b04be095c358944b21ae325c1c083b709d10a3e32c8023030a23e4ae38345064a05bc0a38c970ba6059c0108381076e565c2ee88150e9e098414783e6868b06142d780230cb223e4ae383230c9e196c34a807d028e198c1a2843b058e1a84a1c82cb241a1dec99f8260859717041654345830a05bc1868147068a325c2d7840107020edc1f7842b084a095c27443b78fe2264ca6b85e7076d0fbe9328381256a1fcc5be8c130ece42341a68f531d5e3a321a2c023030a196447c95c70b5e0c940108323028e170486682cb0856109435884690c26035c7a742cb8c020db4165826082df008c0c2865911f2571c010864f0cb601f41cb83f325de0d14011807d0cb6193c8e681850cb223e4ae3802102de16bc2e883ee87e70ce410e8325036e06c486680c520ed0fc6a2e853687cf3a3479e8f0d27aa3b2a1e9c017192d0ede7f894d6830b06140118a030b42167c0c281470702246a0c2c023030a0cfc0958dc9044608542cb807d239a051c2d0825d076e00bc0498f7e876f0e0437f88f6830b008c03e86810cb606141cbd35d1baa1454ae383b109a50616011812f030a051c03e91cd0046232cae390fd002e23220c2c65b0d0201f40118583030a14542694185830a04be0978f76830b0c9432d86812595046e06d920680fb008c0da802300fa06140a3811b072e16a433e4397804200cc01a85cf0dea205421d8396830b16740c2439784e6031c06b90cd1e9d0bf6a538d07072e343a03ec02300fa0ea41da82fd0236051c1c083d307e20fa41f385ad076e005c6948fcd1faa12c44c5812f1e010fc6011811b00fa0bf41e983f107b232946508c9d193e150474793a31d110fc61da80351c6217142d786a10ba6438415043d3876a051c1f983f10b3e19f41dbc021006600bc01a85c50a3e174c13980c701ae43347a7852927350ece326864b077501f60a3807d002e046c1c083b30b5a168446e43b380fa046c01183b3085e16941e68023090e0edc1e98dc90a0b097439843d38cb60f4a217c147002e0e042d78d292b6649bc7ea43b38b3e15442cb83b2876f10bc2d68487085e008c1d583b7028e0e04621858504ba1bac7d2442f885e01f60108033005e00d408d80230aaa14142e2851f0d42174c13980c701ae036c8668f4f273614a4870811b0aaa14142e285d30a3e1dec01a933f004638c413980c70042433439581470066035c7a7849f077600bc06d939b0a5221c41c0842b04c207fc52681b7025e0a94965946b0cca01f433d472b8b5e0ece1e683b28dd70d1497786eb12e10ece243859718c60ecc2c782570ec10ece32788251b91046e011811b036b219cae3411b8046046c17e8035076a06d41d985a9085f051c33e43b3a7d217d40c2c21d28aa06120dac11b004606d41d9859f0c150ece2d683b505fa11b42cf94d307fa1a8487041b58046046c1d982fd028e10bc00b860b07e6)) (q (ReplayFast.packedGroup 6 0x37441218653006e02c46e7418f8046472c2bb8147004606448e5818f1486093c1ed426b89c213ac62b424f8d4628b412784710a5e141c5188a0d07d22722127d003146209ac515418f8046472c0a3824f031e00ac04c845927920944976418f8322093c99d821500460c8c34b91cb2346182c05583210cc654440c7929f0bb628d49e4939908ca45a41df82bb04a2096c351833b2ab2450c1aa82ce85771a5c0438901201613fc6ec8192831f04a40aa818e849f008c0c891a32396051c34480ab0642391c094824f10620d02127c243049e17cc15d912b292607f21a0d511279210c45188a2b248a28a2125c3210252567c1a041918d2a02ac0118321028e198c0c881b50496085411188f50aaa0eec1de857704950eee12582230046051c0558191036a1a141f7900d02560eea1f7c663028e008c0558191036a0c8434a824b042a088c47a85550cae07fc419851509aa4d7484c424b828e008c19083db1b921a8c1258a430a66141c50689c9145a292c1f4c7e51451092e01183db0d460c846e48147015606440da9345144906d634494d712d624ac4c9824b0fe106460c881ff0046472c28941918322008c8d191cb0d12051c72383db02521aa410683e902c6090c0da8a4287d309149a0824fa30a09820c8c02323460fa410a8191067604a41278095012e026406680cf11f216f46c88814849f468c8e587cd29b9064610a91a32396416c3548191041a23e4126c2152a22093494f419182aa567c0c8864b049e058c1ab82cd058a171a1f4c023028e472c8d183210d12198c72383db02521aa410688f907ce19349e4843b006e090c0fe8271144a06d62d78087036a4afa1f3d51304864b6c0fe43bd9162571a1dbc35d064b46a413040ab80460c840a3832523960dd46e480ab0d06092491b820306b20734ab7869508b221ea1b9cfbb192102ae0118321064a37240ff837300460c9480683211b92085409983b7077a02ac82a906d1a3502ae3fa87f30faa3fb41f380ab1a2e473c68c40ab9d1223bc68e951101550f9e68d8d2317f62b94a5b8d2087a716dc65743bd864a008c1908dc9042a4034099812b23960eec326935d2736141c6578e0320d632ba1ddc321028e198ca9680cb08b221140b2835a876f051c0ff83bb076e1a2c88887f50ffe3fe43c18fbb1a4a2b9c92f8c36877708540ff900d026604ac19086630776199480188452a590eee806813302560c84331868b0fea1fcc7fc90450abe15947dd85390c760ef447c91552b124e6ca88843b0a0e0eec1ec84c1100e336a1bfc37f076f18dc36c437f8d1644443fa8ff91f7633ba1b9cc911ff6323a19bc68b0fea3fe4888855f1f7623ccaa7432580460c840a38663066e0c943418249246e080c1ac81cd0d2a153c22c9379235a359c1c28e2322aa181c843436d8a7615e21afc46f29a50cfe3349110867b179c944433780460c840a38663064a1a0c1248743246e080c97981cd0d2a153c32e84591ace0e1430380db0b422942192c69103f71fcc7f681fb14610c8e0a38cc9295e09149a592011e5d0b2e32b935c84a7433c7f2424b8bce3a2424892888437086c51842419452179c516417382e61a1a10dd2650d1a1fcc7f681fb94523a24516416fa792288a098cecd19f61712097c0db049501a6766862b006a1bd2011c0690b56008c03485a30799008e03485ab00d2168c2d4814700460dd41c082531f3901de029808880d3008c03b8131010e01a419d819480d3051c011837506e6090403b8131010e16b42d387a700d21aa40b7805d02521b6c09741b58d46503a098c077028e0e042d6824111c20904011807700d20dcc35485a70262085411182ad273208343fe413180ee169c120802306ea01a4098816f80d201dc21581fa826301743dc83d480d301dc2d6824102de008c1ba80770b4e09042bb8241043601dc01186a300d250e40fd4069843601dc01186a32872008c19b824104361aa41b983750d3a1a8c0a38663036a1a1c1658129026204bc01a855700d2534c32e843d09ea14ca165d3af1e12241a0dac0230482086c03b837306ea1a8c3548147268a06d40948131025e00d42ab8069297a534a0dad4c1036a14dc32b864b08425332120c5a100ed07ee01183730d52051c0fd412f825e06d2106c557025d01de011807706ea28520fdc3410cb20c8c0dac16326820b2a0a2cdcd07f901f60a2833f092d01de0118077067a0dd4112857680ef01f403b81858b4a0f3203bc07d00461a8c0da821b00fa008c351824100ed05167e38e9d081a3f2a03bc33d043601f48e6814700460dcc1c083750b4a06140fd86a30d2614cc326919d08c20d14a6080770a56140ca1b93af28d6530413c8325041a0f140a28a52868b4bf48ea4325a9824ebc13c946b06d908361a2820c83f701f401186a303f606d2165c2cb29ea09820fdc21b00fa0cf40a3802306e61a8c354833703f609061af93b883f747341c0818504820c942e4877b257a07ea192c2cb08c6155ca694241870247340c2824108ba0c94325869286db24a43d88344864b171c3bd848b01fe0982120c5bf04820b2a03ec33d028e0e041b688e100460dcc34e86a90cc60f342a4837f0682196c3278323064a01f21bfc3cd0a920cf410d80230d461aa41bf8e3129a6118c1cbc46f0a690dfe02e8e748483435ca46824103f9) (q (ReplayFast.packedGroup 6 0x3c2423889c1136a40f44de42bb8cfe094499042ad879a404c1d9424fa7fe10fc93d80d9027e13fa094c02302524b04512424d8a1a31b2119c16301b60a72112c243048a058a10ec21d1a3d088e054803683fb01f452441878ac6425429d8d2682df03140d04129945e01f603e94ab004501f603e8225004607f49ce86a9025215ac3258657064237240a38191048a288c1dc82cb1bb20d6a094c07d044a008c723939d0d3a0c846e48663030e04a42d3805d1b8e49d43268ec902dd061e03e82250046391c190818683fb01f401182251c8e122402e85a706423724111812924ea07f443f4223864208947238489030f169c6e4937081a700fca4340ab875e128a03ec0ab0b3a198c011832100fa034c0ff82150446061c11991cb049a09c4127424d849a505c4ce8c8d1f76455494887bf194a327c1da91ed1fda141c356424d8d0a0934138837f191d09c68aa92151ba909366468c9b194a199c19b4233804601f406981ff015616ac51283bf1456289c19f8a28830f034c0ff807d004602ac3448187239608cc35d824d12ee1204344892b0fe222a461494d7282214bc2f882650a0e37ca126d0030d161fd43ea83d30d161fd47fc91111f7632c2119d0030d12262c64d9111193d061e801807d01a607fc3448187055a25dc5159111144d061e03e80d30156198c2d5825d144a1aec0c38697032a0cec314852f20260f3406987131429034e01183db0d3a1a8c72383211b9201f40558689028e198c2d580d30d0a56040c88243048a08cc12687b90ab23e6c138926f0a664d2c2648e6684e3292c51591db192109363428321028e198c8d18cc902ba11649a5930723fa00dc1da84dc8467455490a882c81a702ac2d583cd00fa008c72383211b921a245128187049a1ee44bb83fb142a034c21893ff0c9a45dc0c8801b009e09143b0848508fe037428c8ff4830f061c80182331455093601183211b9202ac2d5824d09d62852126c0231c8e04a48d183211b9201f40a3866301a610c49e4864d0cae20bc1f340d3945628a48c38a3080fb008c069824d04e201f2156c5ab015509c611182150d2a0c840a386630d0a23d41ae83590aaa057c22c929e80fb01f4055802301a6093410a8223055a09c42d585cf00d20cec34a81470cc6097415d8e5b0256063c399929f0152323215dc5cf00d20c842a2835706ba1e1c32585c70c461d84784896c84e302ac069824d00fa07fc2e780230d1240342d5806912ee09c405582bb042a40342d58223055a09741678689015608542d589770446173ca8883230b8e4034190864b06ba376427f8507100e28c2191c7871f4902a6a8880a880fb008c8e580d30446085405585cf00fa0ab42d5806904ba0b3e3118744855b0ab41ea93990de9093612880d280fb008c06982230156173c128807d102a171c325935880fb02ac01180d3044616ac1e685cf00d209448e58215012e1e1c1ab825d02aa093403e8a1884e328c482a87f51ff20dcc52240d3804609c434280d307b61a8c1908dc91c8e02ac0a394c10f7207f40c8832506820c8c31186030cae09143dc94c103fa173c1db8e67235216ac8e387b92afe0b3a1dbce3d2696163473443238b9e1724a5d83228683173c34a8f9b0bea171c30193f683230c846e4835d215e0642192c499048a0b2c7338dd90eda2892167c761143109c6069802307b60c846e48e470156173c0a394c10f7207f4abf8271003a013c1928245059e188c2e385c92976195c16593551bb240c427f43258b9e4c84130864b0c4a171a167c5cf06460ffc2d5874484e3008c72383211b92034ca6081fd0f720f6c05585cf04e20b3ca5d86230b910b3e35182ce86471a8c12a863484e3008c72383211b92034c09b810d022653040fe80ab0b9e051c13886230b8e192c9aa835d048a0b2a138c02307b6391c1908dc901a604dc9f5810d0d4602ac2e7814704e20d5c0e88e3c84e3008c72383211b92034c09b811327d6141c08694c103fa02ac2e78689028e091416593550b8e17742d5897704e1034e0118e470252034c8d186950642051c3318cc9295e11641218733260d034e33181470156008c1908e471b920f6c8d1812901a61a8c2e78323005a00d41218557064a52ec31185c4864b173c1db85c50682180c19243b7a7560d02191c0ab00460c847238dc907b6468c09486a30b9e07f41918814868314bc5124325a54e14ac6cb92fa8647188c167c537144909c67da8a3083fb1dec3c3933f064a0d5a069c2bb0e660f9c32693ff087610e401b824303fa09c41658357235205640698260859748049a584fe85770b2c2f4424b902a025c3998801006d080e5a480dc831f032c22c88f902ca4d52055c0ab00460c840a38663031e1a0c124923704060d640e686950a9e197412593790996163c30483848497051c101869504921a0c331854f26120c841ac9237039a1a248e591a325e611640c8929f2a5a16846e79267103a09ac2c786670bba181c95394a90fbd06461908359028e391c89583b6831f008c0a380ab031e06d40c88321049637240ff8833246a093e647923b1921092e2bb8147004602ac0c781b50d0a064419086631c8e0f6ca6087b90d461a742ac865d22aa290c299851d099241d4752934b1ccd063e01191a30322182c19081470cc6063c3428cc9295e057412584591ace) (ReplayFast.packedGroup 6 0x159c18c42ad860a02be2cb80ae851f14a49a1846f0c6904c61bd8130815f02ac2d180af1942327c8e78ca484f71fbc0db4279a0620d5a057d51b015d086e3619544815f1afc05781818d520e720afc6850302057c8a440af843602ac03e856b0cb2192c2a680af06de0a8c161932706b102be0578a22849f05745a540af80fa086c055856b0cb2192c2a682790a96195c1dc824f1bb202bc1ae825702e206bc75e88fc8437546c35f821b1446168c055913f0046280493a807d0c1609e413d8053035e3af4a338f05048228c213dd03924ea0f3c76483ad279106be13093c7031502ae0d7827b191a514470685a7207249d42e885970b4615240558881014a39dc125835f273509ee0d78a2484e349bc8cd9266845b13bc270897a835f1afc7c981ae84370dbc1ce41af8ba21a5433090010a923834a28807d0b46169c2cb9275044a08cc0b1827105e2014c13041818eda53e49e781a082e7098c848407d80fa05cc2d18b8717164b545c2417380fa2dfc03e8b7d0ba21a5410d866120023834a28807d00461a240d783770cea063c13685a70b2e40e40b9818105f228144a48a4c835f086c2d18e0d0b4e49d481c85d10b2e15240d7816300ba036c764950c826309ec2d38129a4ea498a03ec07d191a169c094821b02622b2c00b8377060245e419b949b24ea34c417b9327072904c6098812900fa08b4344821b06ee168c3608300845b1a2410d81291c1a514434a85d90046198417685a71102165c93a9039064504a6098802300fa04a410d8597002e1a5c70e866d0d1a1fd43af8b312446328464f8c9d00d60ab4848412980fa383410d85a30b2e169c81c92750ba215240b180db2a1a3b24094819726c504c603e8c8c8157168c05541298cda1a343fa877121ee2f3a055c5d10b2e169c1b885491c1a49d40b180c701b654342b983ab26d206da03ec21b0cc2168c11685d900fa005c8168f4101aa200c32884610c4e526a03ec22d0bb2198410d81290b4619b401186890d2a38342a4818f0d1a1fcc3b3828f0b4e165c14e8131207201f419580ab061e146c8f4407daa0e060c03e851b23cd0a3e336822d04361a5434687ff0f0617643308377205a19d4136818f1c1a514409480230d12169c2cb903902e606046d289aa82e70cac34a835b025a05cc278422d851e08b400b81e119310a3e2e885491c1a08b42d185a7051d08b610d822d1f7a005a116c21b0b4619b434687f50ebe0d04336868d0fe63fb43fa87710046165c116833b067e2cf2116cb55067e2c2a094c5a30cc208b42ec8129002e40b471486d301630bdc0584129825208b42ec866104360ddc2d186951c1a1524531900104c6169c1678597053a03648d8811f11be40e483b4129845a086c2d183770bb2198409480170cea098c167826d1c1a0c048bc818f0cda1a2c3fa875f00461a24825811f0b2e0d6e34b83771d5a237c0db8a05033e0c8e0528687278200da167c5d90cda1a2c3ff87830fe63fb43fa877100460b3c2cb833b280a2c849d38b1a859f4124585422d859e086c00b83230d36086c00b83710cc208b2167c5a3059e3254336868b0fe63fb464c8e890b2e3242167c21b0b4619b434587f50ebe0b3c1a0d04b023e06be2e88e0d0a92169c2cb927502c6031c06d950d0ae63d340d784f90a650cfe7f894991fc90cee5868e8916110b3e01185a31672008c2cb82ce866f17642a68e1b014a4d92176c5211e820ddc2d98a0505da09b41514325a5aa2caa191c661200219442b58e29266642042b943198252288a167cb3d23d62cd2165c5e1220a46fc3fd85070dbe47e215dc02313a10ab613f8ab88543056c0c9428fa4ea165c1194271a07249d43cd83ce843b0ad4397421b8b2e168c10d421583ca537c7eb41fda5122ae20c8d3fd0539063e1378674830f028c052816f8c0e092a099c1331589051e27783188267308465b9331197902ae34380aa815b1aec9f84025815a45c4012412b89d613bc4bc41298d7e4fc2057c0af015a00740b7410b8f1643cc9ca40a98a9e54f203ec66d062e21e2012d53f0fda18d2011c023064202a412480250d020d640a3845901520c840a3868104920d6491b816121f221ec0c840258152167c05481470cc6008c1908683049248dc1ac81cd21f2009403e91a326b2064422c82152a22042a03ec025028e02a40118683064209241ac9237039a43e43319379022a44f2012c023004a472c0fe40258152008c3418321049201f4990802b004a2922054c12906ea198c0118321273a472c80683db026604ac10a80a90b520aec8e690e10b5a0f3434c9457090e4c1cae383b50a0902a6054802300fa061c6519235192d061e331807d0152008ca55832102520dd49ce91cb201a047c1ed81ff042a4cec0c385ab130e32242718390830f061c64b82711945061e1e6824d12ee3e3c10e81870f8e1ea425a8495191102260608088815304a41ba86630d2a02a40118321201a0f6c099812b042a23d44338732815304a41ba807d028e02a401194ab06424e748e5900d07b604cc0958215031e1ccc14785a919450a3e24783cd090e0a8438982bb189902a6094837500fa051c331906f00460c849ce91cb201a0f6c099812b042a063cae387330576325ca888f11273654b421d95290a2e0ab4a6986a1059e02a414782ca859f4efc165c5070a6e)))) (q (q (ReplayFast.packedGroup 6 0x558a1f7d15f01b90fa606e847f0a8e475a1e9c54907a638321f3d1cd07590f6e34a85d120010f562a4881e87a749d40b143cfaa5206c21e4c5e71a410c8e2e9843b06460c621dfcd0713410ef6a9481b687770c141ca43b98c2655d421e80350aaa058a1dbc5cf01ba1814909957483031a840c0435f864e0d7a1d9c60725390eb67de8a2e873b0dc41be839886ff195c32d937886f3155480f437582b2064a1b9c6a90b8d0d7e1098cfc849f1a0c127435b8cce30aa1a7d1e117261b94488434184de0c6219fc6952a550146124815d25e23fdc30a89ed00a108f611e82e086771b9464e433780620c9c121932086571d7c3b882c686470d7c2e240b5804602d218cd2e102590c06854839882633bcc7768ee91df23bdc77e83010c3204c2180c0f301d63a52167c10d18a10b1e8179299270902d605a8ca5059e0b1c17b80b503fa0dc41ce83950d4207f416183711fe2177488287f31fda1fd43af87fb03fa2dfc65094031d12327c64e904b2816047c6fe81b0859f02d459842c7816a2cc49fd8ab8816b575c0f080b4815f0bb40579076816b02d459e42c3a6ae07f2156c31111ad0a7645a88b30e1109c618895ce8467098c11941f583fa07d2127c2490483168405441fd804628c40fe89d11456199ca9789fa83fb27449fd89c90ba628c488287f31fda199c4fd831120c607f425586d684671774a0541fda46247ca0c8c191144907ee29d925283eb01f451341b5a88209820c8c07d2bae0aec51393fb1391063ea2886e082e719dc52a41278ba2049a0afc695058d051e01181f4826703c480a4131874611da096d11f2735049e06d950c81cf49444e840b5a7f62b12055c3c5193501f62cb80278b4e1a24073802724de1a443f98fed0b46328464e8e891949009e34480e7004e02ac2d1807d0d8202d41bb8301191902d605a86910ff6328417e86df03fa305205ac6890bca319c618815f016a423a03ec6890156168c34a802701ce1b04ad1807d0b4638342a485d10369039e2d38126813b039c04e41278b46049c0a390030d1a1fcc7f6812d18aa09ac790881c825b02ac09885a3028e049c03e812d192a32448f58c98825b0ddc2ec860b068e2b2c1809179026649d40968913014a028c0268e772a224ba427e81650a2e552c06e82a3048a0b143ec413386ee17640fd412d86ee0c048bc8acb0d2e17643309275257204b476495110a0613f48058913263a095c1724131804e168c0a390030d1a1fcc7f687fb0dbe1f14093802302e6063c0998e890261063e6438cc11972312c91c8cb2825b04b4ab8417384d6463c0af92892599051e01385a3024e02ac03e819102be48d40c785d906ee08cc4b981470256496416882a302e63242119c24f293649d4119418fa46a057c0c7815d27fa4bd428391bf1931064603e85a3024e0642119c3770bb219840ae886727fa353448980a50ca507eea4d854d1c3602944894191a46a325464c91cf1925063e4b989ab028e04ac92d92d08307166c29b41278156168c0938e0d0046060c2d3903925be08ca0c1c0230156383409385490b4617442d392752072058c96f80c701b615cc2458f4d0a6d049e2d380ab00fa174470685490b46064409390030d1a1fd43af8023036a08cc0c1811f205e13845e54127815638342d1807d28a2008c0fd818f024e17442a48191031e400c81c8233023e04b49b48ec9075a38c4a69846f09fa2cbc8348bcc846740e41bb85490ba206dc0d880a51cee0f3c71894d3075a036423792fe83f7152470685d10b4e06d693a9039044a058c06d934129a6098403f8ec8824f10ac09383c883231a140ae8c0d032104c655e8bd3166a32a460c40ab8156168c80181fb0d1902ae51285a300fa02ac0da85d91c1a1524098829d0a3614c423189dc82631a14a8040ab804e04c411982410b4e02aa120ca250baa009c011866114460de40564233826201f451281b5a46a288a0afc4eb08e502ae34490030156463c3c792cd103a09ac2f0908e826328942d38027004604c470692750a9217441bc878702be172ca21938e8263152470685d1004e04c42d1903924ea058c11980d703421db40da80aa8263383493a8023140217442a4802700fa0de40af8163044a4d04978813082bf198483741318156463c966826b05b612bc77640aba0061a2c3fd86df141228b4518824125122722013c5a7004e04c42d1815f01561a246338c6525aa4baa0afc80302be035210dc34f100504c6055807d043617641b782a302620e5210dc027015601f4344821b2a3631942f2932f04e20e541328435212e3b0210dca2500fa009c05583be815f55f410d4027815e0bdc2cb80270b4602ac05782d100fa008c18182f1055a43bc44d837d01ba0bb40cb82c30a36398422e845f2692477499a42c38b46400c34587f50ff61dc436f82c3059d0bb61b89578859f326428b8e6108e2187c66042c3900e41f42838e6108e245cc30f938516710ab66508c9f255e3292013c597004d057e07f87c0804f289435f807d015e057c156839304be1984013862c855b0e64354856b04f30954a49415f944a1afc81c80af00fa0ab416182cf0726288c0af825504f214ca167c0af0d7e198418c869b0c590b0e0578023140201f416183932b32376405782c3072601f40558a23059e095497642cf8a06497427f42c38cc2) (ReplayFast.packedGroup 6 0x1afc991869506a2029c8b4815506a65464960837b1b7e11749b68261293e564489985dd14623fc4517416582b20df40af86bf2a32575c1bd816520e2437a0b2c53508ce0374041810111b6062a0afc15907263b1a0acc6bf2ac2223c0af81652a420e54354830505e20914172815903c609e4aba90df085d09e68588396848b025c04c82790b9505960118695004a025c0158099019605941ab93550b960954a52415f8d7e223c17182450776057cab08399072a1aa417882e502c2437c06e84671cc10b961ab935529ca0892171c15d24e2064a122c023005a1afc4479451003608bc01591cd113643a409a8ee303ea21b20afc6850d7e223c122865b0c8e19640af86a90731091635f888f07761a148e695611cce0d640b08249048a1dec37d83ef0b5d0b8614786cc859f088403e42b5921647cc9fd8ff10eaa1b7407781bf056e179c90e429f91564a8a147c1ff00f9022600d808884f71a34882866918e509de033809108a2443a123c2b11d55090e08683af20a508fe05a8016847b008c59841d787f2161c2bf84c7298505c60f88023045d054e31e899b0c41049e37d81272169053624a863e820b08241888e7080af015c6d38dd3053e402a073c5832179034622487e68173010403a90bb01d23ce2053d4c32ad20e0a040c3fd07f60324a3d406992f226dc1ee89968063013497187ee804b00942d380250b4a01a401885a30b2e25dc7de8139029a24448f091eb172500c601880250b4a0e2c1238081009a097c12e8808810300942d28069048e168c2cb8e97004e121c2b490c3188501a601285a5087a25dc7de813913a63bea018c0250b4e01a412480250b4a25dc09c8fbd0b460ffc01882490b4a0e442a485d1044901a601285a7049200942d289771df600c42d289770492091412189d31f7a168c1c885490ba20ffc0b1403184a2009a012c069004a3ef409c40258062009403480b901ce0dec1be847d04be16b4a8d8081029a16ac068408187160d1c4e98ee71dda3be415880f3010209f417087571aca3aac12e8ee281033bb477390651d6a0ac41a3825d1dc6537c755403181ce02e4034802504be020435f888f010a226c05383570b5a4e940b28031045e4474212842b03ea261c4e98ef91df63bd477990851d69039e0348fbd004a01a405c80e706fa054c0f1839305ee0dec23e85ad02e20412068c5a101a105c612d8190820b111c20089d31afe3b9c73e8ef91dc205c40eb94910b4204120ebcd7f022a0d540b28bdd1dbe4f5c771808d03763ba401f82b528e9054e012806901721684a8d826103fe16ac1a7814d004a16b41d6806881cf1afc2d6889b111e3bc44e9915b23c2039ca3340b980d202e4012414d9df622a4a6b9063126504164e989b512ae26bc49c8995092a0c44a9a902e81a3478423b8ff08173091412a86bf274a558a034c0250b5a0d1c034898b0172047c3f78329022604340878f151e66095c1ab835d06fa199443a852319ce3f0c5a09069084a4d6c0a940b980d2097c01285ad13163bec71b8069017205c41ca85ad13160df4068808506f60374040838b04ba4474212880905ca1cdca1e40b984ae01a601285ad08020e2c1a3806913163a5c05c814d06fa54a4082414d906a04e41ab80bd822a0b3a05cc98b1d2e0e2c77d803d1e8a561c05e81d680d3095401285ad08020d1c1ca837d029a262c0349529261d01a674b8f9706f60e2c05c8efb06aa00f419b938d1b4601a20b8c64d06fd05361ca80250b5a0e2c1a38db313163a5c082cf1508b23d1205cce971f2e03ac78a810502e202e40e287111f861bbca4a846108de1d6c83982e6820b3c5474b834702e23bec8198105029903464cc812316810096068823d004a1afc1bd82e30a6d0396179858e81a3039401286bf047a0df482c80d10726563a068c6bf1f261a0c19b82492a3609840ff822f003a016c0b28171122e46bc481891901a223fa072c23d004a41641be837b01ca1afc0c085af208e0fa211ec0250d7e41641ca830505e214dc29982ef039e53942d740e5860a16ba039cf6908ae3dc2012d059048e00941b88fa506fa4d5c2d7856d0d06092419b8073009a0ef491b832904f501ce7a280bd1ede3a5c03980e905ee4cfc0f18f89088e23aa05ec1bd03763c5408a8f3280e70dc41a383cf261d01a67b78f9705623a5c13080eb05c209f485a91c91ea1009682c824707160d1c012804d1da201cc1bd837d1e8a038c034856d0d06092419b8f6f017a09f417b8f97056208f205ec38b068e09cc7c4823f1aca1d5c07291b680d3091c7a2804d1da20e2c2d786bd060a0bfc0c0828f1f8606fc03482771ea22b6412e819080d33e5c0348fb300ce115c12b825d1ede3d64158859880e7091c7d24025a0b2091c1c583471d2e01cc2d786170d7a0c147cb839506f63e4c0c0847f04ee3e2401280bd1ea23dbc56c8251032111fe0348139079a3bec253826880e738dc1a3868304920cdc7d2837d00e63e243c3855305ee0464987407384923dbc74b83470f1642dc3738f4500e6559a098d0c102610d3e1a7915a88ef2e4c8f085e712210d0e1a188fa83d707ac15a8df0879f04541e7446986ee201222cd0eb000a1cea21ec5a51945007e2ec86bf06de0bdc6989175111e228c00f8df7200e4c9a217c4670a690ffe110807d19450fce35f839506f6)) (q (ReplayFast.packedGroup 6 0xacc1578f731ec206d475f87011e9607c47588f6700be4f9474381d302b23cda0e9c0c901820ea420f803707f240ac2c592e6836b03d47438f7303023db47ec948b1ecd06860d781811eda037c23a400b83023db47b8844d00163afc07a80f71ec602147438f3703023db40d780df0316027603087a10f3a3514466800300e902160d781811eda037c23d82f50c2e06847b9400b9e6e022c0c08f6d1ee211340d780c7036a12dc0e98785119a0184000800b1d0e03ec7b180851ed6027421b827d050a0a042d88f4b04ea3d82042c0611d0e02143a941d3835e06047b680df17c906d67b881bf011606047b6844d01be344c0d7818100c23a1c0428531114906be0c08f6d019237a46f584011ede105420784091d0e3d9c7b480fb01ea0ea47ec8f631d7e3cdc1fb8f730c320acc0e98f71035e06fc2bf81b50996018c78541d383023db47b784151d0e03ec7b184091ed2103c7b38fd91ee60acc22784011e6e03d475f808b0c32037c6c18f0b00c606f423c41af83023db47b7840f1ece1054743805308123da41d481af1ec906d60c08f6d089a022c06f8478835f031406380c125f20e220c8d3891ec1060607c80fd1d7e3a1c0c881811b4106862c185c0832303f47438f37031705fc7b741818dd215bc07e8e8701f23afc01d817381be027a0b3d5291dcd05666db8ee6828f3cdc74394c902f60a9477340ab8156056434480231662051c5e793fb0fea326c3af81659dba01f20b1c26502c5056611e843d02b2326a0b1c5e106ca439c3bb863710223c820accca3015608240ac87630f763eec2cf8c9c82b32f3c88080aa8163167c2d48ae10c1602c20aac6671e4102ae0558ab9028e1fd45128377179e0cac11e41479946441465240ab81562ae2094c32b101502ae64681291942055464f859f193a15040558b7f0046329417e81591886169c64d814702c61eec3e287cb0dbe466474781730b6a4ec4a4e861d0896438c38580f30a160a720b1c673101e3c820acc59f02aa0bf40558023193e2dfc5988ca5193a19cc187854102b2169464d81470a0e376c1e281f682b3169464d852718fd055605585a50b3e008c512815502b2057c10f82130631057e2e983770556331c052834082b31c340118a2505a205642498c9b19422dfc5988ca5193a19cc18785e70a761e4a0acc4fd262610e4aa541558a0e051e64d8ca116fe2cc46528c9d0ce60c3c29d91e310163fe4a9286d48157169405581ff0b3e326c650833b194902ae2cf8a250156329465085a519361c341af8c9d0bce14ec3378131028e3a3c1b683d904620554168861d0fc23fe48cc83c50b5a310a0aac35f0ba619fc1bb82ab04c202949dd9359041a088a0a3c5e70ba60ddc3e287c3101e1f8c8f1861d0a0e0b44970812d014a0aaa098c5ad079902ae65080ab0b4a326a055cc9f194a17842cf855b0c1616b41e68c4301563eba094cab9144a53ac34b8c8c81670b6c6b640a789be4172044c66107b501b607490a6805f1184ab240298802020495c83fb27c600cc0b385f8804f097c0368305004e10040148461005e226c695402786060c140138461005e226c246402fa1de3662013c027005e097c7424027805e009c12f8e9100db43bc03640198e6e0062013c02f004e0c0c1788305014e022412f8e9b0aea09547434089811205b41c583e30f1a1c9c05940a7814e365c0498018814f3f742378371073218443508d8f0c0e36440e5889d29724322036c2f7060611ac03681e2811300bc0138632805f05b41c5802f0e221bb439380b302da022401787110dd215bc6cf80a71e8e11bc0f180931d75029e0b68089005e1c44374856f1b3e029c79f8ebb08d6024c0f140a7800e095479b408980e20bdc181806d8396073cab69576805f03a40768f42804f0dc417b83030132119c0f181cb2af1007e01385970442169400e801e804f169c01385d1025100ae0f18202804f168c2cb85d10a92058c1bd93410729007e0138ca2803b008c34a815906f60df4053802b004a473400e83050606078c28d806d003e16bc23e8530803f05641be802b00461a540538025003a0c0c0f1806d1f7a0c141bd85d107ce0f541468190803b05641bd951b005e00742a485d10b4e165c00f881f216a0f4a00ec6bf1f260072036c685011100760118695014e00ac012868502b20df41bd801d01ba01b4044c54f04920eca036c6bf02b20dec1be80a70056008c34a8025005e007406e91cd22be16ba00ec02f0046029ca8d8695005600940ac837d06f61afc451853701921a148e6802308fa03f40da86a70d521a54149801d1a9e4fdc0a3401d803a00840d0876d077252ec115402f85fe00ac0ac837d06f61afc82383b68057008c016801b21de51440aa802f045e00ac2d48100805f0dbc153402b82b243bca28801b0046029c0aa802d06f608bc0fa806d21fa00ac2d6886d03a623c2015c099012e006c015813528a2033c060802f01120f4424590e9026101b606786130b420224036415580460c1417b8837107a20a4413884304124944372883f0b3e20e2053c0232582575c0539451005a006c11790ef020307d441f40a7abae05641be837b0d7e029c0af9519030255d40aa85351b2e020c080922711b606ba0aad57508c6037404184850b8208ac03640a78d7e14dc0b2815d02b20d541be815f07e6) (q (ReplayFast.packedGroup 6 0x11340d780df011611d43cf879d0f4615bc39381dd013e0004022803b119a3d2c74382591ec60b4c050400b9e6e03d406f8f0b2992531c3928d45001d002600181af0302037c0048f370182002c7b3805300163d9c0c08f6d01ea3afc00c800300123cdc0608f850de61c147b28a8529423c2c9ec8f248033002c7b381af03023db400c800b1ece000c0048f37018206bc0c080df00a73a1c0298dab017101660848f0a803303ec07a8f631d7e3e1437e87a505ea3dcc00c8f6480173dbc04280591d0e000c0048f37018206047b6933d0e521e94005809d07521a3c7b4400b810a3cdc00180090182016474380f51d7e03ec7b1800b1a9103060de8f65150a3c2a04ec0f51d7e000c327865b018237a46f5804500863d2c773811126e5021679b80090006196432780c51bd237ac0b6817702323c2a02ccf37001206047b680c900b23c2c7b7809d010a3da204ec4bd165101660018009150a3d92029c0090006196432780c51bd237ac0b681192991002e00180c704fa0a141408f4b1ec207cc139400983023db425b800b1ece014c02c8e8721761b9c85690cb28ee3da42678f6f1e1600247b2405980a6002c7b380df01ea016475f8f371ed2133c785809d0df21c9ca63405380a63cdc02c8f69099e017e7b781771e1501660058f6701ea3afc02381811eda12dca3b87890ade017a029c4b700163d9c0c08f6d1d0e014c7b48041040d014e26787d6801f3a1c0d78cf680173dbc7b2800f1d0e002c0bf8f36801f000c327865b0182014c00784d907524be4840400f801e000a005cf6500063a1c0058f0b001f0d44840400d804604f2005cf37035e002481486ed19ed002679b81bd096e06bc06f93d30e0e0d1c0028381071605fc6ce947c800706047b6800b000600340048f64801b37a46f5844f089611247b98f691ed6131c26691608013039c75f800f1ece01647b780091d0e3cdc0bf81811eda03dc7b1800b1bd237ac006945f0c2e18647b9873f21aa15f2006c003096e003c7b38f3700123a1c00581811eda03046f48deb000a00f401f8ee71e9600347b48b291e1613442648242801b000c25b8f3700123a1c7b7800b035e037c2678f0b037a428a001c00f1ece3dbc0048e8701ce3afc79b817f03023db407b8f6300c2002c0d780df018a03046f48deb01a23da422581331ee60acc30c82f5001a517c3ce8f0b000600f401f87971b0a3b9c7a58f65037604341aa8f25075e414c27b81a2826706040058f6501920314a4a85370d7e317a068c00f1ece0324042c3a9083a0fda007cf6f00123a1c0738ebf1e6e05fc0c08f6d01ee3d8c00581af001e02e437686f10e4e1e9417a80d11ee63dac1d880850176077c1c58f65257645b42c18dc081cf3cdc0048e8700763dbc0d7947d0dd215bc0b9409d83023e147b6400981ea3afc0c08f6d013a3d9c0048f691ede3cdc07d8f63001606bc06f8f850df21bf439387a508ea0bd405d8f73267a05dc21280e7099e3c2a04ec0091ed2002c0648de91bd60ea420f81d6801306047b6844b1e6e03d475f8f6f035e031434787a10f3e44342b78db71dce017c00483e1096e12f478581892a51017e07a81731d7d003e07b8f6301ea3a1c0c08f6d1ed2112c0d780df0082379c03a856d0de21e9400786170c323dcc39f8f64801f06047b6844b035e037c23d400b9ee2002c7b4800f1d7e3cdc045806703023db422681af01be017c4668be480bf017c0c08f6d089a06d474380fb1ec60abc7b081a10f3e459c2b7809d233e3daa04ec7011e9607c4a3f405f9ee6017c7b180fb1d0e3cdc03381af03023db4062809d02b21f743d0879d1a8a04cc3d993d10bfa14440b694c902f612dc0b3415980be3d8c79b81bf01f63a1c0c08f6d089a17ac2f781330f6e143a099c1af018a44346a283e5097e4f4425b8f0b02da05ec0b3409d9d0e00ec79b808b03023db40d788cd0dce056202fc08b00ce06047b681af056618640998f36801f002c7b480671ee206bc0c08f6d01ee3d8c79b800f1ed6024402f8f7305661864099405f81ea3a1c0c08f6d1ee206bc04e805f1ecd027622680411a71017e7b583a51e6e06fc07b8f6300ce06047b6844d035e037c02f8f61221244341f084b91edd017e02c8f6b01ea3a1c0c08f6d00be0274069c2950ad205c204ece8701a63d2a02fc1811eda11340d780df0dce1bc485687a5229e11ec2b686170b81003e79b81bf01ee3d8c03381811eda11340d780df001e1b9c3788d45215a1e94884805f05ea3d841cf93891ee5003e79b81bf01ee3d8c03381811eda11340d780df019237a4007847b05ea185c7b981911ec2442404e910d00bd06468ae93890c1e1604221409d9e6e03d474381af0012056202fc1af03023db407b8f6305ea3dcc22680df08f6185c07a8e870fa615b42e0400f9e6e03d4743806703023db422681af01be1e843ce910d00be233404e88cf001e05b4a648f2507c212dc08a405f81ee3d8c06482b3055e3dcc7b085c3087e00d4a3f400b9ee2002c02f8f6b0762074c75f80f70321074e7b8800b00be3dac1d881d31d0e03ec0c8cf6305660abc0c88f7283a73cdc0dac1b50dda1c9c9c98f6e836b3cdc01d81af02b1017e0c08f6d089a06bc0d087a10f3e35148b3856f00be3d8c07b80fb1d7e3cdc743803b02b351f47b7405f835e06047b68de91bd6) (ReplayFast.packedGroup 6 0x4c7b380191ed20024785810d00163db48d48e8700b2003c75f844d0892024c02a924f28c63dc47b58137099e0ec43f483448017002c0048f0b00263d9c7b7800523523a1c2098052801700647b4845f00123c2c0098f671ede001400586ed0f32003404a83f7096e46a4743841309e600140048f0b00323da41fb84cb021a37a46f5857f00f607d2006c01908423da2004c0131ece00140058001001a043c792803900123a1c02080790dda1c9c38c8f3728ca3afa004c00d000a002404380191ed2000400280330076021201cc113022200cc00c8f6900263d9c7b78de91bd610042078046801b004c7b38f6f000a00e4209800c807300140278f25007200360068e8680733cdc0098f671ede0014005800100720112029c0050016015a027c04f1ee23dbc25d814100263d9c002800b1e6e003474381930082017c09b805b03e9013e002919c801b013c0064045808251f201cc6ed0e4e519404240199ede004c7b380050016000438c8ebf00323c2c8d48a111d0d006601c8f6b08a2006201cc001000a1c6475f83d91ede002c01c8f0b097a00640398f37008a501c7924045941e519201ccf6f00263d9c2028005001646a474393d10dce42b48c08f71272202ea00cc0051ede004c7b38405001612f46c5878d20521e649ed84f31e4a07d408780a280273dbc002800b00a63da40098f6d1bf63afc03a8f6b0072026c74393d100321bb425c84bd0e4e3dc478581cf1e6e519409f8f248073014c7b4800500263db46fd8ebf1ede002c2068e870072097412f8f0b1e6e3d2c7b181bd008a0a146a4407580263db41d5842726d1004e0298f691ede001400580010896102403a87a10f3a351438c8ebf27a23a1c0018f0b1e6e12f40de801280eb014c7b48f6f0812112c04d80751d0d026e04a80050012021c9b44095800a008ca82407581da11d202bd3d101423afa029c057000a014a02cc00b1ede10549e886f10f4a1bb439380e1000a11d422684491ee23dac6e280b91e49015e0028001010a0ea420e803b821a3c2c0878f250382040c7b7800b0076053c86d87250171011e7b6845f0afd003e00590bb22061f9a002c00b001e3d9c0238f6d000a3afc79b81a71e4a06ec07881d90e4a351485d8e870e4642cc9ec80d0808f003c7b380051d7e3cdc0d38f25037606b400580011bd237ac0238e87008203a40ec87251a8a01d420091390c5242e2023c0051d7e015405580011bd237ac023845f08464334473848a808f3da40078f6707423dbc03380051d7e3cdc0d38f25037602340d68055015600046f48deb219a239c0238d3f053643248058f4b1ec23dc402581e723021e24363800300b1011e00580011ec603bc0ec8725221a46047b88461085a122a007c0051d7e3cdc0d38f250376015405580011bd237ac00792c50182239c0238e8704be10a401c8f6f1ec6122c78580ef08c204246b18f70808f3da400580e903b21c943938d45008e3d2c9ef840d1edd011e9628de91bd6066414a80571ec63d8403993f2801f001475f8f37034e3c940dd800b1eda03c40ec87251a8a003c0238e87094a33da023cf6d001e3da42258f37001603c47b78409018d003e0028ebf00aa02ac1d4800f1d0e107c29893190b2e2baa007c0051d7e3cdc0d38f250376002c7b680f103b21c946a28cf7001e3db2002c0051d0e3cdc0238f6d001e0272023c09b1e4a3cdc0028e87008e3d9c02e8f6f012a002c00080c11ed210349e886e90dda15bc39393931ee23d942308ea71b323d843e88f628183106c22f80c081373cdc0028e87008e3d9c02e809b0156002c000819728ca06cc39286a31a8a4f4420085371ede14cc20684611ed2030624585250b2242fa002cf37000a3db40238f6701823dbc00580c51ed2102422580c7818e03460018f0a818f06f4a6384bd00261c82062c41f242100160238f67085200149088f68800b011c7b380391e16002c05580c108523cdca63872521b61c840de806300023ef47b7808b1bd612f40a793db000a3c946a481a904fa4da41e683ab2a2a3dac245845101b6118c3cb830b1ee60acc7b14047808e03060718f36808f3dbc0608f0b008e031405dcf250016104c9e886ed0e4e02e6a328f36808f030478580bb1ed21014023800b017203160018e8681773cdc04a80470016000404f86f30df21e1439381d9017606fc7b88f6508d645947538d971ed644dca3840c1808e030437c809e8183002c39394c71e6d02e69e880e11ae9028e01191b480f33a1c0058078802742b486583e10026053a050c0010e310276078800b27a21ba42b78d9e8007043402781890005021638c8ebe80f70ce48da405f8ef251f2029c02328c100ee25b84bb07ee11ac7b8403983121b2200cc40d00f64f42005c00b1e6d003e20a8f6e8017017c0058ee702fa3dba005c18b1d0e05b408680230fdd002601181388007008c09d400180023afc07b8f6301ea3a1c0048f711e6e06fc0c08f6d089a06bc06f800f0e4a1c9c6a293f31ec2000c05c93df00ea3d9c7a5803901a5000e00180011d7e03d474380f71ec606047b680091ee2113479b81bf001e1c9c9f98f6103f2002c08b80c5018e05b40bd81471dce0c8402a8273014604d2007c0011d7e002c07a80091ee23cdc0df800301be03140ec816d1eca0d440a3400180123dc479b81811eda))))) (q (q (q (ReplayFast.packedGroup 6 0x23c1b4877710223a2445d859f118d0246005883b0b52231a005c8c7001602aa045c5d3033e02740ce803502de0c8a005c0e3016e0234048808f0d6e029c9de837701e253ac8ff808b053203dc79481a71dd63cec0748f910a6e10040058e8b085212c47c640f7a77a1adc07d93bd01e211941bb91ff053202340478acb26ee13e428c851529ce3c1c793808f011a3cac25e88ae81174ef40458eb71d8603e476186b701f5022e35b85330116024407b8ac706ee4ef407891ff052e0a4476b865f023a0b14804867f040103de1bb80f7036503ee8b1909c81ef4ef407b80f989f24dda07bd1f1088a41da078c649264a03c49938e2881e319240d28091011e362470487db20f2383a053c6b70122022c04780a70c92442c6b58e0921fe41e429a40a781c6008c05340e98d6e4ee40c188d2814f16b443480a723fe03a42d185d10b2603c445d40e98116023c45c885101d22282078c08b011e214444b88c3117a0a243a49260814f022c04792c126ee141c8e680f7014e220c44384df01e2164c44580e9878a1d42053d3770a0e022c04791c50ee61dd43d6871d237a03a444c889f112a029c2c988ba81d3022c04791c50eea1c74144808b011e47143ba871d237a03a207bc08d011e214c42688490cf24bdc43240f19106221c046808b117605141ee8edb03563cd2074c5a90b4a23b2071c021118d01d672191c480e30ddc0af959b063101569378e3680a7025c04c80cd019e3812027c331167100f66bf8d810d5500ee817904b14f100a62a78583201e1712010c5a90046008482c802901c6014c010905900522c0407886b921c22be405585ad15ea0f7401e805529a900a60108029009e24c2014d0590d7243842cf803b01e216b4038802900422c8a038c0210d724384596402982da05241ee84e700523c7c9d78f0280a70384010c0210b52013e055807500e1008601085a90d7216b42d280e9065a00ec870804f12e23ef409c8ef318960f14029404f865a00ecac980210b521ae4074832d00761a4c326859f21c2416467280f7009e3bea07bc5ad18964a54809901b0e261d8412f825727764dbc77788231d6a3b9415887ea809f04e402784fe81d316a40748021065a03c401d86b90b3e43842d685a52572311466983dd278603dc7818d011f7a518207bc6b921c2137c66940e98ab604c2010c0210b5a0612038c6b921c241641a280e8804341640108b8b0b4a416401085ad01ee01c45b940f7973a3ef44f7407180be03c2010c5ad0b3e1ae48708071004203d42a193e3217a476474d84131f5d03d60558fbd1429008603890590d72167c349864b01e21694187832d0076199487080f5000215c40108c3f19d2412a010c03b0d72167c87090590a860fec9f183fd0066008486080d923aa04ea07ac5e70bba1d3c07a8543188a46ac0ed8d2d156903d61fd83fd006a04ba038c6b90c2e03c412f825704ba000411a80f700e203d207bc59f20b20e542ca8d5e80e31694187803b066603c435c90e10ec61d943ca8071188a053461f407181e21ae430b8257000215d42f385dd04be01c487080f7222a02ac03ac80300ea03a207bd50f083103d61c58f991eb63e4ca8c90650ff23b4a078c0ab0b3e3ef451440e98d7214ca01dc0ab0076047c07a403b80761ae4349864f023e39142cf80e71221015628384711cc100ee01d80f1024601540558fbd01d20c3c35c86930cca16b42d28a1f14b214ec29340558d7243845208055132d03c6055803b0d721a4c327811f1c8a3ef44ef403b807603c40558fbd0d721a4c327811f1c8a16a42d685a513b6273c4ea83c51f4100ee078849501563ef407486b90d26193c08f8e450cca167c870830f024616a42d685a501ea243c23b803b0a760ba207ac6b90b5a16a40ca8083043503c60558fbd0d7243842d485ad0b4a28f461f805f146d03a6073905913cd039e7de80aa81c7169457e405586e21ae4870905900aa50d4aed40e180462ce206fc0df01c2138464292d71901037e06f80e189c2322a06fc07d03fe08b406f95b30b4644143fa875f01c24b5459c911917ad038659b84af0669037e06f80e11892139451d40e181be038429e881d008a45f2070c0df103a0fb42d192d504d5037e06f85a7144d037e0fa8a2b146207fc91440d3a1ca2cda068c377067d031e33691ba816302c4902405f80be3a22062d28b061e19cc405875f0daa12ac82540c18cda392a058c695016102ee2a78378817307049ec40a38ba6061a050c03f211502762a7820c813719e40a540958cda1b72042cc4500f316940558c4d00f2287c626807900fa07fc97289f880f3168c16780790b2e168c625808504f501e6167808900f2165c2398ff0810b1fd43af816517922ecc54682db261a165c5e2407b851e4b9203ccc4b17922ad463c859704ca4244639407588c24db2039c0ef03d5017e29d85e7101620344078ff90f861b7c8cc8e8f0806186a02dc6770bce463202cc68d0fea1fec3a586df00af3f84a4c928880ab1ae41cc405389da26b2027c371033a0c02023c9d303fa456a022c1ff03e900f62f381fb250e186a01dc26912220f7448440398a9e54ca00cc01d166d004e6dd81b301f214d2007c669055215e2006c6b521c1002e01e947d1ab61d02000cf6f000212bc77340098ad2109c1e64005899e1d4a000c001000a) (ReplayFast.packedGroup 6 0x190485880e4804f02c404d8075004e02aa03ac6430cbe1a9415f9341058234a472740278cbe1984058825b004e01d4a0985ae8137197c33080b104b6009c03a82550b5e03d4015c6430c82191c35282bf0135009e32f8661016216bc353866305e2009c053813901564aaca094027824e197c33080b105e2097c12a825b0b5e190432282a1222e00ac1f584d3004e07d2093c0b104b60bc417b86610cbe16bc3318dd710da03d2087cd4b02ea36f2083c6a71d8d03d6a0980aa817302e42f885df1a45031668b888d1a3102e61e48d1c8163097c05840b78006029a058c6611a9618c42d58e3300b61044a17409ba6820d6400b40859a9638cc2058e2c80eb1a9c352816b0635016e02d859f00e9016e02d8c4680f31df403c838e804b008c01240798ed21df4405903b0e2a026c1c6905123f60ae40778509026d016e02d807918c202dc03a869718d647fc1bb8a1e80f3016c5e4805b156a008c59583111a5a021202dc0790172016c05b8075004629b42d480c51896311405880f5161d01e605c807900462c0a03cc0b900b602dc03c85a318963a24405881100461dc43c18a6d02860884a028377139d01e662280790a7619bc6258e89101622b425491d0817301d42d4812702520c3c02d866f1896179c744808f101620343af87710faa1dac911902f1ae64ecc1a5834d0092041c0f38235038202e41cd871b0a820f2c08783a7115904a602d8aab13f201e462585e70ada2f0c1bb80b700ea197c35b80d1029647fa093c12700f2312a093c05b00ea049c53d94cb01ea0212093c5e70c2e15b405b80750cbe049c094837701a21aac0a5c60b1c8104a64f28fff00e9049e03a86b7143601d435b86a302522f0a07ac53b0bce431c468929329c6203440780ef024e1f0c39e8e8f0f4a50c202dc05b00f2312c04282090dc9016e01180791896179c02d866f00ea2bd48c69059161d016e02d80c5188a008c03a929701e901e62d4807480b701d402d8078828701d401180f580422c3a05bc0b700462c8a062c5a500e902de03a80b70b4a311205bc07500f203140a18ab501ea303c03a88ab18d61f8405b8fe6828703d4604807500f203140a18aaa825304a47444143853e179c03a859f188d031605580c5258201d2062c6a900ea1a6c1eb8c4b0ba62dcc6278c490a7a0312089c0f30e0501e62d48c4a80eb313403a802300f2311411f809f0fea3fe40898b3701e24542089cc4d00ea01e46278c45047e312404f86670fe6235c1888bc080f3313403a807900462cdc2d18325189501d60558c4d0226050c00e8c4d0226052c0a1809f0ffe1e0c625802302ce01d45958b0f1fe21d5492f838d0bba141c53682d12a0601c45934075989e31340898c450286027c3fa93fb02ce1dc43af816f00ea053c8f98ff1058e153c13185dd06e505be0a18377013e1fd43b8875f058e2f020b3cc4d0296008c6258167143e273c4fc93a723e63fc41198a1c82cf31340898c450046271c9fd89ce82bb1d4c8e0854f2969052e0898c63029628520acc01d0155053e0118c45189a213c5368ab5156201d454e86670279052e62681130296027c3f98fed0fea008c2e78aab06ee313c6228bc10ee21d7c7fc82c701e2054c2ae414b813e1fd40118c4511562c8a089cc4d0046052c0ac81130b46312a089c09f0ff61b7c3fa874b022601f40ff8057029d05662ad8085189a008c1678a6c829f007c587414d9d1204aa0a5cc4d0046052c3fa875f16e601f40ff92231645052e5bc8c4c829319cc1959550828f089c03e4145a092205c10e937e827f15d40004045808a4462097c0272a31013e0278b388233071408c412ba3f6414422d830f0f061d94371838d071e488c81d80ef037e04ba093c66f0bce14ec3dd87c51f76091c2bc409fa20a027c346866b1915044e021807c813f1a343349105013e044c685409fa20a049c34891050d124bac04f849a824f3264348910507be48bc09541138d1a19a434891052b960f7c64c409f82ba3fdc3684075951a008c5e38c4517924944581404383fe01d43a687e300ae51449fd861704fa044c131828705160b5416e814508e2010cac8813f024d010e00f81ff00ea203424e835b0d1a1fd43af8331066a18f41898043013d051600f8227042e17440ff80750fc6186c2ee8597028a092c609414580ea1f8c24e835b0d1a1fd43af91191772495c5df409f803e12741ad868d0ff61f141a38619013e1bdc6b282370af2165cad78c38822707fc03a874d0fc6015c9fd86fb271e177430d8471022604fe1d883ab0b4e09743b080848227007ca2881ff00ea2034ac8849d06b61a343fa875f223256bc5df407586121fdc03a406d82263ea2005c00b00d904f600582b48143002c050413b8016419a09bc00b214d04d60058d128267002c855413180164a12097c00b2305047600588188233002c3ac411780161b3a089c00b0d8d02fe00580be8223002c89a410f80161b2a084c00b0bf503ee0058362814f029c71b40f9a05e4a6470840f7a81232d2078c3c5164503a603e8c9681c7008c59740b788e24ee2053c4af1afd027662881388123160c2d7404f84e2013a047c673229501d68a383308017008c047800b220a21bc3488893095e01d2047c7f500461dc443491c5110902361479222801702340058840811b002c4158091011a)) (q (ReplayFast.packedGroup 6 0xa664b8c99220a1ffc3c187f50ee200f4011800b14462c5402083770ba600a457d9405160d00a664c80410ba6008c64b93a7168a153c124868300523fca020c00b00462c5464b91050ffe1e0c92f8a70805f326401780231686002c61685b1192e2f8c002c00523e500e664b802f007100f60ff802f0046325c59780398c72323a017c00b1826325407481ff192e00bc01c8c990cce016464b82cf25ca2a4a01cc2cf00462bec538809f0fea1fec3a586df051e015a017cc99192e0b3c011802f11b22d1c56880c7012a1dfc40682d9071e47ec82881bf08b604c4393828f10ae444c0bb94c6805f325c04a8c97059e008c16d82e114e1002e511800b005e2f8c0118b43192e32641b8832b0fea4412004d1050fea1dc47f880091fc900be64b8a2306e202d405586bf2b2a228c1ce80ae8017288c00580890155002e0178c9714460b3c2ad802319320dc42d18b4715a233d400591050fea1dc48319299281900be64b8c9900464b5459b807b17cd00b62ee85e701ed00ae3ae8fed269a4142013c3c500b5006e3ff87830fea1dc41c7838d0d8a0d92005cbe90b462f8a004c5dd0071001e01181fd041e07d2002c6671fe2418c97286dd0bde012413f872e800700140538003000a00240438e37000e190432f8645084a168412b8e3f1c5a136409f87f08013016c71b8661001238b4202942e801300140138e3301fa001c005805b1c6e1984320865f0d4a002422f8e2b04ba095c00d802f27c5006e00d8e131bae001412b80070cc2190c32086470d4e197c352864525e602dc26b93231c4e074482085c7054637fc00b827f078a2b8a013c05b1c6e10242078e2d001238aa005ce37000a1a7c32f926f07e2029a003c0070155002600286612839001ea248005085a118c00280fd0916188c7198e370012001c7164009800a3f642128e2b081e016a003c4090b56016a002c0050b56001a002c02d000e01d4002859d0e1d001601680070016002402d8005082619840558007004e0f346c9802d1b8606f402386231cba0acc0bc80eb08d6190425b85152252395422a811d014237bc1288ddc804f006c34f86a50c6a3f6472b4005804e34dc004805b005a001c330865f079a3544202850d1aa61c3c00284cf27d2037a013c0270012016c01680070cc2190432f86a5284635442028d530c4600ac8098441005f02a406f850c8057006c6a38007004e00240a086231ac20acc031802d08c2190405585151a7a44a40778177037a355422a8136804f002402d800700361a7c35286351ab210242078d531fb23542004cd5d0cc2021400d8e2100b610440048e72801716748094009805a01542358061000e19040048dcb0c46133c73d8d9b056605d40de80ab0a2a44a47368455001500262ce93e2800f039405580071c4e002400d84830056009c01782c904c10026003801b0cc2197c02d85af0ada00246a38d5d1a82508c6a884051aa6117c2c48d430472234c69a4009800e016c02a803d1bc2104c6ee800900ba03fa01ec6610cbe006c2d7856d00aa1624048803d0012506c02e84af008235f201ec05b0cc2197c2d7856d00aa16240488413008e37bca1990b70dce00f2048c45f003638846fc823911a635da02ac05b0cc2015404840758cc2016c03a8d5d012339942038085879a396203ac05b0cc201546a984052831015602d86610826394a023c01b1a8e104c70c40419af608e475a403d89da4fe2016c0ab00571a7c29940278d4e197c43381008013198485f4007800e002471540079a96009c1288001000e108402d84131c6d001e00d8e1301d638fc33086430c82197c8998e2d0802001a013c01b004e384c6a58e2d0082101c02d938d0b421b9c71b90ad230238ec39f8e26804f198432f84210121006e04e801b0cc20f34715801b00b6009c78784111c65009e716801b00b6102c719801b004e18c4a2393cf2161009e32285b880371a9c35280270036096c0b5401b804e025c35286430132172c049801b005a0b44330865f0cc608bc6ff8d6f1bae16ac2d083430506217c42c806b10b9009e013803d00aa00ac0234055810e00f2015c2f10b56168412a8055005601d202ac03d010e009c023c0ab0d3e14cc1a283752ac500f602380270cbe168412f825b1a96375c01f803d130e0154042403d9a9636f401382d10d4e1a7c3529003017a00f404d80b0817b36f401382d10d4e047c0d881150163363436e873a813b097c6a540478cc604e4353869f0d4a00f4330865f0cc6011a04dc6a70cc602f202acd4b1b7a1a9c34f86a50cc601540bd81c7007a043404e40859b7a1a9c34f86a51a9601540bd9529007901560878d8c804f095412f80b105e2009c2d0805b00aa033c06c83f50136021202ac0b100aa445c0f14055804e168402d825f01ea02c4065805502da041ca1280ed1c65015601385a12856197c02a40ff895e35e2058c0270b3a009c32180b1063617cc12a80ff21623c3c90440ed84b615b46a580011bae03b42058d691c5a1b9c2c190b722fe38fa07fc0270b42016c12f8e331a96105471b40b19c4e02c407f81d1039a190432284d681ff0bac1c340b18162058401386410c8e1914124836103a2135a058c6410c8e02c415f82bd06b102c605880f58b3a009a058c0270492168405880e5a89202aa058c0ff0136033c245409b8c86) (q (ReplayFast.packedGroup 6 0x40858d72811700dc03ac1590169015601b80b5004600ec53b93a714e609240008a6900aa056459b4055816a027c3fd86df0fea1f541a3838b24ee52fc089928e807700dc05a809f0fea1f547fc80ab115600ec02a8023003a2cdc06991510bc2178c2ef8b5304920004586917f2a9a1cd41d191670865015601b80b5013e1fd445580e0807700dc05a809f0fea22ac0708037004602d404f87fb0dbe187430d80f30fea22ac05587d51ff20e2c00e8b3701a61f249f6403780764fec01b807480772a7c01b80750076027c3fa87710ffe1e0c0458a9b0ebe40bc0908ff9012218e4105820510c60c4404b8117218a015204bc38f03760d9a04ac2d70719024629f84b30ab9022e33386dd0076027c3f98fed20d600dc05581fd0076027c3fa875f0ee21fcc7f687ff0f0618e401e8a9905ae0b7c102884b274e2a541058ff91fe20e3c2f681bf026e1684091805b06660f0418a8132807b0b1c83586a3269900ee01e803700ea08fc2d88639040a1a349b386dd0fea1fcc3ff80ef0ebe1dc47f6803b065e2b143aa8ff1037e116c159808b14f2211ca76408b829a001c54c403d8cce19b4544403783fa022c54780950116025c05580230ebe3fe401e8099006e40bc03dcaef0966454201ec0950122027c3f980970116008c04d8ff90902016c03d83c522a200f204dcaa9151629ac55286670559026601b8a768117025405588ab0115025e05586950b9e2b7c2d88091013e025403d88ab153e2a3c01ec75f0c2e00f2048c55b012102562ad87f5013e024600d8e4d0155022e011807b967a01ec0788fdf0b3a2cd203dc481006d01d60fe8075013e1ffc3c18023167229bc92f8b1080eb156c00d80231672002c03a93a70b422cd203acb2100ea2c0201bd2a50ea9004e0cf808b006d001e005866d23760d1c1c580170ee6203487b8fe520d656bc0cb82630a0e177427f938f0156195c00381db0b8e1a84354801280eb0d1c00b85b100ea4e9c048807b032e025c835850709fe195c2d880950bba026c9d3809720d6141c04c80aa813719b4129409984c6171c3508532812f19b4405880d10221dc43b587832aad025618b93a70cda1abc8c682fb10161f3c8d9409180ea19b434687f30ffe3fb40a6808580462c1203dc66d219e43da03ac66d17b6008c939868d158a1fd41bb832b167901be26f805a80d71dbc9c2400380060342033c0030159018e00188e680c3000ca89405f80063b1202ec00320590126001865c801f150404f87fb0dbe0d1c84885df293a01ac0f3800f01e6012202bcae715da4e9c57740498e061c5a023c141018101063668b8a8037016c020801b078a13ac1e688a68083006c02d80410046011c00389ee808f305c0b6804710d62bf45a784eb060e4234403907d0ffe06fc22d8783071a03bc1598136808f011c0b684eb002e16c401487f50fe61ffc3af87710ece1e0c9bd920b00920cbc01c8ba715022d7201cc38f071a03bc33680c124da4ecc0de82b1028a2fec7f78039100d011e00b827d0ba60ddc27580290fea1fcc3ff875f0ee23fb43b3878326f60e340ff82d10546098c6b98b5d11122fec095814d24da201c11a813a8083006c02d84eb005600be0118b32805700bc020827d005600a43ff87830fe61d9c7f689431036258c828814d24da0e34158813a808300bc01487ff0f061fcc7f6802b1286206c491896320a20e3483e908d037e0b64169803988b604da017cba710fa26c2015c0290fea1d7caae4029a0aa51a200dc0e7003602d40fa81ff0d9a27ba00dc0ab00de02d40f08b4e80230c5c0b1400b8022006c2d6800a8037323c00585a900b6002c64c859f192a017c64840118b4a002e64c80290016325c00880170b62006c2d180412209006e0018029192e002c00880170b9e1a543338a230156239c56f801b154221545498a71027a1674566401b8056288c0148c970016004400b86950b9e02ac56f802f15f60c5c58a85b10c2e16745a2922b003648ea017d3fb192d00ae64b800b0022005c0148a2301561a542e78adf0d762d6c583802b2449004664b8011005e4944071402f8052168c64740118046288c0088377179a2cbc64b809f0fea1dc43af82c7144500460058aa1192e242c04f87ff0f060e3407788550fe63fb483581bf0052185c7f882b3002217dc07d4011992e027c3ff87830fe63fb43fd87c50fea1dc41a386670052185c005802f008e2a8442a8a9312160e347f8906b037e0acc077845b007204446f890b3002207bc02ac19b06cd011e64b809f144600a402385a30082173c34a80ab24a22b7c5974047805e325c04f87ff0f061fcc7f687fb0f8a1fd43b8875f068e199c0148617001630bc5f38acf12160e347f8906b037e0b4c16c845b004600e459b827f223101063fa875f0052185c0058c2d00462f8c5a1803da2320c4400d402f8006288c014802f28a6239c055402f805e038a01cc36506d218f418f831d03361c7c86287af021202fc2ff80670af500be5118377005e325a014cc950052324c64b80291932199c0058017013e1fcc7f68f20805f027c19587f4805332540058c13192e00bc01493fb193216c401c8205007a215454991050ffe1e0c3f98fed0fea1dc49c291f3121641ac1c68ff103860adc077845b1be100f664b8c99005244143fa87710ebe288c1bb82c71799) (ReplayFast.packedGroup 6 0x22400d89e6801f00ac003802f220a1fd43af808d0016003c01591050fea1d7c003801d028e00bc0098507007600cc020807d03fe0062019c035006604b2020c01d000e168c0158549028e51442d8802f0012017c608807d190e010c0028a9080271d54015400f8056001c00e85b1005e010400780130b2e002c01d850723de01f402180091546001454a4013808200ac88287f50ebe00743338007005e01f40ff801300fa07fc02c8b66801f0104015801d0cce001c023807d138a003c4f14047805e001c00e807d00862722020c0070b4628b401580070082001c14780070b2e1254270802b003a17442a485a3005e4b94005803b0a0e3ed43d58bff044a04fa020d1050fea1d7c2d1802300fa07fc027401d8056001c2d18041003a2f541658bd6808300ac00385a3003a01045478bd7220a1fec36f833d05b64a3c2cb8bfc808344143f98fed0cce2eec7908bbc803b00ac88287f50ebe0074003401b8036001a015c007005601f40ff8041005d00ae5ed8007013e1fd43af801d82ca00ba00dc2e1005d001e00e802f0012015402b801b005613bc4a68943000e258a00dc057003a015400b85b1003602ac01780091c9a011c5ae8ba5000a2daa023c01d0036015c017910511c61fcc08f8767008e450a02bc01d0012015400d80ab15ca2e9c61a8e4d0986348a02ac01d006e02ac35f83711136228c18081c905d9007600e803d80122f4200ec02f006e02ac00e809f0fea1d7c3f98fed0ee200f2022c0091c9a316466940378012289a017c2bb00462cf400580ab006e008c0178b39008a141c8f78023006e165c59a404580462ce401d8b37239e037c27780d5093224c471780168077051c18c821700f900de0118009166500be00485a3005d00760048cae8033488c88c89e08027488c88c8a78801f07fc02c4009802607f4007823f01561a5403185b1016a09f400492c7170e33044608c1d0d1a1fd43f987ff1fe21d543b887670f06116c5eb90f726fe0e3c7f2838d037601ca004c013016a00645b38c21001e08fc2e98bb5274e002460c4019802607f4007823f0ba60ddc2d8827d00322e2c336868d0fea1fcc3ff8ff90ee21d9c3c18bdb1a66470ca024019a20a1ffc3c187f30ece3fb43fa8771002607f4007823f2b5e1d542ee85072a0600641c682d100e22df200cc013274e199c007823f0b6209f40a68d330109004e01b8019001e174c029801d0026027c3fa875f00762f5c9d38bd313f60ddc022865b061a0c841938329160a0ccc055800b023e3c4405181b6808b27ec005869517ae4e9c5e9854f0d06012400783770ba6014c04f87f31fda128424f804500aa448c02b85dd2a0652e4a884057801e49641688a4f02bd01566f692790a0101162a786950d0601240ce84fb1bda317c916403b80262f6a01bc09f0032004c3f98fed17b62f540aa8bd6803b004c007801d03ea56545e7401d813e1fd47fc8075002607fc8728bd48027003c00e86950ba6004c02e80aa8027007400c809f0fea1d7c007803714623264009898909de0d24022401386ee000c2e9805323962cf4817811f1d5a06c47a6835f014a004a01bc019003a003c2e98053013e1fcc7f687fb0dbe1fd43b8875f001600dc5048c1d06ee4e9c60c86830a9e015489d803b04c609bc8d085dd1bda10ec02b80f91621015e19095be80ab07fc88c8b110642086411480608077141c0078377013e1fec36f913b02be09b401d4037801e174c04f87ff0f061fcc7f687f50ee23fe4835838d1fe2054c28382d10bba157ca8181ff00e207d200ec019001e00dc02a801d013e1fd47fc915107860f1c87286670fe63fb446b84ad03d20c7c02b8f211839015e04f87ff0f061fcc7f6906b071e0e347f891cf08b603bc0df82b3118204ca00eca2b06ee008c00e4055997a027c3fa8ff90ebe4544259902f008b008c59e4037806e027c3fa8ff9001e011465e40378032027c3fa875f1ff2003c02a803703fe4464069800f043252b4190809f0fea3fe40ff855f0a7232e445f93a719621a0c030800a80ab027c3fa8ff9001e011687281ff006f00dc0fa403b801e174c1248683013e1fec36f82d105f2187450285dd048100deaca80aa8033008c01b8019031a2cf200cc09f0fea0b0c01b81ff1ff24394055803b0d76003c2eb87f31fda1dc40c68b37160a054c00c8561090203c201dc75f001e2c740318a08806f002c00781f506ee175c03380aa803b027c3fa87710ebe2f541638b368033027c3ff8783071a490c7f8400f801e00dc05a803b003202ac011809f0fea1d7c00e9357166e011454b4019804600ec01b80b5013e1fd405588ab003100ee055800f006e0c1405a809f0fea3fe487281ff2a3607d2007c037007602d404f87f50ebe3fe4011800f00aa454425993ca80ab00ec01b800f016a2bb400e8ad6801f00ec045800f15de024454b400f806e00ec05a809f0ff61b7c045800f00aa186c3fa8ff915d216848a9805a801f00dc01d80b5013e1fd47fc838b0ada3eec007805680ab022c02a8037016a00ec04f87f50ebe3fe404b902f00f6024602a8037016a027c3fa803b01161dc41a3809b0122015a04dc667013e1fd43ea87f30a7a178493e9381256e141c2498431013313f40054097811600dc05a803b013e1fd43ea8ff907162a6c54b90e5297e516494740918492)))) (q (q (ReplayFast.packedGroup 5 0xa007cf9f009e3e92005c59f000500262d480038006001601080aa800700cc0098023000a007434a801b003200dc0088009003e003c017802906ee174c00186c106561df4405838d1d120b4401c86830a9e00540288045008611a404c8049014a002c97c4015806a093c33890f4800b006c00c80110bc20094002853d003e003c014831106ee439c1338017270e00540cb811f11bd005e00b853d0bc20cac3be880b071a3c8435982df0ce206fc09a844d08a64792012c0110bc2006c00c801f001e00a401d831106ee17641b2826306d64a4a00cc01b00220b6c01f800f24be18bc3c082090dbe00f40024011806e0062004c037003200dc01f800f001200ac00d832d002619cc01480250022516c8c68005003a098c2e8802c8013006c01b800f007e002400c802b06ee004c00b8041023e048c09088df0656065c3b4877d101601e4035808f262e025482882df0bda0462020c67306ee09f4817875d1fda1d9c46a81491d1234ca01bc0ab0046007c01b805b0ec61d743dd8fed11aa003c2d18005006601040318013005208240828563003a173c0a9405b801e00cc2d18005223208240208063005100de2d585a3006d00ee3bb8811007500fe011801e807b165c19e8038804b006400d801f007a02cc0154021804a0084a8d8032804b008406a82f1060600cc01f889b032e072c012838880b3010c04c40258d7e04bc877951b03c6146c70a802480af103402d40558826016a027c40500b5011e1ee805a801710ec00540458a2a002a021c4990015010634b800a807f5654176403b9d1200ea004c311061e002201ec01f041200a201dc597007100160028cac805b00140164039800a32d201bc005049900d60028c8880670014517402f800a2322015c005171100a60028ac2803f001459d401d800a32ea00dc005183d00660028cbe802f00144624013800a330a007c00517b100260028b60800f02e40624005800a0b3c0034005800a00244c08009195e00bc33395170079001600382cf0156003c04f87f50ebe00bc00291190079001601b800f000a027c3fa875f00260d1c003827d005e00243448e3900c616bc2b68249000207b411d87350e5a084402595ac802705b4003827d005e002420080871ca23d1474b811f19ee0cd49fa86e9007e030a002c007005e002427584e100b6316406f8ccb098a16c4aca804503aa00145ef400f805e003c009800922262e02007c007006e0ddc00780170b6205b40178009002600a43fa87f30ffe1d7c3b887670f06482c1958125065e2d7401c8bb6802712bc017800917a241345c0400f800e575c05540078156001c00e800f003e) (ReplayFast.packedGroup 4 0x7940328ecd1f7216948708aeb0d423eac1d1804b000e01b48e081030e65005600c801507fa520c25b815b03720544789402388da184a010c0930032020c7668021296a05742e6829908690086049808301ba11ac02c401f80063b3406680d701b60ff41fc8cf10b4a43841da8fab0d4247043058fc1000f009c003401d80063efc7d88057009e3a547d5825f1f2a00742d2825704ba53c40008f571f72007c7d182cd058a3f047c384170aea456200fc005003e0d1c2288fbf00ae3a5412f8f9500020ac400a8f4301de00847898fa3097a434c1c381c91e610086002860d1f45007e0028fbf00ae3a5412f8f9500020ac41238d651f463d0c077827703720e1200ec0031f7e015c74a85a904be3b3c7ca825d1eae095c00082b103ca537c7558fd71f8200741668fa2803b00141a386130037046c7d1401980063efc00580191f62015c0278e951f56013403b825f1d9e16a412b825d0b823e540008f57042a3f0200cc00300160064011801b1d2a013404090e10d4600c47a6401b8006002c7668fbf002a01547d58cf125723f6406480d9239a00347e083cd031e0efa00cc023002a24c400b8139121a3be200bd3b9000500567a18017002a3a5200bc0231e8605b47df817702fa3c4c77c810d0fdd00560bf8fbe802716b400140118b4a)) (q (ReplayFast.packedGroup 3 0x60a002c0ab0012002c00280111a320034641806f004e56b2002c00d001200140238c86800b003400a800100164f8c0028f9e802b11c400b80aa8007121c9608002801b473400140078d6e000a002c0050701000600185ad0006167c7df80011d2a01547d5818500050006002801d04ae000412e8f57002a0d1c003801b07f9001e001801d1d9a0064870800d0d42020c03f85a5003e31740118fab1f82001c2e280530e66055c05d40158006007400c85a9010601fc00f80231f820ae475587392052005406c802525723eac2d2825f000e3e5401094df1d9d0096001801f00463f0415c8eab0e7240a400a80d9019e) (q (ReplayFast.packedGroup 2 0x40048003001200148408015000216542454005800a002400a8001001a121a002c0150002001407e8009002d001600a8001001200141a291d5000e5092002cfa5000a002c0b48971000f001c299400b9f4a0054000800b27c63e7c00780111e1201a400c84bd1e19006664187bd1319005e243848b000e) (ReplayFast.packedGroup 0 0x13002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33246 : (runProg 6 (evenMask 217) (s33246,get4 s33246 0) p33246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h64 h80 h84 h92 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s33246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z869,(R (R (R Z4972 u14 14) u48 48) u93 93),Z869,Z869⟩,⟨Z1818,(R (R Z5580 u93 93) u127 127),Z1818,Z1818⟩,⟨Z2852,(R (R Z6456 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u84 Z183 84),Z4359,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1079,Z5216,Z1079,Z1079⟩,⟨Z2073,(R (R Z5719 u38 38) u102 102),Z2073,Z2073⟩,⟨(R u121 Z3058 121),(R Z6755 u31 31),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4736 u14 14),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1224,(R Z5326 u127 127),Z1224,Z1224⟩,⟨(R Z2345 u110 110),(R Z5840 u48 48),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3384,(R Z7144 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4853 u38 38) u102 102),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5458 u38 38) u102 102),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2644 116),(R (R Z6132 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3617,(R Z7639 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4035,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5003 u14 14) u38 38) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u116 Z1850 116),(R (R (R Z5607 u38 38) u102 102) u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2905 116),(R Z6518 u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4471 u38 38) u102 102),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1123,(R Z5239 u45 45),Z1123,Z1123⟩,⟨(R u121 Z2128 121),(R (R (R Z5735 u38 38) u48 48) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z6851 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u42 Z450 42),Z4775,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u121 Z1265 121),(R Z5351 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2440,(R Z5859 u127 127),Z2440,Z2440⟩,⟨Z3469,Z7278,Z3469,Z3469⟩⟩,⟨⟨(R Z646 u93 93),(R Z4885 u48 48),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5491 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6232,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3691,(R (R (R Z7735 u28 28) u31 31) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4119 u14 14) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z944 84),(R (R Z5028 u14 14) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1921 u102 102),(R (R (R Z5655 u38 38) u45 45) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2949 121),(R (R Z6568 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4541 u38 38) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5265 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R (R (R Z5751 u38 38) u102 102) u127 127),Z2210,Z2210⟩,⟨(R Z3315 u127 127),(R (R Z6972 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z493,Z4804,Z493,Z493⟩,⟨(R Z1338 u92 92),(R (R Z5390 u45 45) u48 48),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u57 Z2518 57),Z5974,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,(R (R (R Z7447 u28 28) u80 80) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R Z4903 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1715,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1715,Z1715⟩,⟨Z2758,(R (R Z6316 u31 31) u80 80),Z2758,Z2758⟩,⟨Z3776,(R (R Z7762 u28 28) u92 92),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5051 u14 14),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2012 71),(R (R Z5686 u45 45) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6632,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4649 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5300,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u42 Z2245 42),(R Z5815 u127 127),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3337,(R (R (R Z7072 u28 28) u80 80) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z538,(R Z4831 u48 48),Z538,Z538⟩,⟨Z1393,(R Z5429 u93 93),Z1393,Z1393⟩,⟨(R (R Z2584 u52 52) u58 58),Z6026,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3566,(R (R Z7568 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z4952 u14 14) u93 93),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1787,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1787,Z1787⟩,⟨Z2827,(R Z6386 u108 108),Z2827,Z2827⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R (R (R Z4980 u14 14) u38 38) u102 102),Z882,Z882⟩,⟨Z1823,(R (R Z5587 u38 38) u102 102),Z1823,Z1823⟩,⟨Z2864,Z6472,Z2864,Z2864⟩⟩,⟨⟨Z189,(R Z4397 u93 93),Z189,Z189⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5221 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2078 u102 102),(R (R Z5723 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3071,(R Z6814 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R Z4742 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,(R Z5335 u93 93),Z1228,Z1228⟩,⟨Z2418,(R Z5845 u48 48),Z2418,Z2418⟩,⟨Z3390,(R (R (R Z7192 u28 28) u80 80) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z574,(R (R (R Z4858 u38 38) u102 102) u127 127),Z574,Z574⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5462 u38 38) u102 102),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2649 116),Z6188,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3644,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4060 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R (R (R Z5007 u14 14) u38 38) u102 102),Z907,Z907⟩,⟨Z1857,Z5623,Z1857,Z1857⟩,⟨(R u116 Z2916 116),(R (R (R Z6536 u28 28) u31 31) u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z295 u102 102),Z4500,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1127,(R Z5246 u127 127),Z1127,Z1127⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z5739 u38 38) u102 102),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3208 126),(R Z6865 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z469,Z4781,Z469,Z469⟩,⟨(R u121 Z1277 121),(R Z5356 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2452 u127 127),Z5866,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3475,Z7337,Z3475,Z3475⟩⟩,⟨⟨Z684,Z4889,Z684,Z684⟩,⟨(R u65 Z1689 65),Z5500,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6248,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3713,(R (R Z7741 u28 28) u92 92),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4195,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R (R Z5034 u14 14) u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),(R (R Z5659 u38 38) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R Z6584 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4548 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5283,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2228,(R (R Z5795 u45 45) u127 127),Z2228,Z2228⟩,⟨Z3320,(R Z6988 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z503,Z4811,Z503,Z503⟩,⟨Z1355,(R Z5395 u45 45),Z1355,Z1355⟩,⟨(R u121 Z2538 121),Z5988,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3527,(R (R (R Z7457 u31 31) u80 80) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,(R (R Z5531 u93 93) u127 127),Z1741,Z1741⟩,⟨Z2769,(R Z6332 u80 80),Z2769,Z2769⟩,⟨Z3783,(R Z7771 u31 31),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4271 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5194 u93 93),Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z5691 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6652,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4664 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1208 u20 20),Z5304,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2252,(R (R (R Z5822 u45 45) u48 48) u127 127),Z2252,Z2252⟩,⟨Z3352,(R (R Z7108 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z544,Z4835,Z544,Z544⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5434,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u116 Z2602 116),Z6052,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3574,(R (R Z7590 u28 28) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z819 1),(R Z4957 u14 14),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1793,(R (R Z5563 u45 45) u93 93),Z1793,Z1793⟩,⟨Z2831,(R (R Z6410 u28 28) u92 92),Z2831,Z2831⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R Z4985 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,(R (R Z5599 u38 38) u102 102),Z1831,Z1831⟩,⟨(R Z2875 u127 127),Z6492,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R Z5226 u93 93),Z1106,Z1106⟩,⟨(R Z2082 u102 102),(R (R (R Z5727 u38 38) u45 45) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6841 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4746 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5341 u38 38) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2426 u48 48),(R Z5850 u48 48),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3428,(R (R Z7251 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4872,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5478,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2693 116),(R Z6200 u31 31),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3651,(R Z7674 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4088 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),Z917,Z917⟩,⟨Z1871,(R Z5636 u48 48),Z1871,Z1871⟩,⟨(R u116 Z2923 116),(R (R Z6548 u28 28) u92 92),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4524 u38 38) u45 45) u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1135 7),Z5253,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u42 Z2151 42),(R (R Z5743 u38 38) u102 102),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6878 u108 108),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z480,(R (R Z4788 u38 38) u102 102),Z480,Z480⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5366 u38 38) u48 48) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z5871 u127 127),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3495,(R (R Z7357 u28 28) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4893 u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5507 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,Z6268,Z2719,Z2719⟩,⟨Z3732,(R (R Z7749 u28 28) u92 92),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4211 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5040 u14 14) u48 48),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1990 7),(R Z5673 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z6600 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4630 u45 45),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z5289 u45 45),Z1182,Z1182⟩,⟨Z2234,Z5802,Z2234,Z2234⟩,⟨Z3324,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z518,(R Z4820 u93 93),Z518,Z518⟩,⟨Z1379,Z5409,Z1379,Z1379⟩,⟨(R u121 Z2547 121),Z5998,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R Z7518 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4941 u14 14) u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u102 102),(R (R (R Z5536 u38 38) u93 93) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 Z2803 126),Z6352,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3789,(R (R Z7778 u31 31) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z141,(R Z4316 u93 93),Z141,Z141⟩,⟨Z1062,(R Z5200 u45 45),Z1062,Z1062⟩,⟨Z2030,Z5699,Z2030,Z2030⟩,⟨(R u57 Z3030 57),Z6672,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4688,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1213 84),(R Z5311 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2262,(R Z5829 u45 45),Z2262,Z2262⟩,⟨Z3359,(R (R (R Z7128 u28 28) u31 31) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z548,(R Z4842 u48 48),Z548,Z548⟩,⟨(R u126 Z1542 126),Z5440,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2626,(R Z6068 u31 31),Z2626,Z2626⟩,⟨Z3591,(R (R Z7594 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z843 65),(R Z4961 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1803,Z1803⟩,⟨Z2836,Z6420,Z2836,Z2836⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4014,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R (R Z4994 u14 14) u45 45),Z895,Z895⟩,⟨(R Z1843 u52 52),(R (R Z5603 u38 38) u102 102),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2888,Z6502,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4435,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,(R Z5232 u93 93),Z1112,Z1112⟩,⟨(R u121 Z2121 121),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3195 126),(R (R Z6845 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4750 u14 14) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),Z5346,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2431,Z5854,Z2431,Z2431⟩,⟨Z3443,(R (R Z7256 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4876 u45 45) u48 48),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5485 u45 45),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u116 Z2697 116),Z6216,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3663,(R (R Z7696 u28 28) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4104 u14 14),Z35,Z35⟩,⟨(R Z940 u20 20),(R Z5024 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,(R Z5646 u127 127),Z1911,Z1911⟩,⟨(R u57 Z2941 57),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4531 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R (R Z5747 u38 38) u102 102),Z2194,Z2194⟩,⟨(R u126 Z3303 126),Z6926,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z489 u106 106),Z4797,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1322,(R (R Z5370 u38 38) u102 102),Z1322,Z1322⟩,⟨Z2507,Z5964,Z2507,Z2507⟩,⟨Z3503,(R Z7418 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z705,Z4898,Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5516 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6300 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3754,(R (R Z7754 u28 28) u92 92),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R (R Z5046 u14 14) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1996 7),Z5678,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6614 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4637 u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,(R Z5296 u48 48),Z1196,Z1196⟩,⟨(R Z2239 u108 108),Z5809,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3328,(R (R Z7005 u31 31) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z525,Z4826,Z525,Z525⟩,⟨(R Z1389 u92 92),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2556,Z6010,Z2556,Z2556⟩,⟨Z3548,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3548,Z3548⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4948 u14 14),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1765,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R (R Z6364 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,(R Z7808 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4344 u48 48),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1074 u93 93),(R Z5208 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5704 u127 127),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z3034 57),Z6688,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4712,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),Z5318,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,(R (R Z5834 u45 45) u127 127),Z2336,Z2336⟩,⟨Z3376,(R (R Z7132 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z555,(R Z4848 u127 127),Z555,Z555⟩,⟨(R Z1547 u93 93),(R Z5453 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2635 u52 52),Z6114,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3613,(R Z7608 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4967 u14 14) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R Z5575 u93 93),Z1814,Z1814⟩,⟨Z2840,(R Z6434 u108 108),Z2840,Z2840⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z871,(R (R Z4973 u14 14) u93 93),Z871,Z871⟩,⟨Z1819,(R Z5581 u93 93),Z1819,Z1819⟩,⟨Z2854,(R Z6460 u31 31),Z2854,Z2854⟩⟩,⟨⟨(R u84 Z184 84),(R Z4375 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1082,Z5217,Z1082,Z1082⟩,⟨Z2074,(R (R Z5720 u38 38) u102 102),Z2074,Z2074⟩,⟨(R u121 Z3059 121),(R Z6760 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R (R Z4737 u14 14) u93 93),Z387,Z387⟩,⟨(R u84 Z1225 84),(R Z5328 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2346 u110 110),(R (R Z5842 u48 48) u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3385,(R Z7154 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4854 u38 38) u102 102),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5459 u38 38) u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2645 116),Z6172,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3619,(R (R (R Z7643 u28 28) u31 31) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z904 84),(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1851,Z5619,Z1851,Z1851⟩,⟨(R u116 Z2910 116),(R Z6520 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z287,Z4478,Z287,Z287⟩,⟨Z1124,Z5242,Z1124,Z1124⟩,⟨(R Z2131 u106 106),(R (R (R Z5736 u38 38) u48 48) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3203 126),(R (R Z6852 u31 31) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u42 Z456 42),Z4778,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1270 121),(R (R Z5352 u38 38) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2448 u127 127),(R Z5861 u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3470,(R Z7283 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z647,(R Z4886 u48 48),Z647,Z647⟩,⟨(R u1 Z1666 1),Z5495,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6236 u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3692,(R (R (R Z7736 u28 28) u31 31) u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4120 u14 14) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1922 u102 102),(R (R (R Z5656 u38 38) u48 48) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2951 121),(R Z6572 u31 31),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4543 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z5266 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R (R (R Z5752 u38 38) u102 102) u127 127),Z2212,Z2212⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨Z496,Z4807,Z496,Z496⟩,⟨Z1339,(R Z5391 u45 45),Z1339,Z1339⟩,⟨(R u57 Z2524 57),Z5978,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3521,(R (R (R Z7448 u28 28) u80 80) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z4921 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u42 Z1720 42),(R (R Z5525 u48 48) u93 93),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2761,(R Z6318 u80 80),Z2761,Z2761⟩,⟨Z3778,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4249 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R Z5053 u14 14) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R Z5687 u48 48),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6636,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4650 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1204 u20 20),Z5301,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u42 Z2246 42),(R (R Z5819 u45 45) u48 48),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3339,(R (R Z7085 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z540,Z4832,Z540,Z540⟩,⟨Z1464,(R (R Z5430 u93 93) u127 127),Z1464,Z1464⟩,⟨(R (R Z2585 u54 54) u58 58),Z6036,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3568,(R (R Z7578 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨Z811,(R Z4953 u14 14),Z811,Z811⟩,⟨Z1788,(R (R Z5560 u45 45) u93 93),Z1788,Z1788⟩,⟨Z2828,Z6400,Z2828,Z2828⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,(R Z4982 u14 14),Z884,Z884⟩,⟨Z1825,Z5589,Z1825,Z1825⟩,⟨(R Z2872 u127 127),Z6476,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5222 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2079 u102 102),(R (R (R Z5724 u38 38) u102 102) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6823,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4743 u14 14) u45 45),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1232,(R Z5337 u93 93),Z1232,Z1232⟩,⟨Z2420,(R (R Z5846 u48 48) u127 127),Z2420,Z2420⟩,⟨Z3422,(R (R Z7217 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4869 u48 48),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1606,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1606,Z1606⟩,⟨Z2651,Z6192,Z2651,Z2651⟩,⟨Z3645,(R Z7652 u31 31),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4067 u14 14) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R (R (R Z5008 u14 14) u38 38) u102 102),Z908,Z908⟩,⟨(R u116 Z1860 116),(R Z5624 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2917 116),(R (R Z6538 u28 28) u92 92),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z296 u102 102),Z4506,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1128,(R (R Z5247 u38 38) u102 102),Z1128,Z1128⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z5740 u38 38) u102 102),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6866,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z472,Z4782,Z472,Z472⟩,⟨(R Z1282 u93 93),(R Z5362 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2453 u127 127),(R Z5868 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3488,(R Z7339 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z686,Z4890,Z686,Z686⟩,⟨(R u65 Z1692 65),(R Z5502 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6252,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3716,(R (R Z7743 u28 28) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4197 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R (R (R Z5035 u14 14) u45 45) u127 127),Z969,Z969⟩,⟨(R u7 Z1984 7),(R (R Z5660 u38 38) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R (R Z6588 u31 31) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4595 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5285 u45 45) u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,(R Z5796 u48 48),Z2230,Z2230⟩,⟨Z3321,(R (R (R Z6992 u28 28) u31 31) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z512,(R Z4812 u127 127),Z512,Z512⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5397 u48 48),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2541 121),(R (R Z5990 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,(R (R Z7491 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R Z4928 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R (R (R Z5533 u38 38) u93 93) u102 102),Z1754,Z1754⟩,⟨Z2770,(R (R Z6334 u80 80) u108 108),Z2770,Z2770⟩,⟨Z3784,(R (R Z7772 u31 31) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4289,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5195,Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R (R Z5692 u48 48) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6656,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4666 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R Z5306 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u42 Z2256 42),(R Z5824 u45 45),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3353,Z7112,Z3353,Z3353⟩⟩,⟨⟨Z545,Z4836,Z545,Z545⟩,⟨(R (R Z1472 u30 30) u61 61),Z5437,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2611,Z6056,Z2611,Z2611⟩,⟨Z3575,(R (R Z7591 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4958 u14 14) u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1796,(R (R Z5566 u48 48) u93 93),Z1796,Z1796⟩,⟨Z2832,(R (R Z6412 u28 28) u92 92),Z2832,Z2832⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3976 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R Z4987 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,(R (R (R Z5600 u38 38) u45 45) u102 102),Z1833,Z1833⟩,⟨(R Z2876 u127 127),(R (R Z6494 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4419 u93 93) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R (R Z5227 u45 45) u93 93),Z1107,Z1107⟩,⟨Z2083,(R (R (R Z5728 u38 38) u45 45) u102 102),Z2083,Z2083⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6842 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4747 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5343,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2427 u45 45),(R (R Z5851 u48 48) u127 127),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3430,(R (R Z7252 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),Z4873,(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨Z1634,Z5479,Z1634,Z1634⟩,⟨(R u116 Z2694 116),Z6202,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3653,(R (R Z7691 u28 28) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4092 u14 14) u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R (R Z5021 u14 14) u45 45),Z932,Z932⟩,⟨(R (R Z1893 u38 38) u45 45),Z5639,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2924,(R (R Z6550 u28 28) u92 92),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4525 u38 38) u48 48) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5255,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z5744 u38 38) u102 102),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6880 u108 108),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z483,Z4790,Z483,Z483⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5367 u38 38) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z5872 u127 127),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3498,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z4895,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5509 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z6272,Z2735,Z2735⟩,⟨Z3750,(R (R (R Z7750 u28 28) u92 92) u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4219,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R Z5043 u14 14),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1992 7),Z5674,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6602,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4632 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,(R (R Z5291 u45 45) u127 127),Z1184,Z1184⟩,⟨(R Z2236 u108 108),Z5804,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3325,(R (R Z7000 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z519,(R Z4822 u93 93),Z519,Z519⟩,⟨Z1384,(R Z5411 u127 127),Z1384,Z1384⟩,⟨(R u121 Z2548 121),Z6002,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R (R (R Z7522 u28 28) u31 31) u92 92),Z3545,Z3545⟩⟩,⟨⟨Z764,(R (R Z4945 u14 14) u48 48),Z764,Z764⟩,⟨(R Z1762 u106 106),(R (R (R Z5537 u38 38) u93 93) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2807 126),Z6356,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3801,(R (R Z7787 u31 31) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4325 u38 38) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1070 u93 93),Z5203,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2036,(R Z5701 u127 127),Z2036,Z2036⟩,⟨(R u57 Z3031 57),(R Z6674 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4696,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1215 84),Z5314,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2267 u48 48),(R (R Z5831 u45 45) u127 127),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3372,(R (R Z7129 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z550,Z4845,Z550,Z550⟩,⟨(R u126 Z1544 126),(R (R Z5443 u38 38) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2631,Z6076,Z2631,Z2631⟩,⟨Z3593,(R (R Z7596 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z845 65),(R Z4962 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z5572 u93 93),Z1805,Z1805⟩,⟨Z2837,Z6424,Z2837,Z2837⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4025,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z899,(R (R Z4995 u14 14) u48 48),Z899,Z899⟩,⟨Z1845,(R (R Z5604 u38 38) u102 102),Z1845,Z1845⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6508,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,(R Z4440 u45 45),Z247,Z247⟩,⟨Z1114,(R (R Z5234 u93 93) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2123 121),(R (R (R Z5732 u38 38) u48 48) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3197 126),(R (R Z6847 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4769,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1251 57),Z5347,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2432,(R Z5856 u127 127),Z2432,Z2432⟩,⟨Z3445,(R (R Z7261 u31 31) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4882 u45 45) u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z5487 u45 45) u127 127),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u116 Z2698 116),(R Z6218 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3670,(R (R Z7701 u31 31) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4111 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z5025 u14 14),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1914,Z5647,Z1914,Z1914⟩,⟨(R u57 Z2945 57),(R (R Z6558 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4535 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R Z5262 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R (R Z5748 u38 38) u102 102),Z2196,Z2196⟩,⟨(R u126 Z3304 126),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4798 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1331,(R (R Z5371 u38 38) u102 102),Z1331,Z1331⟩,⟨(R u57 Z2509 57),Z5968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7428 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z707 7),(R Z4900 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5517 u93 93),Z1706,Z1706⟩,⟨Z2746,(R Z6304 u80 80),Z2746,Z2746⟩,⟨Z3756,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4239,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5047 u14 14),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1997 7),(R Z5679 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z6616 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4640 u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,(R (R Z5297 u48 48) u127 127),Z1197,Z1197⟩,⟨(R Z2240 u108 108),(R Z5810 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3331,(R Z7018 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z526,(R (R Z4827 u38 38) u102 102),Z526,Z526⟩,⟨(R Z1390 u92 92),(R (R Z5423 u45 45) u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2560,Z6012,Z2560,Z2560⟩,⟨Z3550,(R (R Z7530 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R Z4949 u14 14),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1771,(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),Z1771,Z1771⟩,⟨(R Z2821 u102 102),(R Z6368 u31 31),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3823,(R Z7814 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4345,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1075 u93 93),Z5210,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2055 u48 48),(R Z5706 u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3046 121),(R Z6698 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4716,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1221 84),(R Z5319 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2339,(R (R Z5836 u45 45) u127 127),Z2339,Z2339⟩,⟨Z3378,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z557,(R (R Z4850 u38 38) u102 102),Z557,Z557⟩,⟨Z1584,(R (R Z5455 u38 38) u102 102),Z1584,Z1584⟩,⟨(R Z2637 u52 52),Z6118,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3614,(R Z7614 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z4968 u14 14) u38 38) u93 93) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1815,(R (R Z5576 u93 93) u127 127),Z1815,Z1815⟩,⟨Z2842,Z6440,Z2842,Z2842⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R (R Z4975 u14 14) u93 93),Z873,Z873⟩,⟨Z1820,(R (R Z5583 u93 93) u127 127),Z1820,Z1820⟩,⟨Z2855,Z6464,Z2855,Z2855⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1088,Z5218,Z1088,Z1088⟩,⟨Z2076,(R (R Z5721 u38 38) u102 102),Z2076,Z2076⟩,⟨(R u121 Z3060 121),(R (R (R Z6783 u28 28) u80 80) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4739 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R (R (R Z5329 u38 38) u93 93) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2347,(R Z5843 u48 48),Z2347,Z2347⟩,⟨Z3386,(R Z7169 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4855 u38 38) u102 102),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5460 u38 38) u102 102),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2646 116),(R Z6176 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3620,(R (R Z7646 u28 28) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u116 Z1854 116),Z5620,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2911 116),Z6524,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z290,(R Z4485 u48 48),Z290,Z290⟩,⟨Z1125,Z5243,Z1125,Z1125⟩,⟨(R u46 (R u42 Z2137 42) 46),(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u126 Z3204 126),Z6858,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u42 Z460 42),Z4779,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u121 Z1271 121),Z5354,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2450 u127 127),Z5863,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3471,(R (R Z7322 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R Z651 u93 93),(R Z4887 u48 48),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1672 1),Z5496,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6240,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3696,(R (R (R (R Z7737 u28 28) u31 31) u92 92) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4192,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),(R (R Z5030 u14 14) u45 45),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,(R (R Z5657 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u121 Z2952 121),(R Z6576 u31 31),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4545 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,(R (R Z5789 u45 45) u48 48),Z2213,Z2213⟩,⟨Z3318,(R Z6978 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z497,Z4809,Z497,Z497⟩,⟨(R Z1340 u92 92),(R Z5392 u45 45),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u57 Z2525 57),Z5984,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3522,(R (R (R (R Z7449 u28 28) u80 80) u92 92) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z723 7),(R Z4922 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u42 Z1726 42),(R Z5527 u93 93),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2766,(R Z6324 u80 80),Z2766,Z2766⟩,⟨Z3780,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z5054 u14 14),Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z5689 u48 48),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z6638 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R Z4651 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),(R Z5302 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,(R (R Z5820 u45 45) u48 48),Z2250,Z2250⟩,⟨Z3341,(R Z7091 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z541,Z4833,Z541,Z541⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5431,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6040,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3570,(R (R (R Z7588 u28 28) u31 31) u92 92),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),(R Z4954 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5561 u45 45) u93 93),Z1790,Z1790⟩,⟨Z2829,Z6404,Z2829,Z2829⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R (R Z4983 u14 14) u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1827,(R Z5591 u48 48),Z1827,Z1827⟩,⟨(R Z2873 u127 127),(R Z6480 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4409 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5223 u93 93),Z1103,Z1103⟩,⟨(R Z2080 u102 102),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z6839 u28 28) u31 31) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4744 u14 14) u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5339 u93 93) u127 127),Z1235,Z1235⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z5847 u48 48),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3425,(R (R (R Z7248 u28 28) u31 31) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4870,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5475,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2658,(R (R Z6194 u28 28) u92 92),Z2658,Z2658⟩,⟨Z3647,Z7661,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4068 u14 14) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z910,(R (R (R Z5009 u14 14) u38 38) u102 102),Z910,Z910⟩,⟨(R u116 Z1863 116),(R Z5626 u45 45),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2920,(R (R Z6542 u28 28) u92 92),Z2920,Z2920⟩⟩,⟨⟨(R Z297 u102 102),(R Z4510 u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1129,Z5249,Z1129,Z1129⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z5741 u38 38) u102 102),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6874 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z477,(R Z4783 u127 127),Z477,Z477⟩,⟨Z1288,(R (R Z5364 u38 38) u102 102),Z1288,Z1288⟩,⟨Z2488,Z5869,Z2488,Z2488⟩,⟨Z3489,(R (R (R Z7353 u28 28) u31 31) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z695,Z4891,Z695,Z695⟩,⟨(R u65 Z1694 65),Z5503,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6256 u28 28) u92 92),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3719,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4199 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R (R Z5037 u14 14) u48 48),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),(R (R Z5661 u38 38) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z6592 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4599,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5287 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2232,(R Z5798 u48 48),Z2232,Z2232⟩,⟨Z3322,(R (R Z6995 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z514,(R (R (R Z4815 u38 38) u93 93) u102 102),Z514,Z514⟩,⟨(R (R Z1364 u28 28) u31 31),Z5405,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 Z2542 121),(R (R Z5992 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,(R (R Z7502 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z748 71),(R Z4934 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2771,(R (R Z6336 u80 80) u108 108),Z2771,Z2771⟩,⟨Z3786,(R Z7775 u31 31),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4308,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1053,Z5196,Z1053,Z1053⟩,⟨(R u71 Z2022 71),Z5696,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z6658 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4683,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5307,Z1210,Z1210⟩,⟨(R u42 Z2257 42),(R (R Z5827 u45 45) u127 127),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3355,(R (R Z7118 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z546,(R (R Z4838 u38 38) u102 102),Z546,Z546⟩,⟨(R u126 Z1539 126),Z5438,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2613,Z6060,Z2613,Z2613⟩,⟨Z3579,(R (R Z7592 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4959 u14 14) u48 48),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1799,(R (R Z5568 u48 48) u93 93),Z1799,Z1799⟩,⟨Z2833,(R Z6416 u31 31),Z2833,Z2833⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4005 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1836,(R (R (R Z5601 u38 38) u48 48) u102 102),Z1836,Z1836⟩,⟨(R Z2877 u127 127),(R (R Z6496 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4423,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5230 u93 93),Z1108,Z1108⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R (R Z5729 u38 38) u45 45) u102 102),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6843 u28 28) u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4748 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R Z5344 u45 45),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2428,(R (R Z5852 u48 48) u127 127),Z2428,Z2428⟩,⟨Z3437,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),Z4874,(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5480 u127 127),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u116 Z2695 116),Z6208,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3656,(R (R Z7692 u28 28) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4096 u14 14) u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,(R (R Z5022 u14 14) u48 48),Z935,Z935⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z5642 u127 127),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z2928,(R (R Z6552 u28 28) u92 92),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4527 u38 38) u48 48) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5257 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z5745 u38 38) u102 102),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3301 126),(R (R Z6891 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z487,Z4794,Z487,Z487⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5368 u38 38) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2504 u80 80) u110 110),Z5954,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3500,(R Z7379 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z703 u110 110),Z4896,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6276,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3752,(R (R Z7751 u28 28) u92 92),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4221 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5044 u14 14),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1993 7),Z5676,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z6606,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4633 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1186,(R Z5292 u48 48),Z1186,Z1186⟩,⟨(R Z2237 u108 108),(R Z5806 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3326,(R Z7001 u31 31),Z3326,Z3326⟩⟩,⟨⟨Z522,(R Z4823 u93 93),Z522,Z522⟩,⟨Z1386,(R Z5416 u127 127),Z1386,Z1386⟩,⟨(R u121 Z2550 121),Z6006,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,(R (R Z7525 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z775,(R Z4946 u14 14),Z775,Z775⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5538 u38 38) u93 93) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2809 126),Z6360,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3803,(R (R Z7793 u31 31) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4327 u38 38) u102 102),Z163,Z163⟩,⟨Z1072,Z5205,Z1072,Z1072⟩,⟨(R (R Z2052 u38 38) u48 48),Z5702,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3032 57),(R Z6676 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4697,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,Z5315,Z1217,Z1217⟩,⟨Z2332,(R Z5832 u45 45),Z2332,Z2332⟩,⟨Z3373,(R (R Z7130 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z551,Z4846,Z551,Z551⟩,⟨(R u126 Z1545 126),Z5449,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2632,Z6084,Z2632,Z2632⟩,⟨Z3594,(R Z7597 u31 31),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z847 65),(R Z4963 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R Z5573 u93 93),Z1808,Z1808⟩,⟨Z2838,Z6428,Z2838,Z2838⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R Z4997 u14 14),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 Z1847 116),(R (R Z5605 u38 38) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6512,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4444 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1118,Z5235,Z1118,Z1118⟩,⟨(R u121 Z2125 121),(R (R (R Z5733 u38 38) u48 48) u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3199 126),(R Z6848 u31 31),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4770 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),Z5348,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2434,Z5857,Z2434,Z2434⟩,⟨Z3446,(R Z7268 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z629,(R Z4883 u48 48),Z629,Z629⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z5488 u48 48),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6220 u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3689,(R (R (R Z7733 u28 28) u31 31) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4112 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z5026 u14 14),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1919 u102 102),(R Z5649 u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2946 57),(R (R Z6560 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4539 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5263 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R (R (R Z5749 u38 38) u102 102) u127 127),Z2198,Z2198⟩,⟨(R u126 Z3305 126),(R Z6955 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z491 u106 106),Z4800,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1336 u92 92),(R (R (R Z5372 u38 38) u102 102) u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u57 Z2512 57),(R Z5970 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R (R (R (R Z7444 u28 28) u31 31) u80 80) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z710 7),Z4901,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5518 u93 93),Z1712,Z1712⟩,⟨Z2751,(R (R (R Z6310 u28 28) u80 80) u92 92),Z2751,Z2751⟩,⟨Z3763,(R (R Z7758 u28 28) u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4240,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5048 u14 14),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2007 71),(R Z5683 u45 45),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),Z6626,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4646 u45 45) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1198,Z5298,Z1198,Z1198⟩,⟨Z2241,Z5811,Z2241,Z2241⟩,⟨Z3333,(R (R Z7043 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z529,Z4829,Z529,Z529⟩,⟨(R Z1391 u92 92),(R Z5425 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6014 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3563,(R Z7531 u31 31),Z3563,Z3563⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4950 u14 14),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1773,(R (R Z5551 u45 45) u93 93),Z1773,Z1773⟩,⟨Z2825,Z6370,Z2825,Z2825⟩,⟨Z3824,Z7818,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4347,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1076,(R (R Z5211 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2061,(R (R (R Z5717 u38 38) u45 45) u102 102),Z2061,Z2061⟩,⟨(R u121 Z3047 121),(R (R Z6738 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4734 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,Z5321,Z1222,Z1222⟩,⟨(R Z2342 u110 110),(R (R Z5837 u45 45) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3380,(R (R Z7136 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z559,(R (R (R Z4851 u38 38) u45 45) u102 102),Z559,Z559⟩,⟨Z1585,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1585,Z1585⟩,⟨(R u116 Z2640 116),Z6126,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3615,(R Z7623 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z859,(R (R Z4970 u14 14) u93 93),Z859,Z859⟩,⟨Z1816,(R Z5577 u93 93),Z1816,Z1816⟩,⟨Z2843,Z6452,Z2843,Z2843⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z881,(R (R Z4976 u14 14) u93 93),Z881,Z881⟩,⟨Z1822,(R (R Z5585 u93 93) u127 127),Z1822,Z1822⟩,⟨Z2863,Z6468,Z2863,Z2863⟩⟩,⟨⟨(R u84 Z187 84),(R Z4387 u93 93),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5219,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2077 u102 102),(R (R Z5722 u38 38) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z3069 u127 127),(R (R Z6808 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4740 u14 14) u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R (R Z5332 u45 45) u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2401,(R Z5844 u48 48),Z2401,Z2401⟩,⟨Z3388,Z7176,Z3388,Z3388⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4857 u38 38) u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1604 u127 127),(R (R Z5461 u38 38) u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2647 116),Z6184,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3642,(R (R Z7647 u28 28) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4056 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5006 u14 14) u38 38) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u116 Z1856 116),Z5622,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2914,(R (R (R Z6534 u28 28) u31 31) u92 92),Z2914,Z2914⟩⟩,⟨⟨Z294,Z4492,Z294,Z294⟩,⟨Z1126,Z5244,Z1126,Z1126⟩,⟨(R u42 Z2138 42),(R (R Z5738 u38 38) u102 102),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u126 Z3206 126),(R Z6859 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z467,Z4780,Z467,Z467⟩,⟨(R u121 Z1276 121),(R Z5355 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2451 u127 127),Z5864,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,Z7336,Z3472,Z3472⟩⟩,⟨⟨Z683,(R (R Z4888 u48 48) u127 127),Z683,Z683⟩,⟨(R u1 Z1677 1),(R Z5498 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6244,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3708,(R (R (R Z7740 u28 28) u31 31) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4193,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z950 84),(R (R Z5032 u14 14) u45 45),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,(R (R Z5658 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z6580 u31 31),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4547 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5279,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,(R Z5792 u45 45),Z2226,Z2226⟩,⟨Z3319,Z6987,Z3319,Z3319⟩⟩,⟨⟨Z500,Z4810,Z500,Z500⟩,⟨Z1341,(R Z5394 u45 45),Z1341,Z1341⟩,⟨(R u121 Z2535 121),Z5986,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R (R (R Z7452 u28 28) u80 80) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z4925 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u42 Z1732 42),(R Z5530 u93 93),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2767,(R Z6328 u80 80),Z2767,Z2767⟩,⟨Z3782,(R Z7769 u31 31),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4260 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R (R Z5055 u14 14) u127 127),Z1038,Z1038⟩,⟨(R u71 Z2018 71),(R Z5690 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z6644,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4654 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),Z5303,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2251,(R (R Z5821 u45 45) u48 48),Z2251,Z2251⟩,⟨Z3351,(R (R Z7097 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨Z543,Z4834,Z543,Z543⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5432 u38 38) u102 102),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u116 Z2598 116),(R Z6044 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3572,(R (R Z7589 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4955 u14 14) u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,(R (R Z5562 u45 45) u93 93),Z1792,Z1792⟩,⟨Z2830,Z6408,Z2830,Z2830⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z886 u20 20),(R (R Z4984 u14 14) u48 48),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1829,(R Z5597 u127 127),Z1829,Z1829⟩,⟨Z2874,Z6484,Z2874,Z2874⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4412 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1105,Z1105⟩,⟨Z2081,(R (R (R Z5726 u38 38) u45 45) u102 102),Z2081,Z2081⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6840 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4745 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5340,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z5849 u48 48) u127 127),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3427,(R (R Z7250 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),Z4871,(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5476,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2665,(R (R Z6196 u28 28) u92 92),Z2665,Z2665⟩,⟨Z3649,(R Z7663 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4080 u14 14) u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R (R (R Z5010 u14 14) u38 38) u102 102),Z915,Z915⟩,⟨(R Z1866 u108 108),(R Z5628 u45 45),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 Z2921 116),(R (R Z6544 u28 28) u92 92),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4519 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5251 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R (R Z5742 u38 38) u102 102) u127 127),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6875,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z478,Z4787,Z478,Z478⟩,⟨Z1296,(R (R (R Z5365 u38 38) u45 45) u102 102),Z1296,Z1296⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5870 u127 127),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3491,(R (R Z7356 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4892,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),(R Z5505 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2713 116),(R Z6260 u31 31),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3729,(R (R Z7747 u28 28) u92 92),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4205,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),(R (R Z5039 u14 14) u48 48),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z6598 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4624 u45 45) u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,(R Z5288 u45 45),Z1177,Z1177⟩,⟨Z2233,(R Z5800 u48 48),Z2233,Z2233⟩,⟨Z3323,(R (R Z6996 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z515,(R Z4817 u93 93),Z515,Z515⟩,⟨(R Z1365 u28 28),(R Z5407 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2544 121),(R Z5996 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3531,(R Z7508 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),(R Z4940 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u126 Z2800 126),(R Z6340 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3787,(R Z7777 u31 31),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4311 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R (R Z5197 u38 38) u102 102),Z1056,Z1056⟩,⟨(R u71 Z2023 71),Z5698,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),Z6664,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4684,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,(R Z5309 u127 127),Z1212,Z1212⟩,⟨(R u42 Z2258 42),(R Z5828 u45 45),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3357,(R Z7124 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z547,Z4840,Z547,Z547⟩,⟨(R u126 Z1541 126),Z5439,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2625,(R (R Z6062 u28 28) u92 92),Z2625,Z2625⟩,⟨Z3589,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z828 1),(R Z4960 u14 14),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1802,(R (R Z5569 u48 48) u93 93),Z1802,Z1802⟩,⟨Z2834,Z6418,Z2834,Z2834⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4006 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R Z4993 u14 14),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1839 u52 52),(R (R Z5602 u38 38) u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2878,(R Z6500 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4427 u38 38) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R Z5231 u93 93),Z1109,Z1109⟩,⟨(R u57 Z2097 57),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4749 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5345 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,Z5853,Z2429,Z2429⟩,⟨Z3441,(R (R Z7254 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨Z599,(R Z4875 u127 127),Z599,Z599⟩,⟨(R Z1654 u92 92),(R (R Z5481 u45 45) u48 48),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6212,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3661,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4100 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R Z5023 u14 14),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u45 45),Z5643,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2939 57),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4529 u38 38) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R (R Z5259 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,(R (R (R Z5746 u38 38) u102 102) u127 127),Z2189,Z2189⟩,⟨(R u126 Z3302 126),Z6920,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4796,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1320,(R (R Z5369 u38 38) u102 102),Z1320,Z1320⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),Z5962,(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3501,(R (R (R Z7413 u28 28) u80 80) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4897 u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5515 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6292,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3753,(R (R Z7753 u28 28) u92 92),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4224 u45 45),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5045 u14 14),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1995 7),Z5677,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6610,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4636 u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1191,(R Z5295 u48 48),Z1191,Z1191⟩,⟨(R Z2238 u108 108),Z5808,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3327,(R Z7003 u31 31),Z3327,Z3327⟩⟩,⟨⟨Z523,(R Z4824 u93 93),Z523,Z523⟩,⟨(R Z1388 u92 92),(R Z5418 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2551 121),Z6008,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,(R (R Z7526 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R Z779 u14 14),(R Z4947 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5539 u38 38) u93 93) u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2813 126),(R (R Z6362 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3805,(R Z7799 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4340 u45 45),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1073 u93 93),(R Z5207 u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2053 u38 38),Z5703,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3033 57),Z6680,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4711,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),(R (R Z5316 u38 38) u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2334,(R Z5833 u45 45),Z2334,Z2334⟩,⟨Z3375,(R (R Z7131 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z553,Z4847,Z553,Z553⟩,⟨(R u126 Z1546 126),Z5451,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2634 u52 52),(R Z6086 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3596,(R (R Z7601 u31 31) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z849 65),(R Z4964 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,(R Z5574 u93 93),Z1813,Z1813⟩,⟨Z2839,Z6432,Z2839,Z2839⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4033,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),(R (R Z5001 u14 14) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1848,(R (R Z5606 u38 38) u102 102),Z1848,Z1848⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6516,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4447,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1121,(R (R Z5236 u38 38) u102 102),Z1121,Z1121⟩,⟨(R u121 Z2126 121),(R (R (R Z5734 u38 38) u48 48) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),(R Z6849 u31 31),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,Z4772,Z440,Z440⟩,⟨(R u57 Z1254 57),Z5349,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2438,Z5858,Z2438,Z2438⟩,⟨Z3447,(R Z7274 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z632,(R Z4884 u48 48),Z632,Z632⟩,⟨Z1659,(R Z5490 u48 48),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6224,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3690,(R (R (R Z7734 u28 28) u31 31) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4116 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z5027 u14 14),Z943,Z943⟩,⟨(R Z1920 u102 102),(R (R Z5654 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6566 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4540 u38 38) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5264 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R (R Z5750 u38 38) u102 102),Z2207,Z2207⟩,⟨(R u126 Z3306 126),(R (R Z6961 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4802 u38 38) u102 102),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1337 u92 92),Z5384,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u57 Z2515 57),(R Z5972 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,(R (R (R Z7446 u28 28) u80 80) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z714 7),(R Z4902 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u42 Z1714 42),(R (R Z5520 u93 93) u127 127),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2757,(R (R (R Z6312 u28 28) u80 80) u92 92),Z2757,Z2757⟩,⟨Z3775,(R (R (R Z7759 u28 28) u92 92) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4244,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5050 u14 14) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2010 71),(R Z5685 u45 45),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6628,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4648 u45 45) u127 127),Z334,Z334⟩,⟨Z1202,Z5299,Z1202,Z1202⟩,⟨(R u42 Z2244 42),Z5812,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3335,(R (R Z7058 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z535,(R Z4830 u45 45),Z535,Z535⟩,⟨(R Z1392 u92 92),(R Z5428 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6016 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3564,(R (R Z7535 u31 31) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4951 u14 14) u127 127),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1782,(R Z5553 u93 93),Z1782,Z1782⟩,⟨Z2826,Z6380,Z2826,Z2826⟩,⟨Z3826,(R Z7823 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4357,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1077,Z5213,Z1077,Z1077⟩,⟨Z2064,(R (R (R Z5718 u38 38) u48 48) u102 102),Z2064,Z2064⟩,⟨(R u121 Z3048 121),(R (R Z6754 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4735 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,Z5324,Z1223,Z1223⟩,⟨(R Z2344 u110 110),(R Z5839 u48 48),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3382,(R Z7137 u31 31),Z3382,Z3382⟩⟩,⟨⟨Z564,(R (R (R Z4852 u38 38) u48 48) u102 102),Z564,Z564⟩,⟨(R Z1600 u93 93),(R (R (R Z5457 u38 38) u48 48) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2642 116),(R (R Z6130 u28 28) u92 92),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3616,(R (R Z7633 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨Z864,(R (R (R Z4971 u14 14) u45 45) u93 93),Z864,Z864⟩,⟨Z1817,(R Z5578 u93 93),Z1817,Z1817⟩,⟨Z2848,(R (R Z6454 u28 28) u92 92),Z2848,Z2848⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33246 ok33246)
