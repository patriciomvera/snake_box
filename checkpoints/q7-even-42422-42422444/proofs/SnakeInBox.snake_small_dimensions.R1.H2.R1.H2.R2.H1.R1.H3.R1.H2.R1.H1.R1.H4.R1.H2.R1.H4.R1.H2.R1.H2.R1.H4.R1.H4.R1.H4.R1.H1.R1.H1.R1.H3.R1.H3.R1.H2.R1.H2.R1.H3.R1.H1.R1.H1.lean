import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s20660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469687324) (lf 57349) (lf 57349)) (node (lf 11879620745) (lf 9150666053121420951658) (lf 11879620745) (lf 11879620745)) (node (lf 53332287348809) (lf 999913472794493008) (lf 53332287348809) (lf 53332287348809)) (lf 3408193)) (node (node (lf 95118293049477) (lf 8486403092794760036404) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 8191246156226359771144) (lf 16040452267) (lf 16040452267)) (lf 13208400242012121219142) (lf 3187075)) (node (node (lf 100615985504407) (lf 126456722931776) (lf 100615985504407) (lf 100615985504407)) (node (lf 12752224410) (lf 87966836064276) (lf 12752224410) (lf 12752224410)) (lf 1974385) (lf 1080973869248479239)) (node (node (lf 123705863954585) (lf 126459138850916) (lf 123705863954585) (lf 123705863954585)) (node (lf 1035941177416278150) (lf 936836689329520672) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3260681) (lf 900818891721736244))) (node (node (node (lf 1335435) (lf 7379508371979579588652) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 936823494652624904) (lf 11745468587) (lf 11745468587)) (lf 52232909938767) (lf 3178833)) (node (node (lf 81605370723245044590002182) (lf 1026919679543509044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 76971719688204) (lf 12953460881) (lf 12953460881)) (lf 2040037) (lf 94568200896523)) (node (node (lf 85232590831888008332066826) (lf 1026926276613275712) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956079) (lf 122052099637268) (lf 69823350956079) (lf 69823350956079)) (lf 974899) (lf 15704342539)) (node (node (lf 2617548835) (lf 125351037190230) (lf 2617548835) (lf 2617548835)) (node (lf 58829174300739) (lf 936849888703545382) (lf 58829174300739) (lf 58829174300739)) (lf 3293461) (lf 109961364029512))) (node (node (node (lf 188423) (lf 11543461932) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 693629115311538184) (lf 97318390292621) (lf 97318390292621)) (lf 6510338129) (lf 3391845)) (node (node (lf 1140957193) (lf 12214550582) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 828753600296828940) (lf 65424633159703) (lf 65424633159703)) (lf 130857723322538) (lf 900814488306286599)) (node (node (lf 103364831715468) (lf 1035937872303833160) (lf 103364831715468) (lf 103364831715468)) (node (lf 1441187619047604256) (lf 999900282413105174) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 206716307161176) (lf 9329164374)) (node (node (lf 15369281699) (lf 136347898544214) (lf 15369281699) (lf 15369281699)) (node (lf 7449862223) (lf 7305766433879904206896) (lf 7449862223) (lf 7449862223)) (lf 3309861) (lf 10201284694))) (node (node (node (lf 7379382255801213173892) (lf 8855464070661142249516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 792708307113869320) (lf 1433647) (lf 1433647)) (lf 1153045214564843680) (lf 3441009)) (node (node (lf 14026940553) (lf 1080963973643976758) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 891789697939456012) (lf 16711622839) (lf 16711622839)) (lf 69826572574767) (lf 98964502642699)) (node (node (lf 10671579287) (lf 16107044950) (lf 10671579287) (lf 10671579287)) (node (lf 1876169) (lf 7453250302382673575962) (lf 1876169) (lf 1876169)) (lf 17248952545) (lf 128651317035019)) (node (node (lf 10847144907794593103878) (lf 8486529217773582450784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085573321) (lf 114361558040656) (lf 123709085573321) (lf 123709085573321)) (lf 3178801) (lf 126454038773862)))) (node (node (node (node (lf 548869) (lf 126454307012636) (lf 548869) (lf 548869)) (node (lf 1351817) (lf 5534653800828964536328) (lf 1351817) (lf 1351817)) (lf 1549291054346977352) (lf 3547567)) (node (node (lf 774704907479523466) (lf 12080332852) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416605713) (lf 675616911396077580) (lf 35737416605713) (lf 35737416605713)) (lf 15503777959) (lf 3383707)) (node (node (lf 819742003801809030) (lf 12885934144) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1548469) (lf 936839987327189012) (lf 1548469) (lf 1548469)) (lf 1657386792661942320) (lf 737287)) (node (node (lf 123705863938201) (lf 15301853284) (lf 123705863938201) (lf 123705863938201)) (node (lf 44535120453641) (lf 101166076330020) (lf 44535120453641) (lf 44535120453641)) (lf 3195149) (lf 1080962876816883764))) (node (node (node (lf 1409359877) (lf 7379517379178834346028) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 5682272789415183171592) (lf 15772016811) (lf 15772016811)) (lf 69825364451359) (lf 3359063)) (node (node (lf 1433745) (lf 8265006136212335362102) (lf 1433745) (lf 1433745)) (node (lf 3557187619) (lf 7453160222693544607756) (lf 3557187619) (lf 3557187619)) (lf 2040009) (lf 1245319)) (node (node (lf 18143888236565) (lf 13422510152) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070564040734) (lf 720658409657204758) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 8121147495) (lf 16107266160)) (node (node (lf 11476983971) (lf 136347495645270) (lf 11476983971) (lf 11476983971)) (node (lf 128656686538890) (lf 7674737338654227218470) (lf 128656686538890) (lf 128656686538890)) (lf 3277079) (lf 1053952274168889416))) (node (node (node (lf 1237127) (lf 136350985551916) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 7453223270889304653832) (lf 103915460059277) (lf 103915460059277)) (lf 53332689952801) (lf 3359079)) (node (node (lf 2214731785) (lf 128655075131446) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 7453250294686092181516) (lf 101717107859607) (lf 101717107859607)) (lf 16175177963) (lf 94564040146951)) (node (node (lf 4228128799) (lf 1008916276150272072) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 7674737329858134196246) (lf 106115557171361) (lf 106115557171361)) (lf 2105581) (lf 1026943867054456839)) (node (node (lf 11611185285) (lf 1080987063388209242) (lf 11611185285) (lf 11611185285)) (node (lf 16040730831) (lf 936845485422542896) (lf 16040730831) (lf 16040730831)) (lf 3260711) (lf 131951596798038))) (node (node (node (lf 614411) (lf 100067638165556) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 936849886690279432) (lf 7449485359) (lf 7449485359)) (lf 7181492323) (lf 3359091)) (node (node (lf 7674638256168252833928) (lf 1026920779055136822) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 8191264172823892541452) (lf 12416622745) (lf 12416622745)) (lf 69826438291503) (lf 100064014286859)) (node (node (lf 14966579351) (lf 15301640282) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 747685504979615776) (lf 1630279) (lf 1630279)) (lf 3162371) (lf 85772108218396)) (node (node (lf 12282290339) (lf 1035951068054077536) (lf 12282290339) (lf 12282290339)) (node (lf 1080987069898670280) (lf 130854232637528) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3309873) (lf 774704903586414620)))) (node (node (node (node (lf 548875) (lf 10470015004) (lf 548875) (lf 548875)) (node (lf 1515657) (lf 7453115184498247565320) (lf 1515657) (lf 1515657)) (lf 1558297154224209946) (lf 3227975)) (node (node (lf 385041) (lf 131953475846196) (lf 385041) (lf 385041)) (node (lf 11216124826914795126800) (lf 747674506507747340) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16711999717) (lf 3539327)) (node (node (lf 101715094462601) (lf 1008911876090445888) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 936845484885409812) (lf 12953559213) (lf 12953559213)) (lf 16175194321) (lf 15033171979)) (node (node (lf 123708011454617) (lf 15436071014) (lf 123708011454617) (lf 123708011454617)) (node (lf 14027399367) (lf 936838888352776228) (lf 14027399367) (lf 14027399367)) (lf 3162383) (lf 12886147136))) (node (node (node (lf 2483200005) (lf 105564659515436) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 828744803935240200) (lf 26941055131685) (lf 26941055131685)) (lf 15034212558) (lf 3359067)) (node (node (lf 1302663) (lf 900819986804178998) (lf 1302663) (lf 1302663)) (node (lf 169328347742228) (lf 7453178237092054122508) (lf 169328347742228) (lf 169328347742228)) (lf 61030076604459) (lf 131951596797963)) (node (node (lf 18143888187405) (lf 128656283091016) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691372703) (lf 7305658333195195957270) (lf 106115691372703) (lf 106115691372703)) (lf 8523800663) (lf 1138814)) (node (node (lf 55528894275619) (lf 1053965465221333078) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465223) (lf 999890383050309670) (lf 5436465223) (lf 5436465223)) (lf 3195163) (lf 1245274))) (node (node (node (lf 1188959098322862084) (lf 94566456410156) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915460010125) (lf 7305658325498614562824) (lf 103915460010125) (lf 103915460010125)) (lf 12986944728738332016672) (lf 3359083)) (node (node (lf 5436088337) (lf 100061598629942) (lf 5436088337) (lf 5436088337)) (node (lf 101167352037526) (lf 792710506137124876) (lf 101167352037526) (lf 101167352037526)) (lf 16175177901) (lf 1080958476085461003)) (node (node (lf 6375596059) (lf 8855491107652069310536) (lf 6375596059) (lf 6375596059)) (node (lf 7121298999747529801888) (lf 909809594007109654) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69826438225983) (lf 123153758814219)) (node (node (lf 125906229502117) (lf 1080989262411497562) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966972615) (lf 104465953390654) (lf 14966972615) (lf 14966972615)) (lf 3195179) (lf 1035951069798908000))) (node (node (node (lf 1663115) (lf 864790090273521716) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 7305766411889671651336) (lf 4228243495) (lf 4228243495)) (lf 195719848542244) (lf 3252619)) (node (node (lf 10182836931262867980292) (lf 8265042170506912530496) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711688377) (lf 1071933684510818316) (lf 16711688377) (lf 16711688377)) (lf 131407411994831) (lf 105562445135936)) (node (node (lf 10625612834976808796176) (lf 16643981402) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 7305703374689027883040) (lf 56630687899719) (lf 56630687899719)) (lf 3318163) (lf 1080949682677350428)) (node (node (lf 12416508069) (lf 8855473108646722584676) (lf 12416508069) (lf 12416508069)) (node (lf 8855446076609906933904) (lf 936853182003937342) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3473717) (lf 105563585773596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855464061865049227292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994466657705893576714) (lf 693629111150739464) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1826911) (lf 3457353)) (node (node (lf 647179) (lf 98964502921268) (lf 647179) (lf 647179)) (node (lf 12953460909) (lf 855760899175251980) (lf 12953460909) (lf 12953460909)) (lf 1892553) (lf 1138695)) (node (node (lf 101165338640520) (lf 1080969471202115648) (lf 101165338640520) (lf 101165338640520)) (node (lf 12684992669) (lf 936857579513495572) (lf 12684992669) (lf 12684992669)) (lf 17248952529) (lf 15301640203)) (node (node (lf 8265006124671624773776) (lf 136355548954736) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1712329) (lf 8191147093527231856678) (lf 1712329) (lf 1712329)) (lf 3293455) (lf 1035933477612863552))) (node (node (node (lf 1155205) (lf 900814489514475564) (lf 1155205) (lf 1155205)) (node (lf 1351106279510458404) (lf 675614716802023432) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 123160269275294) (lf 3490145)) (node (node (lf 1695903) (lf 8633977046484216512566) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 7305631306099873546252) (lf 1499191) (lf 1499191)) (lf 1630361895557480490) (lf 10469212167)) (node (node (lf 87971467575436) (lf 1008916274136924232) (lf 87971467575436) (lf 87971467575436)) (node (lf 1581121) (lf 8191147084731138834454) (lf 1581121) (lf 1581121)) (lf 7986667575) (lf 126452897726550)) (node (node (lf 10773132750418740527108) (lf 1080989262411497558) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989323) (lf 101166478983210) (lf 6375989323) (lf 6375989323)) (lf 3211553) (lf 15704719466))) (node (node (node (lf 1188989885118226438) (lf 1053936877918961708) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8707655931444491223180) (lf 7453250292487068925960) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 141302345375905) (lf 3285391)) (node (node (lf 11879456909) (lf 1008906378532306998) (lf 11879456909) (lf 11879456909)) (node (lf 12953526455) (lf 7305766414088694906892) (lf 12953526455) (lf 12953526455)) (lf 62129856929895) (lf 12080021515)) (node (node (lf 10805829787) (lf 15033172054) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933327044768) (lf 7305631313796454940698) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1720444884026638398) (lf 1080989262411497483)) (node (node (lf 1368103) (lf 126452293746778) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 108863999901766) (lf 62128917192777) (lf 62128917192777)) (lf 3391789) (lf 1053967667331678308))) (node (node (node (lf 9887652990688889487364) (lf 8855301945472603127860) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 8781505937789120135176) (lf 12819243183) (lf 12819243183)) (lf 1876133) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 12885606464) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819341467) (lf 936833390257324052) (lf 12819341467) (lf 12819341467)) (lf 8855513644349823500462) (lf 109960223178824)) (node (node (lf 10625756967207516225552) (lf 128657893703776) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 101165807894560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3383707) (lf 11543969836)) (node (node (lf 1450151) (lf 9150639029324633423974) (lf 1450151) (lf 1450151)) (node (lf 48934106488855) (lf 999907975236354118) (lf 48934106488855) (lf 48934106488855)) (lf 3522871) (lf 8412616103305648078876))))) (node (node (node (node (node (lf 90117) (lf 10469720092) (lf 90117) (lf 90117)) (node (lf 1450149) (lf 1117021358905032810) (lf 1450149) (lf 1450149)) (node (lf 66526963769431) (lf 1071971067906162768) (lf 66526963769431) (lf 66526963769431)) (lf 3440961)) (node (node (lf 6346382602072256233604) (lf 8855337974269622157364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 936823495189987336) (lf 16040452263) (lf 16040452263)) (lf 13208400242012121219110) (lf 3219847)) (node (node (lf 819742003801809030) (lf 128655746220096) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 104466222497946) (lf 936838887815544852) (lf 104466222497946) (lf 104466222497946)) (lf 62129856716849) (lf 1080973870792310856)) (node (node (lf 123708011454623) (lf 128658162139236) (lf 123708011454623) (lf 123708011454623)) (node (lf 126457663250566) (lf 828753601907441700) (lf 126457663250566) (lf 126457663250566)) (lf 3293449) (lf 12080840756))) (node (node (node (lf 89069703970948) (lf 98967589650476) (lf 89069703970948) (lf 89069703970948)) (node (lf 11611234467) (lf 74772696432648) (lf 11611234467) (lf 11611234467)) (lf 69825364451415) (lf 3211601)) (node (node (lf 1187979) (lf 7379562420672666271798) (lf 1187979) (lf 1187979)) (node (lf 16174817457) (lf 999876089398591500) (lf 16174817457) (lf 16174817457)) (lf 1876169) (lf 100065759780918)) (node (node (lf 10671595675) (lf 8634112159970596012096) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956063) (lf 7305604289999667413014) (lf 69823350956063) (lf 69823350956063)) (lf 811059) (lf 15704612970)) (node (node (lf 2885984291) (lf 126450683035734) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500754599946) (lf 101166210547750) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3162391) (lf 1008916277895102536))) (node (node (node (lf 319495) (lf 123156845821996) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 828750301493461000) (lf 130304007577771) (lf 130304007577771)) (lf 6510338081) (lf 3424613)) (node (node (lf 2214731789) (lf 123157516910646) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 7305658327697637818380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1071986469458493610) (lf 11543830572)) (node (node (lf 1302559) (lf 1053952271081750600) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 7305766419586253045782) (lf 175926222913568) (lf 175926222913568)) (lf 25233924184) (lf 125353654517850)) (node (node (lf 125905692565667) (lf 1026943867054456922) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 7674737344151785357360) (lf 14027448523) (lf 14027448523)) (lf 3162407) (lf 123155503644758))) (node (node (node (lf 106507) (lf 1026915281496997932) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 8781442887394336833544) (lf 3288719403) (lf 3288719403)) (lf 140752589553824) (lf 3457393)) (node (node (lf 11879587985) (lf 8486511180285328752694) (lf 11879587985) (lf 11879587985)) (node (lf 136901614297241) (lf 8191246158425383026700) (lf 136901614297241) (lf 136901614297241)) (lf 69826438324327) (lf 12214255627)) (node (node (lf 12819095707) (lf 16643981398) (lf 12819095707) (lf 12819095707)) (node (lf 1646725) (lf 738678305724858400) (lf 1646725) (lf 1646725)) (lf 17248952513) (lf 819740904289386524)) (node (node (lf 10847144912193109417990) (lf 8634103170363527299168) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 132506252353743) (lf 999913478834339920) (lf 132506252353743) (lf 132506252353743)) (lf 3211569) (lf 1117021360649863274)))) (node (node (node (node (lf 548871) (lf 128653330300956) (lf 548871) (lf 548871)) (node (lf 12416589961) (lf 5682227753418909384712) (lf 12416589961) (lf 12416589961)) (lf 6376087627) (lf 3457347)) (node (node (lf 139275) (lf 123157382692916) (lf 139275) (lf 139275)) (node (lf 62126769446957) (lf 693631310173995020) (lf 62126769446957) (lf 62126769446957)) (lf 131407143297191) (lf 3408255)) (node (node (lf 100066162565254) (lf 105559156768832) (lf 100066162565254) (lf 100066162565254)) (node (lf 1548461) (lf 91265370996756) (lf 1548461) (lf 1548461)) (lf 202317723467824) (lf 737291)) (node (node (lf 123705863938193) (lf 128658296356966) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964745) (lf 999900283352629284) (lf 48933166964745) (lf 48933166964745)) (lf 3244301) (lf 98966248079412))) (node (node (node (lf 2483101701) (lf 819749695953223724) (lf 2483101701) (lf 2483101701)) (node (lf 15771984035) (lf 5903633718300100444168) (lf 15771984035) (lf 15771984035)) (lf 69825364418639) (lf 3178841)) (node (node (lf 1695889) (lf 8412580088802280210486) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 675616915825278988) (lf 1482805) (lf 1482805)) (lf 1117024664420122824) (lf 1245195)) (node (node (lf 18143888236557) (lf 123158724870216) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 7305649325995941199894) (lf 12953575607) (lf 12953575607)) (lf 8121147479) (lf 16644104312)) (node (node (lf 93469629776035) (lf 8456454230) (lf 93469629776035) (lf 93469629776035)) (node (lf 15705137290) (lf 891803991590617126) (lf 15705137290) (lf 15705137290)) (lf 3293463) (lf 1080973871933161544))) (node (node (node (lf 1368199) (lf 11543756844) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 738665111585325064) (lf 130303739125901) (lf 130303739125901)) (lf 6510288929) (lf 3408231)) (node (node (lf 3288473609) (lf 131953610063926) (lf 3288473609) (lf 3288473609)) (node (lf 855785096552431766) (lf 828759097855049740) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906726117) (lf 1008900880973791243)) (node (node (lf 6375612447) (lf 8634112164368642523208) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 891795195497594902) (lf 106115557105825) (lf 106115557105825)) (lf 2105533) (lf 1035951068658057312)) (node (node (lf 15369347237) (lf 1117015860944044122) (lf 15369347237) (lf 15369347237)) (node (lf 13893198023) (lf 999895880608448560) (lf 13893198023) (lf 13893198023)) (lf 3309863) (lf 10201579606))) (node (node (node (lf 1155211) (lf 819754094268170292) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 101164197281800) (lf 3154468903) (lf 3154468903)) (lf 7181459523) (lf 3391859)) (node (node (lf 1543675923) (lf 1035927978309894198) (lf 1543675923) (lf 1543675923)) (node (lf 16711622837) (lf 8781559983183671934988) (lf 16711622837) (lf 16711622837)) (lf 110620845065368920025317422) (lf 12885426187)) (node (node (lf 14966841503) (lf 15435874394) (lf 14966841503) (lf 14966841503)) (node (lf 47833655337027) (lf 7305676353091263610912) (lf 47833655337027) (lf 47833655337027)) (lf 3187075) (lf 1026906487148806172)) (node (node (lf 15503646887) (lf 8855491120846208843872) (lf 15503646887) (lf 15503646887)) (node (lf 1008921229322158224) (lf 7674737351848366751806) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3375413) (lf 7379508363183486566428)))) (node (node (node (node (lf 286739) (lf 1035913683047989276) (lf 286739) (lf 286739)) (node (lf 828759099600830600) (lf 7674476113383164837896) (lf 828759099600830600) (lf 828759099600830600)) (lf 794715) (lf 3260743)) (node (node (lf 647185) (lf 136351522422836) (lf 647185) (lf 647185)) (node (lf 11879702701) (lf 765688905285664780) (lf 11879702701) (lf 11879702701)) (lf 1892581) (lf 10201653259)) (node (node (lf 828750302635278472) (lf 1026926274868363328) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559197) (lf 96762929217556) (lf 12953559197) (lf 12953559197)) (lf 132507191877809) (lf 15033524320)) (node (node (lf 7084274890716363292816) (lf 131957099724906) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1646791) (lf 999889283538681892) (lf 1646791) (lf 1646791)) (lf 3211535) (lf 105563317518400))) (node (node (node (lf 9463472261) (lf 864785692495446060) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 7305586267904576503816) (lf 26941055131661) (lf 26941055131661)) (lf 123160269275294) (lf 3211615)) (node (node (lf 1433735) (lf 8265042165009354391606) (lf 1433735) (lf 1433735)) (node (lf 103366442524836) (lf 7674539165976971395084) (lf 103366442524836) (lf 103366442524836)) (lf 1630363545429098570) (lf 136349643497592)) (node (node (lf 2214830101) (lf 131954818023496) (lf 2214830101) (lf 2214830101)) (node (lf 12819292335) (lf 747680007421476886) (lf 12819292335) (lf 12819292335)) (lf 8523800631) (lf 9060434006)) (node (node (lf 29140078338053) (lf 1080987063388209238) (lf 29140078338053) (lf 29140078338053)) (node (lf 6376005711) (lf 7305703380186586021930) (lf 6376005711) (lf 6376005711)) (lf 3244315) (lf 15033630816))) (node (node (node (lf 9740205138888510980100) (lf 1008900880974168108) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 7453232278088559411208) (lf 130303739076749) (lf 130303739076749)) (lf 141302345490641) (lf 3391851)) (node (node (lf 5436219409) (lf 1026920777310191670) (lf 5436219409) (lf 5436219409)) (node (lf 104465886920854) (lf 891813890684928012) (lf 104465886920854) (lf 104465886920854)) (lf 15906676909) (lf 94566456066059)) (node (node (lf 4228112407) (lf 1053952272424058952) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595545776) (lf 936831191771381782) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1720444884563640414) (lf 1053967664244621323)) (node (node (lf 125905692565637) (lf 125352782102618) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714439) (lf 999903583229689918) (lf 16040714439) (lf 16040714439)) (lf 3244331) (lf 1053965468308422752))) (node (node (node (lf 1155085) (lf 864790090541957172) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 7453340364479616499720) (lf 7449468967) (lf 7449468967)) (lf 195719848542244) (lf 3375481)) (node (node (lf 1243008891726479364) (lf 8486403099391829803072) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136902151184537) (lf 891795194289242132) (lf 136902151184537) (lf 136902151184537)) (lf 131407411994799) (lf 1026926274868150279)) (node (node (lf 10625756950164884652048) (lf 1032282) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98530627489893313900199942) (lf 792721501253402656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3449251) (lf 85772108546076)) (node (node (lf 1368229) (lf 1035953267077333092) (lf 1368229) (lf 1368229)) (node (lf 1080987069898621072) (lf 999903577189843006) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3522869) (lf 8412580074508629049372)))) (node (node (node (node (lf 1106053) (lf 1026906485403975708) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 720650709317615624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53332690034775) (lf 3162443)) (node (node (lf 385055) (lf 1035926877187555380) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 891789696731086860) (lf 11879686289) (lf 11879686289)) (lf 16712081637) (lf 9060401163)) (node (node (lf 828750302635278472) (lf 8412724209487914467392) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564735) (lf 108857557303316) (lf 1564735) (lf 1564735)) (lf 16174948529) (lf 15301959780)) (node (node (lf 8265006124671624741008) (lf 16107159664) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14027399305) (lf 855785095410728998) (lf 14027399305) (lf 14027399305)) (lf 3178773) (lf 1053947876122378304))) (node (node (node (lf 1351813) (lf 8265042159511796252716) (lf 1351813) (lf 1351813)) (node (lf 1351106279510458380) (lf 8191029983444245594120) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14966964382) (lf 3514795)) (node (node (lf 1695919) (lf 8855337975369133785142) (lf 1695919) (lf 1695919)) (node (lf 34638307680279) (lf 7453205258689818394636) (lf 34638307680279) (lf 34638307680279)) (lf 130307900137643) (lf 10469212171)) (node (node (lf 103364831715482) (lf 1053952271081717832) (lf 103364831715482) (lf 103364831715482)) (node (lf 35738356162593) (lf 891813891356016662) (lf 35738356162593) (lf 35738356162593)) (lf 2039929) (lf 131950455947350)) (node (node (lf 10773348923200854310916) (lf 125352782102614) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449731147) (lf 891813893100847152) (lf 7449731147) (lf 7449731147)) (lf 3244321) (lf 16107372656))) (node (node (node (lf 110511187435657) (lf 1080958476085837868) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488486540) (lf 7010555456314998652936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 140752589668560) (lf 3342703)) (node (node (lf 14026940557) (lf 1026920777310224438) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719513) (lf 7453340366678639755276) (lf 106115288719513) (lf 106115288719513)) (lf 69826572574827) (lf 98965106901044)) (node (node (lf 10805829783) (lf 15301640278) (lf 10805829783) (lf 10805829783)) (node (lf 9445602263833815416992) (lf 7674566195271317061658) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 17249018097) (lf 125353386295396)) (node (node (lf 30239724199971) (lf 1080992560946430042) (lf 30239724199971) (lf 30239724199971)) (node (lf 12396644407632502259728) (lf 999907981276201030) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3440941) (lf 1080989265095950436))) (node (node (node (lf 9887652997286160605194) (lf 109963242962996) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16040468655) (lf 7453376393276635529224) (lf 16040468655) (lf 16040468655)) (lf 1892455) (lf 3473785)) (node (node (lf 10256777031044682629126) (lf 12885639232) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12684976283) (lf 84668301131796) (lf 12684976283) (lf 12684976283)) (lf 1080995317913600174) (lf 109957203165195)) (node (node (lf 10625756967207516209168) (lf 131956428636256) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 113263121064070) (lf 999900283084193824) (lf 113263121064070) (lf 113263121064070)) (lf 3178761) (lf 94568201240620)) (node (node (lf 1515687) (lf 1053968765098475622) (lf 1515687) (lf 1515687)) (node (lf 52232641372183) (lf 1071965570348023878) (lf 52232641372183) (lf 52232641372183)) (lf 3277119) (lf 8633977032190565351452))))) (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (node (lf 12416491657) (lf 1117024657439916144) (lf 12416491657) (lf 12416491657)) (lf 66526426882121) (lf 3473729)) (node (node (lf 702640716170477700) (lf 900818889976905780) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040583343) (lf 8191291192222633558024) (lf 16040583343) (lf 16040583343)) (lf 16040911047) (lf 3416479)) (node (node (lf 86871620378758) (lf 131954281152576) (lf 86871620378758) (lf 86871620378758)) (node (lf 12617859226) (lf 101166210138132) (lf 12617859226) (lf 12617859226)) (lf 202317723713616) (lf 1080973869248479243)) (node (node (lf 88521223381137) (lf 131956697071716) (lf 88521223381137) (lf 88521223381137)) (node (lf 1646665) (lf 891813892295540772) (lf 1646665) (lf 1646665)) (lf 3326217) (lf 98966247751732))) (node (node (node (lf 1089541) (lf 810742496966901804) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 999873890375335944) (lf 129204227498147) (lf 129204227498147)) (lf 52232909938719) (lf 3244369)) (node (node (lf 1187975) (lf 105565330604086) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 1071933684510261260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 2040049) (lf 100065759117323)) (node (node (lf 86871888846986) (lf 8855491103254022799424) (lf 86871888846986) (lf 86871888846986)) (node (lf 11732417495893667069982) (lf 693636811892932630) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 203417570787378) (lf 16107233392)) (node (node (lf 2886000675) (lf 128649974726742) (lf 2886000675) (lf 2886000675)) (node (lf 12175328513094792527882) (lf 999900283486847014) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3211543) (lf 1026930676404617288))) (node (node (node (lf 581639) (lf 125355869110316) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 720650713075810312) (lf 95119232770189) (lf 95119232770189)) (lf 53332690018385) (lf 3457381)) (node (node (lf 3288473613) (lf 125356540198966) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 747674509863337996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 129758144315562) (lf 11543085067)) (node (node (lf 2214846491) (lf 1080973869248626760) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 855766398478565398) (lf 106115691389105) (lf 106115691389105)) (lf 17249018041) (lf 128651921014874)) (node (node (lf 125906229436579) (lf 1035951066443415642) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027448519) (lf 891809489148756016) (lf 14027448519) (lf 14027448519)) (lf 3211559) (lf 125354526933078))) (node (node (node (lf 221195) (lf 8634112148975479734316) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 891813890416492552) (lf 3288719399) (lf 3288719399)) (lf 6913040483) (lf 3482023)) (node (node (lf 14027071633) (lf 8855446061760190873654) (lf 14027071633) (lf 14027071633)) (node (lf 12953526453) (lf 7674755338759085572108) (lf 12953526453) (lf 12953526453)) (lf 61030076833839) (lf 100064618561590)) (node (node (lf 14966579355) (lf 1032278) (lf 14966579355) (lf 14966579355)) (node (lf 1876101) (lf 828753601639006240) (lf 1876101) (lf 1876101)) (lf 17248821441) (lf 864776900563173404)) (node (node (lf 88859811120685952352403462) (lf 8855464099248444571744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132506252353737) (lf 1071971072872398928) (lf 132506252353737) (lf 132506252353737)) (lf 3244337) (lf 7379472334386467536924)))) (node (node (node (node (lf 155659) (lf 131951865233436) (lf 155659) (lf 155659)) (node (lf 1515697) (lf 5903588682303826657288) (lf 1515697) (lf 1515697)) (lf 6107521051) (lf 3162439)) (node (node (lf 139271) (lf 125356405981236) (lf 139271) (lf 139271)) (node (lf 62126769446929) (lf 720652908340871180) (lf 62126769446929) (lf 62126769446929)) (lf 130857387475110) (lf 3441023)) (node (node (lf 88520954929289) (lf 1026926274868330560) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548445) (lf 909820588183601172) (lf 1548445) (lf 1548445)) (lf 16175194349) (lf 1138778)) (node (node (lf 123708011454621) (lf 131956831289446) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852041) (lf 7674737337554715590692) (lf 48933703852041) (lf 48933703852041)) (lf 3293453) (lf 12215058486))) (node (node (node (lf 1409392645) (lf 819749696221659180) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 6051207670890045292552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 105784551419033653416149022) (lf 3277145)) (node (node (lf 1433739) (lf 8855301946572114755638) (lf 1433739) (lf 1433739)) (node (lf 169328347856932) (lf 8191029985643268849676) (lf 169328347856932) (lf 169328347856932)) (lf 1925227) (lf 10201653334)) (node (node (lf 2214830107) (lf 125357748158536) (lf 2214830107) (lf 2214830107)) (node (lf 12953575599) (lf 8191093041535610290198) (lf 12953575599) (lf 12953575599)) (lf 8121147447) (lf 16643981323)) (node (node (lf 1351717) (lf 1026943867054456918) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 8191246172719034187814) (lf 1695823) (lf 1695823)) (lf 3326231) (lf 109961364357192))) (node (node (node (lf 1630343) (lf 94564040491052) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 8191093033839028895752) (lf 97318390243469) (lf 97318390243469)) (lf 6510223393) (lf 3424615)) (node (node (lf 5435957257) (lf 136351656640566) (lf 5435957257) (lf 5435957257)) (node (lf 104465954168998) (lf 7305703363693911605260) (lf 104465954168998) (lf 104465954168998)) (lf 15906726061) (lf 1026915279751708683)) (node (node (lf 2080595991) (lf 8855473093253559795784) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 8191246163922941165590) (lf 106115288670369) (lf 106115288670369)) (lf 1941693) (lf 1080987063388209163)) (node (node (lf 12148056197) (lf 1035953265466703962) (lf 12148056197) (lf 12148056197)) (node (lf 14966972619) (lf 891817192172601406) (lf 14966972619) (lf 14966972619)) (lf 3326247) (lf 125354526933082))) (node (node (node (lf 1269899) (lf 7379562419573154644020) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 999900281473581064) (lf 4228243499) (lf 4228243499)) (lf 1876069) (lf 3424627)) (node (node (lf 1812111379) (lf 109964048269376) (lf 1812111379) (lf 1812111379)) (node (lf 136901614280857) (lf 936825694213242892) (lf 136901614280857) (lf 136901614280857)) (lf 132507192090831) (lf 12886040640)) (node (node (lf 1318945) (lf 15704342618) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 7453250305681208459296) (lf 47834058006599) (lf 47834058006599)) (lf 3195139) (lf 1035913686403563548)) (node (node (lf 8486322024707295297670) (lf 1080987064327864416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080978823360086160) (lf 891817185730150462) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3391797) (lf 98966515908636)))) (node (node (node (node (lf 548883) (lf 8486511165991677591580) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 630578720528236552) (lf 1400875) (lf 1400875)) (lf 745501) (lf 3293511)) (node (node (lf 253963) (lf 12080627764) (lf 253963) (lf 253963)) (node (lf 106114751783085) (lf 792710503452540940) (lf 106114751783085) (lf 106114751783085)) (lf 1974503) (lf 100064618266635)) (node (node (lf 87971199107208) (lf 1035933474257322048) (lf 87971199107208) (lf 87971199107208)) (node (lf 12685058221) (lf 108863999754260) (lf 12685058221) (lf 12685058221)) (lf 16175177937) (lf 15301640199)) (node (node (lf 8264866511433774596240) (lf 136355146301546) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13490512009) (lf 828755801064947750) (lf 13490512009) (lf 13490512009)) (lf 3244303) (lf 105563317551168))) (node (node (node (lf 1122437) (lf 8412580083304722071596) (lf 1122437) (lf 1122437)) (node (lf 24741897609229) (lf 7453160220494521352200) (lf 24741897609229) (lf 24741897609229)) (lf 15034212510) (lf 3318163)) (node (node (lf 1695879) (lf 8412616117599299239990) (lf 1695879) (lf 1695879)) (node (lf 12617973941) (lf 693631314334793740) (lf 12617973941) (lf 12617973941)) (lf 1630363545429098538) (lf 10201579531)) (node (node (lf 88521223397517) (lf 136352864600136) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292319) (lf 7305703369191469744150) (lf 12819292319) (lf 12819292319)) (lf 7986798679) (lf 123154362794070)) (node (node (lf 55528894341157) (lf 1117015860944044118) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 891813892698193962) (lf 7449747535) (lf 7449747535)) (lf 3277083) (lf 15302066276))) (node (node (node (lf 9740205138888510980100) (lf 1026915279752085548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 747672310840082440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 123710025113761) (lf 3441003)) (node (node (lf 9731940489) (lf 1080963973643943990) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719541) (lf 936849886958714892) (lf 106115288719541) (lf 106115288719541)) (lf 1080994218402152620) (lf 819754091852234763)) (node (node (lf 6375596055) (lf 1080973870188331080) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545760) (lf 999881586957287446) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1720444884563640382) (lf 1080989262411497479)) (node (node (lf 125906229436549) (lf 1053968763756265562) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040845519) (lf 909835988728627270) (lf 16040845519) (lf 16040845519)) (lf 3309867) (lf 123155503890528))) (node (node (node (lf 80999653353768227677749252) (lf 8412580087702768582708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 7674701293364533772296) (lf 7449600047) (lf 7449600047)) (lf 23891583012) (lf 3408249)) (node (node (lf 1237015) (lf 8633977051981774651456) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 82469277843476) (lf 16711622809) (lf 16711622809)) (lf 1080995317913796814) (lf 1116998269764829248)) (node (node (lf 10625756967207516225564) (lf 125359358771296) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98531217785703672605851654) (lf 891813892027105312) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3482023) (lf 819749700382408748)) (node (node (lf 12416589991) (lf 1080989263351119972) (lf 12416589991) (lf 12416589991)) (node (lf 52232775721031) (lf 936857580050448454) (lf 52232775721031) (lf 52232775721031)) (lf 3359031) (lf 8486367050803601473564)))) (node (node (node (node (lf 1138821) (lf 1035913684658733084) (lf 1138821) (lf 1138821)) (node (lf 10994736874783114616842) (lf 747672307484491784) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 69825498701915) (lf 3195211)) (node (node (lf 647199) (lf 1080962874132348980) (lf 647199) (lf 647199)) (node (lf 16174686381) (lf 909804095509004300) (lf 16174686381) (lf 16174686381)) (lf 1974501) (lf 85772108619804)) (node (node (lf 101165808427144) (lf 8486511185782886891584) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738356211743) (lf 999907975236206612) (lf 35738356211743) (lf 35738356211743)) (lf 141303419117745) (lf 15436144742)) (node (node (lf 8265006124671490523280) (lf 16644030584) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1646729) (lf 891813892429758502) (lf 1646729) (lf 1646729)) (lf 3195157) (lf 105563317846080))) (node (node (node (lf 1105927) (lf 8633977040986658373676) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 5903651732698609958920) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1843297) (lf 3539297)) (node (node (lf 7600842271574581133446) (lf 900819989488533558) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 7674566187574735667212) (lf 30239992635415) (lf 30239992635415)) (lf 131407411765419) (lf 85770967367708)) (node (node (lf 846764701413228684) (lf 1080973869248593992) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926223028272) (lf 936849887629803542) (lf 175926223028272) (lf 175926223028272)) (lf 206716307161176) (lf 136348502523990)) (node (node (lf 11611185315) (lf 126452293746774) (lf 11611185315) (lf 11611185315)) (node (lf 6375989319) (lf 936849889374634032) (lf 6375989319) (lf 6375989319)) (lf 3277089) (lf 16644243576))) (node (node (node (lf 13490069641) (lf 8486511174787770613804) (lf 13490069641) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 7305703361494888349704) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 123709957996704) (lf 3375473)) (node (node (lf 10805715081) (lf 1035927976699183158) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184567) (lf 7453376395475658784780) (lf 136902151184567) (lf 136902151184567)) (lf 69826572574823) (lf 98965375369268)) (node (node (lf 12819112095) (lf 15435874390) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 720660608680460314) (lf 5033746499) (lf 5033746499)) (lf 17249018081) (lf 125352782102539)) (node (node (lf 56628540203047) (lf 131949851967578) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396716465226540187664) (lf 1071965575314260038) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3457325) (lf 125354527146084))) (node (node (node (lf 9887652997285959254020) (lf 900818887560986676) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745452199) (lf 7674737322161552801800) (lf 11745452199) (lf 11745452199)) (lf 61029808365607) (lf 3506553)) (node (node (lf 10256777044239291965446) (lf 123158187999296) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819194011) (lf 891800691847462932) (lf 12819194011) (lf 12819194011)) (lf 1080995317645164718) (lf 1008916274136809479)) (node (node (lf 88521357631641) (lf 136354475212896) (lf 88521357631641) (lf 88521357631641)) (node (lf 1035941177416278150) (lf 1071957877122252832) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3211529) (lf 1035922482496585772)) (node (node (lf 1368201) (lf 9150666050922397696102) (lf 1368201) (lf 1368201)) (node (lf 12618104422856315822150) (lf 8781650087062056714310) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3309887) (lf 9150485866255372320796))))) (node (node (node (node (node (lf 286725) (lf 125354795368476) (lf 286725) (lf 286725)) (node (lf 1515685) (lf 630578715964833800) (lf 1515685) (lf 1515685)) (lf 66526963769417) (lf 3522881)) (node (node (lf 774698310208405636) (lf 12080300084) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 999873890375893000) (lf 1450033) (lf 1450033)) (lf 16040911015) (lf 3359103)) (node (node (lf 100065759912070) (lf 136352327729216) (lf 100065759912070) (lf 100065759912070)) (node (lf 1581245) (lf 891803990382395412) (lf 1581245) (lf 1581245)) (lf 202317723713584) (lf 704523)) (node (node (lf 106113677893785) (lf 136354743648356) (lf 106113677893785) (lf 106113677893785)) (node (lf 48933703852103) (lf 936849888569327652) (lf 48933703852103) (lf 48933703852103)) (lf 3178765) (lf 1035926880543096884))) (node (node (node (lf 872488965) (lf 8412526040109193527340) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 1071931485487005704) (lf 15772000427) (lf 15772000427)) (lf 69825364451407) (lf 3342673)) (node (node (lf 1302673) (lf 864791189785149494) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 7305586270103599759372) (lf 3691421747) (lf 3691421747)) (lf 1974473) (lf 109961364430920)) (node (node (lf 1286173) (lf 13422477384) (lf 1286173) (lf 1286173)) (node (lf 11732696719620923834398) (lf 7305631311597431685142) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 8523817079) (lf 16107044875)) (node (node (lf 11476967587) (lf 131948912263254) (lf 11476967587) (lf 11476967587)) (node (lf 13826089098) (lf 1071957877524906022) (lf 13826089098) (lf 13826089098)) (lf 3227927) (lf 1035937875659374664))) (node (node (node (lf 1122439) (lf 128654404042796) (lf 1122439) (lf 1122439)) (node (lf 130303739125925) (lf 7305649318299359805448) (lf 130303739125925) (lf 130303739125925)) (lf 53332690018337) (lf 3539301)) (node (node (lf 5435957261) (lf 126456051843126) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 7305676342096147333132) (lf 105015777091735) (lf 105015777091735)) (lf 130857655943338) (lf 11543863340)) (node (node (lf 2214846487) (lf 8634085142770878251080) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 8191210135125922136086) (lf 106115691389089) (lf 106115691389089)) (lf 17181909176) (lf 131950724382810)) (node (node (lf 12148121765) (lf 1053965465221333082) (lf 12148121765) (lf 12148121765)) (node (lf 14966989007) (lf 8191246178216592326704) (lf 14966989007) (lf 14966989007)) (lf 3227943) (lf 128653061865558))) (node (node (node (lf 352267) (lf 7379517383576880857140) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 909828288926007304) (lf 4228259887) (lf 4228259887)) (lf 7181475939) (lf 3539313)) (node (node (lf 14027202705) (lf 1008906380545622070) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184565) (lf 909804096448970764) (lf 136902151184565) (lf 136902151184565)) (lf 69826438291535) (lf 1080963973643681803)) (node (node (lf 12819095703) (lf 15033172058) (lf 12819095703) (lf 12819095703)) (node (lf 15302459524) (lf 7305658338692754096160) (lf 15302459524) (lf 15302459524)) (lf 1157561459784024256) (lf 900805697582202908)) (node (node (lf 11745419427) (lf 1026943868799320160) (lf 11745419427) (lf 11745419427)) (node (lf 132506252353681) (lf 122058139484248) (lf 132506252353681) (lf 132506252353681)) (lf 3260721) (lf 94568469331996)))) (node (node (node (node (lf 286731) (lf 136349911810076) (lf 286731) (lf 286731)) (node (lf 1450121) (lf 7305541231908302716936) (lf 1450121) (lf 1450121)) (lf 52232909840411) (lf 3211591)) (node (node (lf 253969) (lf 128654940913716) (lf 253969) (lf 253969)) (node (lf 11215908654132681342992) (lf 738667307118788620) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16175128805) (lf 3473791)) (node (node (lf 101715631349911) (lf 105561572687936) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953559221) (lf 891809487940616212) (lf 12953559221) (lf 12953559221)) (lf 17248952559) (lf 15033171975)) (node (node (lf 123705863905425) (lf 136354877866086) (lf 123705863905425) (lf 123705863905425)) (node (lf 1477229061658452038) (lf 891802892078989348) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 3326221) (lf 1026920780799967286))) (node (node (node (lf 2483134469) (lf 7379562415175108132908) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 6493929528659879837704) (lf 1417261) (lf 1417261)) (lf 105785658228184424395685918) (lf 3342681)) (node (node (lf 1695883) (lf 109963377180726) (lf 1695883) (lf 1695883)) (node (lf 169328347856916) (lf 7305604284502109274124) (lf 169328347856916) (lf 169328347856916)) (lf 61030076801067) (lf 126454038847590)) (node (node (lf 15944730714125) (lf 126457259802696) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575583) (lf 828753600967917590) (lf 12953575583) (lf 12953575583)) (lf 8523800679) (lf 1032203)) (node (node (lf 29140078338083) (lf 1035951066443415638) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436465227) (lf 936839987864404006) (lf 5436465227) (lf 5436465227)) (lf 3162395) (lf 1245270))) (node (node (node (lf 1122313) (lf 1026915279752052780) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 828753600028393480) (lf 130304007577741) (lf 130304007577741)) (lf 53332287299617) (lf 3457383)) (node (node (lf 3288604689) (lf 12214845494) (lf 3288604689) (lf 3288604689)) (node (lf 104465954168982) (lf 7453277316283856453644) (lf 104465954168982) (lf 104465954168982)) (lf 16175177957) (lf 1053936877918584843)) (node (node (lf 4228112411) (lf 1035937873914544200) (lf 4228112411) (lf 4228112411)) (node (lf 141300197630113) (lf 8781541974282720559126) (lf 141300197630113) (lf 141300197630113)) (lf 17181802684) (lf 1117015861950873696)) (node (node (lf 15369281669) (lf 1053967664244621402) (lf 15369281669) (lf 15369281669)) (node (lf 16040714443) (lf 936853188446388286) (lf 16040714443) (lf 16040714443)) (lf 3162411) (lf 1026943870544150624))) (node (node (node (lf 1400971) (lf 105565196386356) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1071957875511640072) (lf 7449468971) (lf 7449468971)) (lf 23891583074) (lf 3473779)) (node (node (lf 1812127763) (lf 900825484362317888) (lf 1812127763) (lf 1812127763)) (node (lf 12953526425) (lf 999876089399148556) (lf 12953526425) (lf 12953526425)) (lf 132507192090799) (lf 105562176667712)) (node (node (lf 53330676293661) (lf 16107044954) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 828759099197227040) (lf 56630151028807) (lf 56630151028807)) (lf 3227907) (lf 1053928084913078300)) (node (node (lf 11879637157) (lf 1117015861346893920) (lf 11879637157) (lf 11879637157)) (node (lf 1080987069898670224) (lf 8191246185913173721150) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3424565) (lf 100066027552796)))) (node (node (node (node (lf 548899) (lf 8634103132980131954716) (lf 548899) (lf 548899)) (node (lf 58826892337187) (lf 675614712372822024) (lf 58826892337187) (lf 58826892337187)) (lf 794653) (lf 3342663)) (node (node (lf 385035) (lf 1026919677798563892) (lf 385035) (lf 385035)) (node (lf 12953460911) (lf 101164465160204) (lf 12953460911) (lf 12953460911)) (lf 2040039) (lf 109960223064075)) (node (node (lf 101165808427158) (lf 1053947873035239488) (lf 101165808427158) (lf 101165808427158)) (node (lf 12685058205) (lf 12348751892) (lf 12685058205) (lf 12685058205)) (lf 132507057660081) (lf 15301927012)) (node (node (lf 8265006124671624773784) (lf 15704506474) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14027399367) (lf 828759099599880230) (lf 14027399367) (lf 14027399367)) (lf 3260687) (lf 1026926278358106176))) (node (node (node (lf 11074117765) (lf 109962706092076) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 7674521149379438624776) (lf 26941055082509) (lf 26941055082509)) (lf 123160269275294) (lf 3342687)) (node (node (lf 1433759) (lf 8486403093894271664182) (lf 1433759) (lf 1433759)) (node (lf 12617949348) (lf 828750301761896460) (lf 12617949348) (lf 12617949348)) (lf 1630363545428901930) (lf 900805696709787676)) (node (node (lf 103914654638221) (lf 13422805064) (lf 103914654638221) (lf 103914654638221)) (node (lf 864796144030826654) (lf 792716003695263766) (lf 864796144030826654) (lf 864796144030826654)) (lf 7986798647) (lf 125353386082390)) (node (node (lf 55528894275589) (lf 123153758814294) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 936849888971980842) (lf 5302214727) (lf 5302214727)) (lf 3178785) (lf 15436284006))) (node (node (node (lf 1188989884648439812) (lf 1035922479141044268) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709976289488486564) (lf 7305676339897124077576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141302345490593) (lf 3457387)) (node (node (lf 10805715085) (lf 100064014549046) (lf 10805715085) (lf 10805715085)) (node (lf 12416639157) (lf 101164465717260) (lf 12416639157) (lf 12416639157)) (lf 1957999) (lf 12080021511)) (node (node (lf 6375858207) (lf 737366) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595480224) (lf 1071939182068957206) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1720444884563509310) (lf 1080989263955099748)) (node (node (lf 8412526040113556504708) (lf 1080990361923141722) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712209) (lf 936857586492899398) (lf 1712209) (lf 1712209)) (lf 3375405) (lf 1035953268822163556))) (node (node (node (lf 9887580933094851559428) (lf 8486367063997741006900) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702699) (lf 855758701897170952) (lf 11879702699) (lf 11879702699)) (lf 1941733) (lf 3424633)) (node (node (lf 47832447049751) (lf 900825487046672448) (lf 47832447049751) (lf 47832447049751)) (node (lf 9150449853405433594008) (lf 891797393312530452) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1080995317913796782) (lf 13422878792)) (node (node (lf 87046201075363972919820304) (lf 126458870415456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768226848774) (lf 936849888300892192) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3547567) (lf 900814493675225132)) (node (node (lf 11879637129) (lf 8855491124144743727206) (lf 11879637129) (lf 11879637129)) (node (lf 52232775720983) (lf 8191291226307494019142) (lf 52232775720983) (lf 52232775720983)) (lf 3424567) (lf 109961632350236)))) (node (node (node (node (lf 1335429) (lf 1080949680932519964) (lf 1335429) (lf 1335429)) (node (lf 10994736874783047434250) (lf 891787497707831304) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 69825498701911) (lf 3244363)) (node (node (lf 647215) (lf 1008905281033994292) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 936825693675880460) (lf 106114751766673) (lf 106114751766673)) (lf 16711983305) (lf 94568201642028)) (node (node (lf 10404098780955983101962) (lf 8855446067257749012544) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956087) (lf 114355115524116) (lf 69823350956087) (lf 69823350956087)) (lf 974947) (lf 15435874315)) (node (node (lf 1335331) (lf 123151745499222) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 909828290939273254) (lf 1663051) (lf 1663051)) (lf 3227925) (lf 13423018056))) (node (node (node (lf 73735) (lf 900814491930394668) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 7305604282303086018568) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 6510338137) (lf 3375461)) (node (node (lf 1187857) (lf 12214517814) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 720652912099065868) (lf 34638307581975) (lf 34638307581975)) (lf 130857723322570) (lf 819749693805658123)) (node (node (lf 103364630364300) (lf 109959619199048) (lf 103364630364300) (lf 103364630364300)) (node (lf 175926223028256) (lf 101165136805910) (lf 175926223028256) (lf 175926223028256)) (lf 25233924214) (lf 8456421387)) (node (node (lf 12148056227) (lf 131949851967574) (lf 12148056227) (lf 12148056227)) (node (lf 7449731143) (lf 101166881636400) (lf 7449731143) (lf 7449731143)) (lf 3195173) (lf 1245310))) (node (node (node (lf 13490135177) (lf 1008900882987483180) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488437388) (lf 7453277314084833198088) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 140752589668512) (lf 3408241)) (node (node (lf 11879456905) (lf 1053942375477100598) (lf 11879456905) (lf 11879456905)) (node (lf 12416639129) (lf 7674737324360576057356) (lf 12416639129) (lf 12416639129)) (lf 69826572574799) (lf 1080962874132037643)) (node (node (lf 14966595743) (lf 15704342614) (lf 14966595743) (lf 14966595743)) (node (lf 1450212961049690179) (lf 828753601236353050) (lf 1450212961049690179) (lf 1450212961049690179)) (lf 17249018049) (lf 1080992560946429963)) (node (node (lf 10846928735012479320070) (lf 136347898544218) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 101553901350691461298454544) (lf 111063023157322) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3522861) (lf 1080990364607578214))) (node (node (node (lf 95118293082253) (lf 8265042163909842763828) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 891787498916200456) (lf 12819226795) (lf 12819226795)) (lf 61029808136231) (lf 3539321)) (node (node (lf 84023517546408279781031942) (lf 125357211287616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12752224426) (lf 936836688792256532) (lf 12752224426) (lf 12752224426)) (lf 1076488969238724782) (lf 1026930675263766600)) (node (node (lf 123705863954589) (lf 15033417824) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457260597382) (lf 7305766425083811184672) (lf 126457260597382) (lf 126457260597382)) (lf 3227913) (lf 819754098428919860)) (node (node (lf 12416589989) (lf 1117019159881777254) (lf 12416589989) (lf 12416589989)) (node (lf 12618104422856315822102) (lf 999910174259609674) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3350935) (lf 900805695837372444))))))
set_option maxRecDepth 524288 in
private def p20660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10407e40f9808203e21d1c069074501de031807680f7018c03d421f80ce087a10ec0670439193633c866c8c8719e4326463b8cf2190a2ecc6850bb1006633880188b3f19c42cf461b8d0232f22b4c6810ad11826340861a8c0f182430345f38c1217ca2efc6090bbd18e631d863886bf19941af464f8cca195a324c6650c9d186633286188c8b1994322456f8d1215ba31bc6890ca118d634486488bff17fc32d462f8bfe18da316c5ff0c5d189e2ff86268b8318d42e0460b8cb218b22dec6590b7915b6341856c8b7f1a0c2df45258cde14922b7c6690a490d7e305835e803315bc00c456d8ada00622b4c56900310c96064803f196d053e0a7826d06491876021861c98eb03bc0208c749937051464d4489878a1222620c06f188130b60728c2c874f01c41d343ab80e20eaa0f6c04b03d908b6037822c82130124084410b8092042a030c04700c1020e0358082811301ac04441078092041a082c04902090496036812486ff01341bf4381809a0e02603c04b180d339e1428ca6820701240ad810f020532de65b8050993701940768129023d167601480cb193615f4341859d01e5177611e85f10cca1772672c0cb1935321e024815b021a040a2fdc267019e0cec14745cf8b9e087a2e8cc870ba1109e23c83668843108465080ff084e16ac1ac83288843108c21085fb06510e0e02683828bfb03941f643598c6a17f21a8c3590a960d42671c41f109916be34085ae99c3018c0628237005e01d266fc0eb01f133760ad80bc983f00d460f4597846e031462d41e180860782050c5970141336e01980d518f5336602182bf18b9335e07383c50179335607383c7017931f663e807899a70a5c05e43dd8a060f72668c33b02e1168e2d186810b3603ca667c60d0af5333616f82cc8913012c1cb84890701332e28083ec99631204325c66b0c953206658817898bb3204050461d84d631722c8c6830c39015601f80a10b221a042bd8055000e317a641c0a1190603ea662c14f00ca33121d4c071079a0ea2664c3c70875331e15f85ca998b03bc15f8ca099830ebc01f835d1981330e01f8cc187120dd265fc03f01f530a62248c28997b16440504c5f98be07822fdc5fb014119ae342866b0a4932ee01f8cba80b300fc02c4cbb80560142645c0c904ca172a636c03f18ed172e01f8c8b0c6a172c0ef8013000e31b2645c03f0b0616ac6454c819902078a2fdc5970cb217ea65cc5a70b65175631a85d48c2f17fc30b4c7d98fa02822c9c593014130a605083df1852164265bcca302e132d601f80c100ea014c659c57f0b15086603382189963169c2dd458f8c4e17fc2c74caf8322118a656c6770c0532ae293853e98770e5c1f646778cf219da2ccc5990141173e2e78c3b051d314e62982ac995314c420f85568d0f1a243438c56994f0f2405e4c718436028463885d0994b1a042e745c78ce2171a651c5bb0aff19c42bf4c9b8086326a650c0410142320c07f4c9f98a614fa64ec5d1190e0a4264dc02900a1315662a853e8b131a0c2c445e18bc20a42043c06b010d3266607863e98c71494631863e992f1a0c2e84c819902171a64ac18d06b5021e06d8086991b010c6464c9380e20ea263ec5910d02161a2e1c033027d15c603883c3075115ae2e185cb0ad615c42bd861518f916562ca80a098fb31f402a4c9181420dd42ca86118ce21842647c3cd087532360d281e09917014400280f8991301d41478589190f1a0c2f14c8580e20f0c05e4c7f98fe02822d3c6710b4d320e2d38c818ce2165263fc597186a03e22f4c5710bd131f6004837498f701ac0434c798d02168a63bc0510cc70284331857a8b6b19642da408580d60212634cc690b8531d60a680f898e71a042e145b18d0616c2306c6810c1931c6341859298df16dc0b945a98b5219642e44c6d81f20144635c5a318d31a042bd4c678b723196341859c98c71a243344c618ae2172a329c6850ca5317e2e580a10ae2166262ec1a503bd316e14785e181421784331c6810b2115d62ba866298b3149c2bc855498270f4421d45f98a4e304a2bbc5770bf115e62bc868698af149c2ab4c55855e314e33a85ed8d0a17b22b9c6770ae6180c19e45798af219cc2a04c518a6a0dc41fe4c4f8abe0b742a34c4d8a4e1502625c5330aad0bb618682ec8beb1a242fa42ed85da0ad2623c309188d312634386890bd5311e17482b4988b0a9c157466d8cda1492318c6890c61310e0c684628bef15cc2fb82c48c531a2431445ef8cf217ba620c27d04590fce2a985050d0e1a2432e43e987d202ac1f94c3f8a660c7c1614c3d86020c1403781a704fe08b2159c2e5061e0aca61dc6810bc130e61858304986f0c442a7437b809a0dea61ac6590b5130ce05780b5004530c602683cb06f530be1ea80bc833b03740ad810d0329065e0ce80a7032d30b622a83c707e130ae1a580e3054930a63408620984f09ec27e4c2580e20f2c1d3445988b2153a60ec4530a9d10d60388c1c86fb0f14026839106f910c621a80b90861308e0af845518430f1c21b4c1f808e03841cd8060983b0f0c1d341d583aa07140114c1b8632153a60cc3130a9d305e29f8471182b19d4320c6850c81304e29f8555182319cc607c6890d0d30362ae82e30a8d302e296854098130a2c2854c07835209f40f64239851608e2602c3d912f9) (ReplayFast.packedGroup 6 0x36a2361ccf30e4a0e1400d8dd106ce012c584846d08f22c0c01581a10d8608bc0dd85bf0afa083458880cb00a11b0e052801b18f62a7c3618237041a2c42679c725070a02d40528de1009a1c941c280b5014a0e2c6794de187d62f826efc3851ba133ce1f58bd696b302946794aaf955e2d640978ab8955f04c40948aae8e4b0f641c2801b0e4a377624e83669bb7149c2a94dd98342371a6ebc01b099e0d9a51ec33714ed0e8e1ae83a2943317b41564a0d88ca11ba505ca0b1436281c0958a189417282c506812f1479282e09881291415342e0da847498bb317403b4017802e001c685473b894a1cea6e9c04d008e2a1c1c48bf883bb32ec2bd81dd0c35300e026804b008e0e1c1c68a50975b32d41564b419a62350a37cc0b1009a01245a98bf5057e11fc5f8868518051a8e6e986a28d4f0c6c16946a38df20bc402586a7176201245aa86f9016602c46eb82e10d460afc19b8bf28d4f2d0437c8bad05ea3754024804d169a0e2c25486a6975b1be41788b4107f21be46eb82e1009a02c40258bad01661a8c15f833717dd375e17a86f89bab01340248047150e28ec1fc8a8096831be417a86ac8df3011c6e98a6d1ba61be21f9c52f09ba0fca37cc049009a2f9c5ed8b4107160fe425486f89ba702d4058843881ff07942d480fe9ba302d405283ea832b02c4052819b032a0c4c05a8dcf8a2a0fc26e6c31f1896372e19e8dc98c0e1a426e3c2650ce115ae2b581e09b8b0c2c1804dc38342370613981e09b7f0f6c65fccbf0c4936f601980d500c136ee61983809b7303b409781209b6f020c6dac30d0a9d36ce69085429b630b641aa4daf820a0b4a6a2c3071a8936b60248047032204526d5c6750c8211ba6d4c3070a9d369e294853c986f159461b4da585c2151a6d1c46708dd3686290853e9b3f05746aa4d9d863e0cfa6cdc07100de13126cccb95173e12c45d34d978c761982698cd310c8d33fe67f80529b2b303c2aa4d8980d601b46c44d93898a131c26484fc9b23135c2aa4d8f882a1c322f8c6450be13636035806d027d362e189806b00da063409e45f78bee1a326c4c313030e04f26c3c06b00da062409e4ab3826204a45594d858c9a1a326c1c12f157d360603382630b3135fe0438319010935f607383ee9af7010c0d085689af311fc1bb4d7780d20ee430d4d7584e2055c2ca41b9834206e26b9c0d9048231ea6b8c52f0aa935be071815f01791a1e34386729adb11d46b5cc150a7d35a623384729acf355405e806d0609359668b84b49ac7141c6b0c5750cf5357e6908c0a9abb039406b8a9e9ab708c410c4c9d896232726acc02700ed355e20783a298bb31742c54cb3996601d26aac06f04fe02f26a9c0eb01de2a2a641c041190532e6097811f829a047c65c80fa9aa308cc0d282188b6704bc0a68c5d0b66047a2e8c263051e174410c4d4f84c6068c118821a9a9b05840854d4b862e0ad26a4c4b51a8f0c6c10a82fe849f093c06c8c7a9a8b0cac17f4c2787aa309a6a1c46508e135062418d3f8c6a18fa175c2eb056934f62af854e9a77136c2aa4d3984fe0cda69bc4c90a9d34d61ea84fc85e7157c17985469a67156c2a74d318be60ab2208c423082134be2b0854e9a5b0a9c18f82c48c6f18dc2eb4d2b844e30e225bc4db096d34a60c683549a4f158c151835a9a4b19d42a04d238616153a690ccad067d347e145823a9a3b089c2604d1b844e0bfa68cc1a70459344603480671a21345e33b86549a2b19dc2a04d13878e0f9c05e4d1188ce12e2687c0690776186a325c64b090529e606d8a6380720212126c0e50499296e53c8a5b04ea298a686c13100e929e6134826714f1342e1ba8d09999e014a675c07519d605ca192c33b02920c92683c2df021534160a982bf01f1330e1358cc29a07132c2624c9d8462068c64e4d01807231ea67fcc6903c133f615f80eb0c3a16a407c434b869e0d2c2a74cfb849e31ea67cc41b02e533de0d08cbb18d2077a67ac3b30c3532de1358cb699e7006c0424cdd861a0c1228ec04919b9145e28e85170a9d33c6060802700a1093622a8198806f036401b824d18f533be19780bc84f309e40b58cd4985f05ac6174ced898a13ea276c4ed0179339e0b3804919cd33ae2c485b88a4b0f5412c435f86be1492617c285185d33a6651817299bf0f441bd4cd7825e03ca662c3c506f5146628a80d707d9145628c85150a9d330e6728cb70af531be30d8c6e996f069465b4cbf8afe014a1e9c3d3070132f609380f2996f329410f4cb58ade17aa12cc28509f9095612c854d04a932761318c9d0435322e31083da84a300dc06b8251026e020a644c57f00a131f606d83ec98bf133412d4c5d8b3e03ca2e7c0670462068c2e746898c0e0cfa129c03704a631ea342c285066d1a0e062802f046e1a02210c1570841173e13185ce8d03018c644459780c6165a33cc06318f919c60218c5e8cdf010c62e456b808a15aa336c271198919a60318cb48ccb051c66f465b809a335a32cc147197d195e0a38c8a8ca30ec46614051807e014202bc03f00ad014e01f8052823f019408f41df8086077a03cc06300f101f6031807c8437019c10d412180ca04821bac04506e901d60318074874b01a41d24373808a0dca1bcc04506f10dde022837683cb010c0f241e38086078a07fc04101fd03ee02080fa81fb)) (q (ReplayFast.packedGroup 6 0x33942be85bf040e1b0c2358adf071a2b82235c1a1003608dc6f143a1819600a4026838500922d2c1c68b4900a2160c2f4835f154e0124026804b1662099405a80a500360fb41b3850108f20a4411b8b2a86bf02d4052801b1afe146217dc23700e90b061458342857b013415e8b75058208345b842c1871e013402482bd164e03ac0258b6703fe3394132857b194a31e46828b7f05820bec55c8aaf05fa35445b542fb871e07fc15e858b058301340248b2701d6012c2ce8b66857b07fc026804905f60af4160835f028e2d241c68b4a86bf07fc1c780c900520134025804906be2ea45a48bc301d633942bd8a2118f210f432c8b0b17e90d7e0ff838f019200a43928a2085830af40ff80c9071e00a4026804905821c94106859f16750b0617d804d041a2f5a15ec38f0262049c02680a50092006c15e8085154d0af6093838f02620134052804b00360af40428ac2857b051c1c780eb024e07fc51f8131019200a4026803d16b22b4c1068acd14a2339432b8cc70af615f416082bd15b20bf45638067198611dc30d83a108d60d7a528c04d04ca09c41358bc105fa2eca51fc127009a029400d8085155d167e0a38a2085f7013402482fb028e05140a48b2316860be417d8147009201340a58b4d008e0e146ef8c1d0b3e045457a85b382821a7217dc385016a02941f581ff071e032401482fb191216ea17dc43d03fe0e3c064804d009601240b981310b162b0c5578aa70b3e0be417d8ad919fa2b1a2cfc38f0b1604c41c28dd7009201345538047183a2b8c08a824915c1162e0938b5884930fdc35641ff809a011c1c78a65049207fa128c13104a111de03381a50ad90946061807683ff011c0268049016207fc5078251147e049409a825284a3011c02681ff141e029400d8085008e01340248a3301d6053407d85a518ca16c40ff8a0f016a049c07981210062291c1d38a7b081e2a041288253822a1ab2128c0a504a602d405881370a9e115c21941ff808e01340248a3301d607fc65c8a3e83ff00b4023804d009228cc075804b14a202c4092812701e6166c2cf8c790b16341407d8a71011e0bf403a81ff14ad09261c78047009a01245198a65070a2c3c5898a7f07ee10145408b1b08c611dc2d98a710492186451f4249808e01340248a3301d6012c5288d050b4a319458e8c9704e2029400d8b1f141e09440418249148e08bc52b81a104312c7e0168cd6963b011c0268049146603ac093813701e600b450745b3808e013417c8a3f0a9a011c0268049146603ac052801b061636dc507802d0b6511de00d854f08ee0d9a58dc049008e151422b81150d652c4e1c280b5014a0fb45878b13008e01340248385003629fc08a84050d66126c1b34b13808e01340248a3308aa2a041fb8a7e961f011c0268049146629fc585c3f7160f100420286a30e9d07fe119823514ba07fc5234af58a9202d40528b1d07d92bce6b08504944f0afc32b4a2199d2014250fc57b00a1287611b8078942f06840ef473989ba120236dc4dd063e35c230cc0b1061a0492213c52b0a810e3e30c80490e72109c1c58af5071e109c5d5873907161b6c50b8b128db7012c5854427809a012c583804d00922bcc5d5804d161e099439c80cb071e055421385cb05820af450e83f70d5a0bd4174873d18aa1b6a50ec04d1635285e1de803d02aa0fec34d80058196099430d8c830af60014028442797560e1402580470036109c1094739871e0e1405a80a5009a01240238a1f142e0fec1f68047009628740268a1f003614441b38a27091e1ce239dc385016a02941f887350a02101c39d873c8c3301345108b1f0c31288602680471442287a5d5c38f175630ac1068c028e7311fc39c4c2b8a9610641c280b50166029428d83f108be0c2c6154bab871e0e1405a80a5009a0124023820d180637b45328a3114d6145c1f88dd708b22eaa6f6cc03070a02d4052804d0092011c28d83f11bde2f6459d83f71bd937be60183850092011c1c58b3f07f637b66eb845902361ab2601c04d180637a66f4838b1bd70e245f04de997b2379e1c68bd69bcb0fec39a4de3837611b41b34c8d84d632326eecddd07d9375e05a80a51bae0fb2229c389071637842298b0917c137865f3820d17952e062b280b30162012422b845317022d4c32b82b9057e0cdc5f846878d0e32aa601c04d008e2994535838714d12eae08d8a248bc70a442df85e29643029405a83ed0036377258ec0a5003635fc0438b1989a2153a511c52d193e311250dc6750bda31123a5c04d00962eac6018ba88d872e3c1c68b8c871f286c0268047143e0e3c30ccb19071a2c6a1c7c047009a286c58e8049070a02d4052801b071e115408a8de30c3235fc6f04619809a2bdc57e813914462a6a1c7c6c314360f5c1c280b5014a1a8c3a783f1092a1d2c1c784050e690e3e351874f0a5214f433d8619071d2c7e1c58389163d286e50d838b164202d4058843a9bc702d405880a5024a0c346f0c51507d9288e095869c9437286c0238049142e28945114dd18ade19ca512c3f90d59288651183871441286e0238a250092285c3618dd11436288c1c383f91442115439a4dd1808e01240b681148d870e1405a80a5008e10f439286c307d62882679c6130c2230d42ca800d01f52c461388cc6961308345e446f983c20ae437c4b038ac6) (q (ReplayFast.packedGroup 6 0x56405e46959a2e12da349c05f02291a060668dbe8cfb030c6754669818a1a0210cc0cf0431199629787388cb3010c6ba463d819205ca31cc15319f90bee26682fa8c5f00bc50e46198312117a0dcc02b037117561df8d78823f03bc08f45c1805a34322dfc0270cd1094601682508b670c7c62545a982d61a122d1c0db1afd09360af824c8b43036c67d459f899612fa2cec1650249162e209870a8af311fc00b456b87aa0a0405e4519836a08f227bc6770a7d13d618482fe88ef31ac029446b823a042222cc2310bf5114e1e78281097a13e200bc0170ad50d361a68d8316b91146217894f09b2254a217c4dd09b6252a1b6c02706d910862d480fc87a7068413881de83b7149c0ed43a1890a0f4a1c7c189020906a60d48c4086db0304659805086bf0c641a4c56116310c9627a80bb09ed0bee113825684a711946a184dd1a8107fe2df85c4837700d41ce8060832b14a42328dab0a7d02c66e8853e807b11fc6e0401b816a02940248385071e07fc0ca801b01620e2c1c48b5307d6012400d81ff071e0654058838b070a0e245a9820d166e06ec5558dd7005200f45aa8455183a2ca4098832506be0be45a2403d870a0124058838b008e0e245a981bb1556106401e81151652117c098854b0b6500f61c280b1071601241c48b531bae1164024804b01620e2c599838507122d4c1068b3704ca06ec55580c1086a2d441db8069007a33942bd861b02a2186459240b18092011c1c28a39070e28dc21a8dd70376083451a8a09145e094c17d8a3b07ea012402380b10d5a1ccc08a840f0312049451442fb8092011c22a8c1d022a28ac1038131145a1a7411b83190d3d094e39d83f5160d086609882fa83b715e42a940f7843217546c0401b871e06540ff804b00360e2c1c481db01ee2ebc1298dad041a2f240658ce504ca15ec6398207172233dc0d086f884a7076c0ff801b07120e2c07b804b175e0e3c0ca83a11802094c2318b0900962ebc07580cb19ca09942bd8c7918e6081c6828b9117e233dc0d083470df1094e0ff838907162e0422940f78092011c12981150d5a07fc1b6837103b60e3c075801b008e0124129811507420d24349838507160654025803d0376375c60e8421157e2da4060820d16e63394132857b18e6186c07b81e2884318641afc0470092045409c869d069b04c40948ab486930e1421a81bb0691094e0ed838503fe006c1c780eb08aa10d40dd82530d5a0fec1a44253871e076c6d6845502da10f41c281ff00360e2c0758195007a10d40dd834902aa0ef41fd82bd04a61a6c37785ad0c5e150c216842f0cfe181c19f8343063e0c840658420869307fc1c78029071606540258bb115de2ffc6f0806306ba33942bd8d7b040e2e4a129c3fb04a5076e0ff819503b60d241fd82530d590d260ff81db069a006c1c5838f071203ac0ca804b0092011c35186b3022a05b4228863d0c0e0d241af8baf05de1bd41068bc919ca15ec63c8d05067d0d7e1c280b5014a373a1a4c0b1014a0d241868198869b1d3c6f286a283b70e1405a80a507d607fc00d8389071602d405881db07f610dc60041db871e006c0ff838900520e2c0758049008e1cd43568543022a19f40b6863908a20af420b85a28037006c0ff83f9032a076c356834d03121af420a8732869b1cd4203825385ea1cf20edc3f90092011c129401b83fe0124023801b022a076c1b686ac83b7011c1c78049003604543498a45009629540ca81ff03b60ae415f8a77028e012c0238a5501d602d4058803d041a298413280cf0142320c2de83fb1baa10e405980b1087a05e419c833683b71a4c0a3804701d600f42358c7f019e0d3200dc19503fe0e3c023801b15060ec423581db06be14640758047007a03e463f85a500c6000c632847714291466023801b150602d405881550876374a0edc04703fe006c5418195071e03ac1d881db0096295405980b105720afc51e446b8096011c52a826506990d7e02380d3069b083453041db8096011c52a803d069a0d1c5308a7704ca034c15f815318fe1a4c16d869480370e1405a80a5071e07fc1f580b1014a011c00d8455150e0fec35681890d7a0494520812f010a28520cacc03032a07fc1c280b5014a012402383eb03b61154535811914da0fd435641db808e01240ca8a3103fe044c5128a6a8377375c05a80a500360fac1f68d7f1a5d06560ca80c9019603040ff8389070a06ec5de8acb06be2dba0ddc385016a02940dd851b07d906ee1c281ff071206540608ad5071e012459e80eb00962e840148203170e0684052801b06ce31ec23b846d045e16842e081ba832b0e3c01480511806076c0ff838b00922cfc0ff838b008e07fc1c280490232065422a8be707430fec35641db8af631e42be838f005207fc1c5804b0092011c01e81130d260e845bc8b3f174610d4332814701d62f7c1db835d03b50e86023838f0092044c349857b18f215f40ff83890052012c01e8b77167a2e84332814701d603ec1b5836d03b7076c2b642bd82aa09261fd80fa83b7076c30d41ff83fe012402683a116760af402383851bd22f6408c819508aa09245ed43a183fe0e1405a80a5009a006c10683a1178a0e346ee8bc287430e1415e838f03fe00a41d080eb08d60d7c3a58ce50afa319423bc0a5003632f4042446b80520e140268b210e96) (ReplayFast.packedGroup 6 0x9fa32ec52b0a5a234213fc64d061a0ad432e82d7061a0adc13f86910a5a1b943a285588dcb0c342a086750c820adc0d68d688d231b942ac465d88061f02326c2dd169115660df81cd004514261778d2681ef098c07b42f381a6140c13485e085db14b458442eb8a7a30546b442dd85ba0bb40e2897485cf365432e42dd85da25e423382ed05d60b7417382f312b2119c298888b1086230c0da8341854e2eb2173c30d05ce0baa179c55910bd0bae17682eb05e60d0418d8b33111619344218959036a14c421185090aad193617682f316662cc432684a51391193617684db10a50bce176884305da0bac179455991ce26dc2ac889e8bd72564211897e8adf108c2d942f388ce222c46181b5054e29442f582f312b115660da82a70a7232d452842f38a7215ba176c2ed05e631aa2a9c2a70a721932173c2e705690bb60e28b5308260bb4252896e85d70c3417542ed88260bb45998b6f192e255c42084db036a14c420f85530a131a2c3208d6885db2cac176830d1666104c4208b6f1a72255c298828b09b615642a985090d22113430382c09a83107420f89a69a7b104c4ee4ce3883a338a624c5b3189229422eec1b50bb934e620e841f0f8134c623384b48c0b181419e48eb8a5623aa302c5750c090ba61748d4a89eb136c5e4422d861a09fc011822d01660cdc27a4d25883e1cea09fc039027d345626d874e9a1b0c1469c830099fb0a2c28346358c6a197258ec14b1639156632f865d0ca6303c2a985590a3e3522162c2a7058933ee177811c99d7136c2824ce9851613da672cd650a7d17762ee82ac99af14a42348dd11b4d330e27184b485870a9c29682c291d711a426c8acc845b08b4011427f80da008413f44b38a4e14b429488ea838b0d941b0830d0966363415b81c5004632f600d86f6997311a426c84b4845b02cc11644b3896632ce64b888a98cf0c34633830102ba04ea64bc41311111e8620184070f411e8e3d184050f853226091810498f314b429588a698d7104c3d84c67827604fc06b819a98b3104c4604c5585160cf2620c277045930ae0798c6702e52f0e26d8dda896712cc5994af395e631322aac46909c62f0a259cc410aaa12cc615896f16de136c4ab841f0a62154c34785751692127c28283d9125130ae1868c2b1691310620984b28aab12cc2aa84130a4e2dbc4b784db1882376c34686770a82314e20189569883107c4ab4555891e0c345b784130a4e25ac23484e30a7e19d43398653181e12d46a38554896712cc5994c2b899e34ca259c4b312cd214e429828b133e14c41a0831b182f372c2aa44b392f2305c259897b09b62d244ac84230a62154c3468c2b16620b7446182a70c9a11a424889769857256429885530d22181c421828b067a373418d83411185305e259830d12f6136c65585f91a8e300e26d86750ce6194c60784b70816376a5ffc4231bb52f266b18caa938f137428244b3861a12cc4e384cf1a66272c293848f0a7e271433a867308d2138c3298c0f178712d46a38d7089670c344bc84cf1a6612cc4be8527091e25dc29f8673181e102c58544b3899e34cc5a4848f09652f060b5830097670f645798caa96a3108c2a94341861a0bfc18081a902462d4211fc28b061a176c3018239047e085403982ff02820c6c0b68340975f0c6c5834aab9a8a0cac5554bab86e219925d4c1b51703149c5bfccab1433305c33a8523143114862908d3096e325e45b7c41312d92dae2688d2296cf25e420b880a96bb06d452885f11a8524ee201840712752d660da8856943b107450e4b53882625a25a8c2d3059a0b8c0824b4d863e32a25a5c41710752d264b8841312f926d6211841d136909fe182830104fe08b2599c97f082625ca598c8fd1657104c47d4b279226104c48d49ad884626b2592c40513592c8e60a853c896712cc4bb4b218a4e14a44c84b1f901e105c4be4b1d819e37624a6c31f129a112c21f833f1b92312a4a6c31f181625343398443181e312a58dc975082e201a58cc97f082e20422b9c88b082e1fb227bc5730a7d12ce29384f709652c4e6b58da2947b28f46494b0f830e0502585c4e30a5e154a584c2a70cd63492583c1eb05990b766a2832b05ba2aaa57ac41f0aa50f962a483e4959b0dc42028acd0a812b6631a8672959b19ec3248480958f11942948c1695870a9c29b856e957f11a427186c295730a8c1a94ab5836a0a9c6298540955706a41664aa783d6333253dc5290a7d295e0c8845e94ab06d4528c2a7055929061838d3c896711a427184b28df305b437c4a3f860e0cac18043e587ca116a51ec3c308b51a2634486909477072c12b4a31866a0bfa517c16f0f9d1ace18886b2934b271c20189a49457148c25c4a298f9e101c3d24a2581720cda510c16f0edd287620f89a09437149c68a49b185b20b2a4d7c3111a79254620384051361253618f8d5e9297138c4e6492586360b0a491c55d0a9d1d3e299831f0aa905f60be80bc816311a429480b08e971cec34fc69f0d191cf60b0812489ef13dc32a473b8a5e13742a94739924a1374491473590da0c7c433473389b6138c4a64725884626ba37cc56108c111ae235811a8deb0a7c12f46ef816e066a361c37109011af6626853d0a562262359c29904bd10be21789508d5b136c62c46a39436302a34fc67719551a7626e8d708d37)))) (q (q (ReplayFast.packedGroup 6 0x19c0328a9305fa2a2a102ca07040a2a5a67fc003001e33fa663ccc7151137a618681409bcb377454b43dd952a09a406983890af22a441ee81f1152d0f7654a83890762034c547802b00a6161431383dc9bc707ec54b4de1952e04445038ddf87162a826eec1431bba2a3408781089bbb05146a68a8a9bb7084454b4dd782222a5a0bbc5fb067605240bb43a187260e826eac41512d1206e40d841513a53726268829d1b91374e60588e89ba303240b84c39861630e207ec14707f203f2683c0eb18fd2c0e0338b0299f3374412e45b5829a30d42da85bd01f633e40904cbf819a0e3465f83de802b320c635801506e530e661c816305fd06060c0845c95f706b417d4115823a341c08a434d869a2bea389c71308261c326e8c01d0042374218bc3171b192c0658085b29ba30a740eb4ced80d601bc2a4854b04b92c0e1368c7e898733b42614af780de01b461c4aaf955e2bda267c4cf1605364e05780ad00e201bc6c94dcf860e0c0a6e6c06f00da0c241824d3389a234ca591cb231b45372e03780711a050216113830b05f6097406c80849b930c540e382569b830d1c2d44c9f8a5a327c5284dbf8a460ab2315c60d0c55015e02b8db7999e34826d8c3c307d936be0c6845e98c7318c2374dad84ca07826d5c3b107b536960a98a1a8a1306442844d9d822a084408b4cfb830e33ea672c46909b233926cbc1b505b936561118c38803f007c1b34bdf87aa2f7a5e0c165178128ce01f8041008a28ca341c33b04ce1a0a615c0eb028e30aa6c1c4db096930f603782811879360609c85a3027535fe13881e28af30efc2bc4d7b8182014a65ac3c507012c066e48d9c95fb116c072845e95ef2bdc54d4afb95422bec0958b0095ef2bf40958af68a1732d4285417782ee179e2de85e68a2f0f1c18385169af3009c03a40ef81de03ea6bac30706a904f6189813c8a2f145c07383ec87230e44662437586ba0edc1ba4d6f814e02e41f64c818076008a07cc147190203e262dc06704c608c462d4d6b973a0afc5e64d67863213344914d6581ba056c0cd4d618aba118a6afc3cb07051dce3ce87d502de1dca6a8c4cb098128666de821285bb286428f82dc9433286429f42d788060b5a319c309056d16c620b88428aaf36142ab442d885a04842d886329a9714146cb846e86870ecc0ab83429a930c6c0ec82cc9a7319243474d2d8d3a32646a142d585b6061c1a842b585aa0ad255cc4db15720d5c1438bc89a4f134458143dd81a60f7213ec06f04fa02f2690c3b706ba0dca68ec39119bd346e0768145024132a65d182bf17a117de29885f719510ffe07583fe99e70c341804cef8ac634da649c4bd1925338e06481711946014a65acd610a7d325e1858d1a9913133468e42538a5e094a10cc02d04310bee18582fa8c5f031431746198aba18622e0c0c30b81077602181dc98ff010463f4c6b808233ca2e4c14714350a7e2e4858100a2001c0f04295853e0a5405e4c5181c2017c1f64c3d81ca329a60acd210a7d2f7e13d8d6e975b107462546f580fe1bd25c0c06d00de33725bfc1c103d206aa4e5c5b10af926d6189818d0281243e4da890f13952dbe1868d2e965701b40378304961309dc13d84c095730c6c2fc4ab582c2041250dc0eb01f5086e258821a93530b44166816702091a46053869089ff0a1427f49a58a6634b23d1c02900a51e863d087a292fb0c5c15b411b82d2046a002c0430009243e20f89a8913f108c628485397a22efc19d8b789093106c3e54185815602e40cd417d830a05f234fc69f1bb5211e11384cd0fc7131426083cf074d1f061968cee8ef7133461b46bd863201fc14f825a8cbb1f0469d464791ee1014487463b863e17e2239c77b080a1dda11fc123087506fe0e2830d037e15942a784d5038a063431d41bf847e06fc2a186750c82368c685884685cb07ac17243e59a9a04ea1d5c5430cea19046d141bf847e06fc44784671b561af211fc1c5047e06fc31d816d031221244ca846710a60eac32e84730636191c303833f120d0eae0e285610c7606240bf830d0a9e0bdc5c4803b07560d9c0eb83e5034e10ec1ea87e29093129411f463b838a15841f1c45f08c61b941f1843a847f227c4ca889f037e214c6b4863b1092241c11f899891cf036c680489f838a0c3426a892290bf15746d247e385ee2fa45ef8bb909621f8a429c849036a224a1f3c3e307ce359a172c53105c921362b2818d061a0cac6d847c19a8e34c23a2c31f06791be626d8d6318991b0e26c86c28dcb0c340918bc08d4f0a2c60b4691815610ea13fc4190df107160e2827f12ea09fc0e28b528c9b100c3e245218826210216ec52108e109fe13f884305ba19345d48b3285bb09fc16e897c8cbb0c3417f83010352048c6d7464d84fe06fc44542e58c52303c21183ff0aae03d435341bf861a0ad417281be84ff104c13f45dd8d3e2f0a1a1c26701a6316a1a0c2d90ac62ae216bcca914361a3213fc2d70c9a0c34599852704fe338c42c884d0806150433a86730ca6303c2aa8c5710ae0c6c0f5830105a63334644427f84fe06d45998b810c990ba60da8b7e85af09fc32688410cba06d4174846705ad0ba632e88df134a2ad216bc341118109fe13f8c96845b0a2c604844d0685073615385dc837f0c3415b8c3d02460ad40df81cd05ae08b213fc41305d2) (ReplayFast.packedGroup 6 0xf762bd8058853f054c54482b91bc9050e0a18a9684fb08bc1484143828605545444205871237e207eca9b152203f4547827d154a37c465040fd81fa081455283cf07aa2a745518df71bb637cc503862d1a4109f61438c8707b907ce1e883828207356c2bf805881f72a240a98cc680970e2c1be8a9a80272a5c63a8013152a2a5c0258a8d1ab6144402182650422081c5038a8f03422a8465d857b0b02329463985bd03c2040c23d8a990a4a30a45518a9301f6114c54e410382920cec225817880972a840728d5b0a220f240f9827d152615ec652810315220a0c025427d9bb6281c1e4805907162a6c2428382820731cc646861d08f60ae40818a89057e2a6414284f9095a32da0f9cddb140e03941e4800d00de0a0461e851d009a006c5448a9b15420fe402c8ccf1a422a7425e857080970034025848704fa07cc27c8a93151e12b46a740fb829635da04fc0e701f5024e5468a070126027404f829f009610dc5488a95152e195c54c83450572172a32bc093013a012c5888a90853f0084006829f04f63352010c021003a01c454e83b7153612141cb8dba886f024c04e800d00962a4432b8a2700360ae454c80590b52160419c85bd02f210f4336429f951a281c54a865b075a003414f8a91086e344c24384fc886f0eb40068436853f196c049809d013e003432b8a2705722a642d483390cda10f468981790a4a16f423d829e8cdb0eb421c465b85060a145488a27153118b630b858500b117561e683a68b6b001c63b45ad85fa2a4a23bccff0cdd0dde2e58a068493378c548421b857e077a02ac055041711ec1c141f19bbe15e20f2c2c7152d059e63b802b0229050e0ab8ddd058e2a62096c14b03e103fe1da83bf07762a7c54d8a9d00e2196a07dc27b194d03e60648052816f09bc10d40a198d60dca007c56108c50036650800d03ca2a7c1c68aa0801b079454f80fd001a0ecc551800f1c06281a007caa11bc62a440f28a9f001a0ecc551816b153205a454482bf02be2a340b28d5301fa113c09680f8801b079454f814306ee2a340068a9902ce058c0b58a891aa62a8c2248aa107ee092407d400d83ca2a7c07e80b7001a281c0078377151a378c5488043028609c405085bd01fe2a240b48aa3089205e4096c33b041503fe6f18a9103ca2a7c07e800f028609c466c400f83ca2a7c07e8de31522019404b8a8b02c2058c0b28a8915322a8c07f800e801b079454f80fd1bc62a44096806500060034545816102c62a2454c84771a0904b61bb8a8d03ca2a7c07e80b71bc62a440a18e0300aa2a8c1388a9902ce058c5448a8b1aa601642c0812d0b690dde0f28a9f01fa02dc6f18a910286376c0ac815d140e2a2c54c806504e2015207ec0cd194102de23d80b7153602e41c140b7816e079454f80fd1512056c546816915461124550845d070e0fd449c40b783ca2a7c1d880fd1512058454580650286378c548804302b62a340688167153209c42ca861102d22a8c05c80b7070a07c42808aa107ea0ddc2ea847b09fa2a9207ecaa103ca2a7c1d88de315220fe407e8a8d1bb605640ae8a0715162a64066866c81fb0fe40f28a9f070e113c07e82498b5a18b420440fd9bc62a4407e82491bad0796650839903ca331454d41e583ca2a640b18a8b00ca057454680c902d62a8c0b38a891aa6378c5488143077a0fec15e8005186a2a542c08cbb1c11079602081e51512056c54680c902d22a8c0a1833b1afe05e42238aa09aff0794544815b151a03240b08a8b00ca05a45518de3152209c402181430b6e16f430d829f077a11ec6bf8a9a83cb378c54882bf04e2381c0f28a8d0192289c67b8e049c13080c5474e078b5631846f18a91057e050c58883d30196381654782031529380e6f18a91028605a40b58a891c032c4454c4dd7857e2a626bfc3b91abf357c54e4d5b81963282124c14302ce058c0b58a891aa6092455141e582b605640f28a889943376c5034c7583f62a420f2cc75151503fe1fb8aa080832a54009c20d152d003e0a98041057e003c2ca8ca10b8e004c0f2400f801a003c07f4345868a16a2614c2631ab50f761ee8a0683e30ecc6144115952e07c45474111954637cc5518de10c1a016c05f83730022002454b805305920b1c2bf8a910cb22a6202dc05b1afe043e0878a9680b7043402d8115153d016e088804907620ebc1da8a9b153a2a946af805b09160b326bfc11d05922a4450382b901260eb4550811d058e2a6408a8a9f07620e3454d8059070615ec23d8d7e822b04046eb80e10229375e080804905722a846eb8a07023a0b245488e0107222a6a6bfcc731afd3806049809f075a0e2c1db83bf153a2a9403880bd05022a4c0d28c6983be31a402c405b875a01c41d883b3076a2a6c5518aa506f6016c6174dff952e0b245484dfd82d20412643c1a104ca0ec402280d307aa0f3c5518a9d00d2321c546814b0b2a18446fb8dfe990f01a41d880451bee37f430a861118c216540ef81550572321c54443dd9bee2a54069802b00a615ec30683dd154a0f541e78aa3153a37fe6f98d209bfb34846fe8a891bf7056c6fd4dfd87f22a826fdc10d020937e6066805284172a541058a969bef0e1c550423184620a426fac2c9152d37ce1fa8aa0943f078c3378c730006287a102c2051be3034c13983890af137be28883ec9bdb)) (q (ReplayFast.packedGroup 6 0x109e232873b1a7219921f2c4c5097e0f7614084fc85cf0b9c28240fb89ba03ea1ddc06718e10e5e26e869d1a72120a1c1c22b03550dde5a587e4868f105441c434599b6044a187c687087e110c6d942f9836a0b2632085ed1b7e11c2163c51f1b22130215bc2f50a8d0ad62018426853f05ac1ea843a828f051c0b9424989b634c2118c62b0811087e1dc8d568417342469041d1862a074415b41f58ac234da0f9c90f13dd07c62668227061609720f2c9d31296273a0f1c4ef09d907862958527135507763028506831f0f5c22e41678a9215341a94143883626fa08ac9a3083e2712088c9c91a822772087c565062634a207fc83b082620e207ec4d107d903ee2328d4a81d3135c6a840a5851a371a051c0cf0bc102762a784c90389024e1f2811280b705ac21c4055899a089c262404b8766055c30d404182621a0a010c31306ad005e13d85130549004e0688cf4801b0c3c15a4007864a13f41e784c4800b092454b800504ca083454a4005802e004c05f8ddb140e001402580071aba0ecc1da804115462a9454880fb152e370454c4007800a376c006801301d2001c54e802105f22a6a003c0171512376c1dd83b9000d00360258005013a005c5448013017e02a46ed8a07001a039c07f8a9f154a0ecc0208aa315222a5c1a28e008097001415c804b1522027400b8a89002602fc6ed83768097008454d804109122a7a020c02115360ecc1da8aa3154a122c0f94021802e2a240098ddb07620efc1de8a9f1aba001e55280931545001601080070af6329400b8a89029a2a2c0208005152237b40258a9505fa2a4c08a81a3185100860208005152237b400980bf1bb6281c01f8166800b376c5038021151e068400980bf008200142bd8c7303be329402a8a9518522a4c0f08017151237b417e81dd029a2a2a010c041002e2a2400980bf1bb6281c0108339000a160402d85bd151a051c6e8841702f1001600980bf1bb6281c02880070006001202dc347152d008602a8a950082005c54480131bb6281c6f68005029a05540a38a8b15462a346ae80070af631cc0108a9b1be22a942d482b90c3a16b2010c01301560294051803b0046067c10581e0800f004c00b8a89028e2a346ae80bf1bb60084503400580aa2a5400b8a89002602fc0558ddb140e00fc30d859518ee00142bd85c7000e01640f0838506e211ec1c08a9a80ab01046f6804b802e2a2400980e3151a051c0738a9f017e376c503803f0c3615ec0104041802e2a6400980bf1bb6281c6f180fb15210086550838d00b1005e006810b1bfe01040108a9b001a042c0828013017e02ac6ed8a07002e07c454f80e90712063c02c857b0872044200bc041152a09946ed8a0700422a6c006810b020a016c00980bf1bc2005a020c00d021601040f28a988083004c006810b057202fc6ed8a0700822a441388cf71c1101060068df502150086006810b020a016c15c8013017e02ac6ed8a0700422a7c6ae80e7151a047454a82c9058e2a4454c838304ca052423d8a1e80432a84006810b020a016c15c8013017e02ac6ed8a07071a008454a80e3151a04740fa82c715222a641c18271029211ec23b40219bb60f5c006810500260a1c08780e8802703f454d802100260f440a18aa2802703f454d80411bc62a4401080551512054c54c800d029a2a2c036804d02aa2a8c6178aa500262a7c2818d55152609946ad804b0b0617a41188a97040e2a3a02ac0fd153601046f18a9104ca003408582b9009615ec639820b03c5012e07e8a9b1bb6281c0208d5b00b20e141bd4021804203f454d80411bc62a441328ddb140e356c01f804b0b2a01a454e805508f633fc081c3851861015607e8a9b00d2357a025c0fd1536012c1bd804b01fa2a6c1e58a9d00d20dfc23d83dc8097376c5038041070a040a009c013053e03f454d804b08f632d2025c21f153a2a9407e8a9b078a0034026829f00960e5c6aa8a930962378c54880210082099464685cd0bfe332c275404b843e2a7403483dd0082378c54882651ab6087c54e80691bb6281c01080fd15360f1402a847b00962a821eec0210082378c54882651bb6281c6ad803f0b6a19c21cbca99078a00340ab814915462a3422a8438853f03f41cb8a9a843f03f454d839701fa30c454d4021843e008454f421f853e2a8c0208de3152209946ad8ddb140e087c07d8a9901fa2a6c02683b5075e2a9454e8071185d008607e8a9b00422a941dd8a9d05f30e5c6184021853e2a8c0208de3152209946ad8ddb140e087c07d8a9901fa2a6c0268021185d0a7e0208de3152209946ad8ddb140e087c07d8a9901fa2a6c026800d07660f041dc8a9f154a2a741428c84843f0034082800d00b6042a0f8c47f043d03f607e8a9f03e2087e0098aa483e3376c50380411bc62a441328d5b03e103f61b480411bc62a441328ddb140e356c0068df101fa0e241d88aa5002e11ec10f8a9300de0a0405e804915120a7c17c80690d2e2a74253845285f300fc1ee429f82a60be454c421f9bc62a446ed8a07008209941d88d5b0712005c23d8df1154a0da407e81a5053e2a6427f8103095a174c10f42f9829a05545458aa30a4a143c28682f90a9d0a7e6f18a91034a019c1d88ddb140e0e2402082651ab600fc14f83dd8c360f7214fcddb140e0e240208de3152209946ad829f18d1) (q (ReplayFast.packedGroup 6 0x1812513c75f1a221d62403cdd5100d28762b28cae900b104c40247258fba1e3c18f87968c3b287430e44ef881e13ba08ac115083a1c92471c41711c507560ea897c825f0bbc09749e3901a10544b7412f8626061c0a0812f027526962b08b6a918310544604817880e1eca319c9e3082e205a284c3070a1115662ac8632928f06340e249458aca30620e7c4d3186d07060e781c100451f461b28022866310544b5410185b60cc408082ca82df1db40b787d0927724ec4bb4943882e24721f1c56103120f8a49ec29d05f524ee20b880886830c1c195834090ff0c4c587461d8c3a270a3f9c93b128d05f601c8140822705f4089470582d602f2380c56505b6064421446fb882a2742214c32b1ae904763f984151225017e0c482df00be0472169cab505a50d1e02f8cfa85d30cac16c8b068587107c20181da836f08546c1418f8832063a051c0a3126e06dc4968837175221ea051c0a3056737342ac82b2836f24dc49681b71262149c58941b7814624dc0db892c816b0a64010831b016906de293829905f602960d68d6c814723b445780a3126e0c7c343887f195619fc303831f0bf2135c26d8745051602941a387e4814b029420a8c891285029664487fa8147174c4968937024e22bc4768cab0ce6303c296831f0e9e16cc1e080a50e0a1c044a2888308520ba427b85a904d2028a052ccab0ce6303c2d9874f0782135c18f867f0c0e17d429686db1a7624f464f81b7134a13dc16181b10df60554052493d944e24f441041b7995619cc607831f175a17d433a85ed0a5a0b7427b8c45134a16a40db828d1855289e644888e944313dc26f8b1c804315940c68020943f336c08e40b5816a1a1a49ec28b0e8921fe4a28423127913ce27884f301790276245809c8fef105c43f471d8e3a1fda04ec30d0139281e3fb841712550a4e149829b017928160ad8108940702ac05c8192852b048c14a4a018056338a4ffc1bb042527f601d836693df2b1c44045d3862e174a2b5c2a113dd006e00d856a8143006c05045d38036174a2c1c01b0b05078e00d81e293f3006c642409f8036027a4f7c01b19a5277e00d8c8093bb006c61e429580360a524e5c01b17bd05f600d817c8f83006c3e043e780360f9a2acc01b0ab126fe00d8d9e9273006c6aa47f98036344a3adc01b185d09e600d827883ab006c0ea40bd803602f2011c01b00451d5e186835f03ea06fa167cab5059d1cde0c48d608e571194631471d882a24a238bc65f19f91c0e3f581b50ff11bfe03f862c81d3085407446c388d21b0a357c565188505ee2b2819106a905d62b28313192902d620c850c811f05ec04781748167136467e404987620dca023c4d31835006e00d8047197a1264357401b80361cac2548cbc803732f4251819500361c0c23d80b501661d6c27e84dd00921cda00dc1950036129c24e86fe8e07006c38184a30ead01363208a0c80930134024869f12720fd41fb8b4e8def14a426c8476808f006c02386f6877f0efc5a340478e2e011c17a872a8e2f128c24c8717032a1c724d6c3fb166d26ae5b482bf16511aa60478052808f011c35449a399522cfa4a5c3f9174511be232837108de34fc332450b87ae142a49cc04d00922fec1fd8b568d370efc5a2434584560c12023c04700920462097cd4d06890016002812f02562bfa002c00502522af2050c06d0d35005600a8ad501a62b2a00ac0c5018e2ef2008c3f9002a004405048d780c601a4558468381d61a0a41dc30b05fd153e295854e8b1f0ebc1ed858f00f120e6033806300d22b2237ac3f907ee2f1a1dfc3bf07f60fdc5f643bf97de0fe45f94199808a0efc648415d82ba066234bc02d025e01da344c3b50a060f7a341c153160519e6231815f08b519c62948ce48cdb01541e78c888cb70a1c57d45e5880a1f22277c4ef1396179232bc4cd044a1302316c30b044e317a315c80d082e25ea210c3cf1925086e0a982bf0842086a2b5c06f0ad50fc605380b907e118764d689e68c0b302c608874e8bff369c68b8cb88bcb00a406480508bc3019c1318594887f039c1f8402f97d22e245f08bd9005e2e8a21cc43f0871174e2ac897c8b971a2434e45c587ea0fdc5a145b5818a320a2d6c4170b5915c606385708b5b104c40145a9867e32b46554583837a07240114179819e0a3c2f381788ae30ebc33c426d84e209b45ca44b1834210dc10d428389621f4a0f6cc0703da0a0c6a843fd88460ff22a7c52d0a4e235a292c90f13bd147e1ec8966843709c410d451d8a622bd2288c3130de906fe23681be87470edc1d1450f8aca295a286c5651b5d005e073801689f7009c6bd44f9821a3592277c1291a350bce1da82f289d714ac566438f82be0e3a0a6c0d714c503be0a680ee84fb08cc6bc402f805e09f456b402f834200f4639857b005e08145358437041e2efa13ec1a1007a171c2f28273035a07642758bbf0426034c281827d19b513b601c836689d711fc6e18c730af613b4004820509d513b623f8dc30b9a185c32884eb841e29aa262c55d08b512c6510879a8917134460d4489863234ca243c55d0a8d04160858c0d020911de6b1853e88c30f5427d42e789ba14bc173445383121182225c4d306220a6451d444395fa0fb422d443f887e27f42718a00887f136c26e89f8887327fc50284d9140510de2e285890c5d) (ReplayFast.packedGroup 6 0x13ae3998954822326cc4f684230221050e6a08143022110be217895288bb157c2a3431595b214fa0eac71d03aa0cc40df8315157e105440840879a02021c348845c895f25ac209897686630cc4404434383fe105c20a8966862b25cc4948abf12d50a0e23484e316160fd4240425d880a1f1212dc7e7082a21020eac52b03c21054400416f8a562562058c0b102de075429a81c6847706b416e41d5861202c60588a570d1202c45b8418180de01ac12e411d89a201bc0358cf904b502c635680b1023a06041b087648163060408e81d5054e02c41b0871d080a124c4ae41d5830205bc29a81c50a5a14fc64f81ad06320a9c33985f51b1a0d0a08ec11d04762a2a08ec1810a5a047429f867f0c0e19cc2fa86750bda05bc1538c9f188a06b40ea853506ca12744f18283082a04cc6c782c1062a2102141c6931021075608e828303aa18ac3498b1883ab0a0c08e8181091e0752141c1810476071429d84d30ace36d211dc49d030304740b7828304761a5c275852d0a7e19ec2ba81810ede028c2028b131372213c67e84db137508ee141811d0dee08ec37d8693103508ee37b8771050605bc3b3852d023a14fc33d85750cea17642b7869304760bb4450423b83120c340a0886300e633f414584af047515be296853f0ce6303c4dc89d10ade27d23b8c6f70ece05bc403876f8302178a3b3c6f70f9d0a0e14184eb89d6201a3b2c87b080a221a37bc52d16451b0e3fb87ea8d2f13ac4ba840312b50a0e296816f07c614fc33a864115110476356811d09461a5c249852d0a7e19ec4768649050623e4153840519ae2402356cc4702dd1a5e24e811d8d2e14b4589811c8d470594647469796621a260b78535861a14d22f1c1890632050404083668a6b062409d8d4d1b3905be3dc878d0a6a05bc2e9c361075514d63da84eb8a5a2c4a1d5c7af080a1e7a1a1c365062b008c0d5822303b2249441d430998b2230a12ac4db0df21ab45e183430a09075658c8a3b127507461ec8974838f23043f7416f82de128c1d541bf900210544ab41ab8046088c0d5416f82de1f64259853d0ce6303c33d85750c9214ec0e381d1114622c445b88b9037e075417b8255105202cc24e88ba84ab072c24e8255117506fe45c88b5014622f40df89a51616107c45941d1838e1f64259853d0cf6192418a81d109d60c242e988a70a6a127445645d3838e074427587d9096614f433d86490a7615d418a82f70612178c2e9882b0166127446a45e38966072c24e825511aa174e1b8837f17b10c2629d82f7096614f433a864106fe368c18488d289d7071c46441d1838e1f6446341c782de1f640e385d303a221b447a88f3054e02c20e8c7d902de07440e385d3096614f43d387a909d61274234867b0aea19cc56188210166220a275c1bf0f490c562e9816e86130dc45ec41d1838e05bc3ec84b30a7a1ea418a85d303a211a41848780862b19ec32484b30a76028c0e5897d05ee1e9c12a87aa838f1f6425981c70f361e6423488f9159a138c3ce41c782de1f64259853d0f72174c0e381d108d20c2444384eb09c61e2a184cac30ce5074624e8314838f1f64259853d0cf61924339816f0f72174c0e3846915861a220e3c7d90f721f7c34987e082df1f640e8816f038e0c243c787751b2e1dfa0e3c1c70f210a0e43888770a6a21e20e3c3ab0fb212cc29e816f0f72071c3bb849d0cf615d43d380b30f55071e1d581c702de07443ec84b30f72127429e867f0c0e19ec32482830bc51a263c485350f09178e3c387df0efa1a8c26cc13305810eae54787b8862b0eac3eb41c78eca1d9c18a87d9096614f43b7816f0cf6127440481c70ee10c563b783ab0ed50c26259853d0cf6192446488af117e231c29a849d11950a0e3d785350f7507fe402880283a31f643dc84b30a7a19d433987b7181e194c18485550f7d071e2ba864909b214d467e87e8837327dc145886482df074424e87d9096614f433a86410a7605bc17b81b9032e2de41418da30d1106e64d281d082df074414e84d1045e1f64259853d0cea194c15581c71b920c5410a8c0704be36f42f18697032e05bc3f788e30dee2d8c5b98b69148a09940dc81ff142d05be0e88697038e0c5408387d9096614f46e48215053a0aac60385e30d8605ba37bc46919861dca361c53d0cea194c23484b509c62c620b7c673181e1b0c0cb894302de26ac6d946c3902a20744098b4d0fe91a5e26883151a5d178e268825f1b7a14041178349032e0a0c5b18b7316d2291413281b90196178a0e8c53b03a20bdc34b87d909661ee43dd81cb0a7a19ec32487b704ab11a433884d90dee0854241828704aa076450c41d183a21a5e29d87d909551a263b58a2f0f2d0ff60638696862f034c344427d8a620ff2060c0c104f9075618b81d48af3019446b442d85ea045a0a8c1510859004e0a5801282ef033c0bb4085899a0212139c2730af114d629a86c28fb3125424987b9075623143dc83ab0a8619cc60787d90fb52a3e1d587b4951b1fb420a88889517224443788690d262252285c2870a152a265b88da30f9d206620287ae8f2710143c946fb8df6206252bc80b082a25b23e7cb5312e9193632687ce8a3b136c28e4181831206023ecc7d90f2e34543ee409386260bbc0c380928d27136c302418186c61a4c6a6810b1b0205a40c04a3b89c6))))) (q (q (q (ReplayFast.packedGroup 6 0x325a046ccab0ce6303c33d85750cea194c29384f505d6344412481b104aa02342e841cf835a0c6c1638470832306ac0c88cb31b2e14820c8c191196506ae05281ab0532075435780a500420cbc66441ab813a11b40d584d5128a02920d5c0a5031a15940d5845f0d5e0f8411f877c8357029404e81cf014a008419781ab015610ec0eac50d014906ae0528021065a0cbc6c587c10efa0bf435783c913f2131a04ec0a5013a029415180211b160cbc196850d0ff21aba0b1c22702c502962ac818310d214b40528084830708ec042c0850166201a089c495130102162ac8113010a2c642938b1316cd021608981ab1b2e02140c141ab822615ca0c1c5b10305044e0898811082a25ca089c1ab0226149c65586750ce6194c60783cf070610540ea830b134a10ac52b89e30aaa34ec16f8baf12d510ae20a87b0870732ac3398c0f0cea194c32085270fe2202c3f686b9030635a46cb89a5036220342ee84f51a760924146880102ae10ac07b418383061fb21abc31b050e13da0d5c3570ab20e0c2178113016202140d5442f822602c41e7c08503a90e0e0898559016221bc43488910a5a225431d831f09ae33a4644882286af044c058893d06ae15640d5889486af15640ea411382260d0a0ffc967082e07fa0c8cd971085060e6cb87e6823711945d5411382261c0408982d9060e0cac0c181f90d11044e089835705de064450e850f078e314408d43578166201c0598383079e1dec2a78356879f365c3bc43838ab22a321abc53f0cea19044038da314ad0bde6cb889483ab32ac33a825b05f22a32089c49503a9007600e8112825b03440964295912a0be442541d58a12129c1d584a701660c1c0fa84b30a7a19d432081d50fba368c50689fa80ab133417d81f10a2201ac02a82838cda1f02112c5651b6a0cac3b88d4483db1f4c20187c680ab089c02a8dcf19120f3c14a41e9899a089c6448c3909e6001a0dcc4d7191106ae6cb884a813b158c04e41018be2342a05dc2250fa102ce24980b303da02ec17b8101038902ce25180bb03da02cc080cb8106ca06aa059c0bb03da0bdc24e81e902022c8429f867b0ce619242ba8c0f05062c8429f867b0aea19241868383016614fc3398629181e06e418d82ff042a0d5c26d85ff180610bc4a0435786ae24c2239c2d3060106e669d869d0bf21ce40dc84f6885f19ec2ba85070ce618a460786750ca60d5c3ba855518060a2c42b4283964220642788473050610bc67e41e983120d946f4806b010e06ae01181e90355112e063858e870725844cd899312662afc4c643118ade118a141c647062223bc47a828311e507b625182f7093a07b21adc9510fe50756590853d0ce618a433d864903aa1c741abc98b12da227c4af4311880a23e217bc0bb1b960d941c142db8f9610143d64213830e0d6a080c4a304260a641098101093a1b940e7c6af0d2e1432080c2130532112c0e7861d0bca02ec6a28a3f03520404092421384260bdc22580bb05b61a4c3d042db85b6061c50f887e842702ec188844b04260eaa0c1c565060e0cac51f835703060492109c5e5042602ea198c3310806101c49f433186622522109c2db0425112e22582990a2e073c372c5e50389073e24e844b0bca02ec37281cf05b218aa3bec18d062604ea372c50f143a1a5e07386968a2f112c14c85e50176145c372862b860e0cac6a281a90d11145e2f2844b0a2e0a1c29d877d0c55145e287851714391df6151844b8efa0bdc225477d8176112c188c4d30622097c19582d9029a0d42225c0bb0bca1b9410941ed83da278a109c307065635140d486890896084a372c2d901751a4e16c81748707008c0f4838288970b6c1a8810d13610cc620289b681770cc405d85e501620bde2698c1b19da0d940118223089502ee19885e5038a02ec269877d108e02ee19880bb0162079e28686af078e1b9421d40bb8662132c4a2849d0ab214ec24981e70d2602ec05582a50a6a0bdc4ff477d986e02c232bc16b08750cc624e89e30926128c2f281ed8e3a295c19888eb037d079e2658c0703da079c003461d902e281a2f2c49d0926132c1b2861c89e317943d5417984ce0cec0bc4225844a195c68184f1074d0216042803903e1187630e8693045602ec0034777834210dc01e40b3909624244c880b3132d1dd647d8bff11f11dce11287e28ee3090c01044eb89d61e7a102caf115a228545768ae11be22b12015c02b04091a26344830083c7078c26042539a5a3524129476f8a4e33a21f2c1d908ca120a19bc3d507c90c1626e8cfc82c70bfc19b82ff02c60c122accdcd0ab11d9e01a80608ecb056c085446b8cf2064c231411b823611aa399c0bb14491bee69e89ec8a4b02a405584fc8837106c29246f9980a24d230ecd9300450d4e30e89d30826279a1a7c80f082a25c20f7c35303de0b2a09ec34f0279106e08a89d9083626f2292c11513d107ce48781f30a4a106c4e046f788362592315cb670c562c7c37c8b188d5b2cf45e782bf17411a5e1e383ec8d270e9c1f24689956a0b2a2b3c5670d1113ae34987b288a313ac527442f88a210ba349c3d90f751a265ec8deb14d513ae5ce83891741001e00384c0846b2e0c56082351729114622884ea8adf0f1c22f45678ace29a41c38a648acf0e2c6f34143834210dc6d64111828604422afc531157d) (ReplayFast.packedGroup 6 0x45ce8045174a038403c8ba101b2035c5cb8b6500062e7c0348009174e09a4281812c80132e945cf835d01ae2d940a580d9172e011403c8ba10766038405f8009172a1784308837300570fd45d1400980722e7c06a8a4f00f22e84004802b048a11e40d3402b949e00ac5c1400980f22e841d980e1017e15ec2c2860d0c4e33041ef847b0a021492001c0d716ca052c06c8b97008a01e45d083b301c202fc00185850afe189c2f0831701b5000e06b8b65029603645cb804500f22e841d980e1017e000c18b8ba708422e542f080090c22038a004c0d716ca035452780e1001203e2071c0e100f22e8406c8b97062e2e9c1d980bf07be140406a8a4f0ca211ec292400381ae2d9406a8a4f00f22e8407080bf000603641394001974a038c0004273972e09a413180db81b62e9a0a2c57f09f504ae0958b5e81c701e45d083b301c20174312857f028a2e5c06c80e301be2b045b28a4f004e03e20a2c269028908ee17e8b5e828b0e845d3405d81c201e45d080bf07b5000603c8ba1174a0ecc0008ac101aa036406b8b9700ba293c5b280791742038405f8003807e1894310857f0026000c029405d81c201e45d080bf07be0c5c280823b174d000603c8ba1174a0ecc070800116ca037452780270d01002e527802700f22e841d980e10d010006031807917422e941d980e1015205143048013007e00040058a4f01be2e5c02e8b9f08960e941178237046612b45c18d191729017601f8a4f00ba30c20a2c0e100f22e8405f8c8a81c301e45d080ab070a2e8c1c3837b1739036e2108b9480f3036c0708ac1149e01e467840e7834e2e52072c38b07422e7203cc57d0b12038452780db1582009c0728b6501ce2e5c05f8273029205145cd807916bd09ce2c085bd0afa16242bd85af01c2293c0728b6501b62b040738b97017e2c14098817101820cec5ca8b9b05fa326c5af423b890a149203cc0790466080617e8b9482c7058c64b8285191107e629884db16a107de0648c6e83db1cd4442413d859e1a6a087c117183d023e01985a10b46307202cc3c70e09013e2b08db50109007600e829900b1007600e82ef05460a8402783850ace0f1c047810f087d013e17782a10546013c1e3808f021e0fba047c2791b1607b2027c08f009e061c177820f1485023e02782ef011e083c532801d9b120072047c04f05de0a8414b82a3027a023c049c20f14de11fc0fc8a4e811f0a8c14b82a105de024c09e8369009e049c19c83750c2618542de8c61011e08ec2278a6b089e07dc100802e847729a45f281f704022e846e18b86827b0a7c613818706260d5423085491b3608ec279401d830e0bbc189829905420a5c1e8801d0ad5024e027828705de0a64533805999b621fa027c2ef030e0f3402c85810b7a0ce4093813d011e0a6421e804f0452024a09ec2ef030e04f41e680590afa16240938d5904e612ec1ea856b00d62ada25dc18705de2df2139c12705de061c09e83cd00b215f42c48d5904e62dd455b83d100d615aa139c18705de09cc0fc8b64827b013c0c382ef06260a641508297017200760b5816502d20d5400e8c7b02790f3606480cd16ed0a1e0c3831300e20f342b5823b82ca04ea114c1ab038907b605783ee82a303b4207815083570c1c19582d9035605ec11d41ab860e0d0425d82d905d20cac2b1835506a2152414381ab164214fc33d8575097e135c28381110d3e1bea0d5cc4f060e0cac6a2822906820ba416c84bb0ac60d542a4850f0b3e128c0d5826b03da07cc5f1450f8672313c195834105d20b64287856306a2049c0f9843117a62dec2558203041e05241c28b8b140229b22b1c50f030e08ea287ca3f0656143c16c83510a2f05640924511931e266439d899c8a1f313c58f8203010912ee25d82d9065607e416644bb89760b5619582d5047512ee25d856506850b2e39e82ca8977351425d8da88a1b11c464f4509839602ca278c2f90e2d131e18d8c9689672a9c2394471835a02ca217c53f195614a44a7442b83a6070c01143e1865a2f121e7c265142d0efe02a80b0877725a4211895a834f069c2ac81d6872f084c39d4383978210ea0a0c30d0312050219bcbcb065b1bd459c83f516690bae0c285250dde13f2167c5c5077d0b1e1fc8a3684d70f2427e423b85b20cac183823a834b010c0d2826b077500160028b5b000a2acc57c429b8a5e0e5a141c4cb128908ee1678300800f2c2400341e3853a13443168c97044e01fc19a81e283d3325c19981e905361bfa109cc99141907b637c899883ab0c346c341cf899a0d8c3b9802283570cdc25f40558ab201520c8c563091502762b184c91831023618982ef0425015602a8191014a1cc4467852d011a2c4c4cb408d899a089c64b86bd0505015604e80a508da073c02a84070806028c1a387ae80ab02940d58191195619d43398c0f0c8208bc19c81d503da023402a8b7083db029419c8191045e32ac33a867b0aea07543398c0f0c821b5c36c825500aa223a0eac0a5013a064465586750ce6303c320852700aa2c4c4c941cf995619d432081910356073c6d18cab0ce6303c33a8641014a01541ad834703d9073e0d5809d195619cc607867b0aea19d43208191045e0ce405281cf0e221c3c12a805512f1073e6558673181e19d43208527014a015458989ea80ab133402a8227039e)) (q (ReplayFast.packedGroup 6 0xe1400080e11582239c1f483eb053a0f240544059801e00fc5978041160a03ac04d8b9f0772052c0b68069190603240878a4e80830fec02c403f80660104527807516be01b40b0803f174501ce036800104c202f41e48ba704ea09bc1008b9a807f032401f809b173e003c1dc814b00d20004223807300f607da03aca4f160a026c5cf84ef001d0106019809b173e003c1dc8b051746111c020807502a22d7a03ac06d00b2003c5d184470066026c5cf83b9029601a400080450412083c5c18b97019e03646378b9b04d2339c5d3404187ea016201dcba30066003c0a58b05088e00dc527803b02e6033c063403b8b72162401d8b05001e052c0198447006e293c473822f006a168c2db8c1f01362e7c1dc820f0a2a2e5c62880cf02f20f145cd80db173900ee0b68b05001e052c0198447006e293c60f81171582010409c806d02c2082458285c100662e0c01d8219013e2e5a020c39b006a1adc02e8209094202cc3fe4037805203e4651863c80672c140938131002f29e4560400f81362e7c5d2800f076e0ebc5ce8d1d1741003e5d28017001e040c5d0400f80822e9c5d1801701ca293c03a8385001e2e6c0a48ba502da026c5cf80690002307c08b816919be006c5ce8b9504da01142cc85e90412083c5c18459172d005e0208ba7001e2e6c0a48ba3174a026c5cf8069160a00040198a4f0052032407c80b70afa1604133826d0b1216f45cb801b002e035c560844f0482239c5d0403380822e9c0078b9b00ea00dc0198267018d00de5d28045006e2e7203acba507aa034406180cf17422b045cb8513011e35f2019cba500822e9c1ea800f1736052404d8b9f00d22c1400085930b32186c2c485e90b6e005c560806b006601d4093812901062d7c1178165017a09ec2fd8b9680eb052404d8b9f00d2186c2db80df018d005e0a48b05026203542e080df02e208bc5cb8339002d01060078b9b02922e9404d8b9f00d22c1426b827500ea2b0401680c30262035402080b71a3a2e74022835d0332343c04985b701be2e5a05bc03f018101065d18ba5070a0104527838b01cd010603a8ac101aa2c1409880c3001e2e6c13a84d702922e9404d8b9f00d234745ce80450b2631bc2c4843d041201042e04075974a000403a838502062e841e388e7016e29e203ac00f173609d40a4809b173e01a45828075149e00fc01480c90183198c07c4075801e2e6c13a8ba3174a000401b8b9d008a01d45d083c711ce29e41cd80b7863203f460e83ea80eb052404d8b9f00d20004068844f01c631ba01bc39519bd003e5d2800f006e293c1cd816b00020f1c49c8b950412083c5c18b9700ea37bc5d34075819e026c5cf80011996327201bc00f174600dc1c5805987222e7201bc0c9160a00a45d2816b0002003c1e38939172a03e42be8589006e2b040988075018208d41018b96806f15ec652816b00020f1c49c8b95013601ac473875b00b208bc6cc82610439003e5d18ba501362e7c5828001174203542278ac100d61d6c5d3800f149e00a41c680f9197e15ec2818039194a2e5c63d8d73006e08bc5ca8b83034602da007c39d041e05b406a8ac1174a2e84081800100d61d6c5d38b970a0624cc007843082072e8c1c2838701cf337c5ce40d5960a04c4001409b984a17545d28ba3173a0fd404d84351742040c06a409b8baa2e941cf809b086a2e82071c12714c5026e52780cd0135031e1078b9681372e8c5cf8b05149e00a421a8ba1071a014c2c0860b074e11145cf83cb173a0fd42044073960a00a41e183c5173e2e741c583f50415017600f8022808300ec1c28b83046e2e5c020800280772e0c11b8b97000600ec1cc80418a360fa201dcb83046e2e5c0398235174e000c00083990a3609dc11789331b620a942ac89b50e06167c3fd84db0ffd000e04d8b9700ba293c020803b08f2000c2df822f0466039a04dc20300810176104804180ba2e0c582812101da2d7c03680eb165e2e84063802d0002083c0dd8b97021a08dc6708ba316ca1634227867d008217a404d814b17360a445d2875b01c501765278b051742031c016805d00a104865d080c7160a00b462e4103870e040c5ce40e38a062e9a070cb050b9216942c4825081bf033c66840db81b601145cb861b04d2098c5d38b950b5e00042108b9f00de1d6c5d28b0501be298c17e8ac116be103c6dc40df800210845cf806f0eb62e94582812705fa2d7c076840f0241036e033806504762e5206ccb05000201040bc8ac1045e340206bcb0502d2057c0b28b2f16ca2d7c094814681ab0e7449340bf87162e8a001c003174102a65d38269172d01ee13080bc80f30f5405e405d8afa16246ac402787ee337c5d24013871636dc27d400b849e0d2a004c0010375000e527838d17450006348807917422e940008445174500065d28001173a000c560800916ca0374005400980c6011403c8ba10766038405f80090026322a004c00900f22e841d98027149e037c5cb826704c62e6c5ca805d0c4616442c4807b173e0d7410f823a80f702fc05484bd0c5e2e0c68c822f05fa04ac03d402780f22e841d980e1017e009c31283da804f009c070857f01f1002603c8ba10766038405f8ba700122e5c06f8a4f07b6189407081448013018c0228079174203841348503062e04b43128b650afe037427d8a4e8007) (q (ReplayFast.packedGroup 6 0x27e2008be680bb28e454383fb14fd01664968407015100b602c802d013e11b405e8189061a07540be819500ba02fc2958b130932262a05fc0bf12bd02f605e809e817f2c4c2938964817b1ee43d7852b1625027e0168059013e0eac0c48141061a07540be802300ba02cc0e1806c813f0d8404f8059005a256c4c1852b0f6a14fc1f18673130a303c05bc1f91311027e04f8059005a1ec423681e10282075401c805d032a2c4c24c89d4813f0164016809f031205040ea80b7016610ac03640b780b200b404f83e30312078429f8673181e19ec2ba89cf13a2274c26d8bc3031e141204fc5d30f9900b604f81bf0a5614fc33a8641005a295a04fc1bf080a1c74251880680b3027c02c40a9964a24b204fc09f06c22dc40b78b1312e9027e2098c5280b30d0c1ad8331013e101c02c409f8a4e2c4c3898975016610ac0e2409b9ad2223a049c2f90c02197c116402b9b2e00aa016c02d1ad10246109869c811f345415385331b09021e2528932810706b401d407d86e22fd203dc52d058901de1e28c3a80eb06ac315407383562aaa036c039010d01ae16c81ee80c314b418f84f680b3100c4934057925a014e25089350e3a0c345958030808314dc26e80408093190c1f24041863e1a9a01fc23901d233f201dc299147e0cac16c816706a21acc09a8516806713745e44031838202ca016c1ad010900ae2ac87828053137408d80278c6a141200dc1ab00a900661858554802f13cc64440138356223a007c4db15e5002e2118912801314a418a848280070e4c1bf400180020e4c00140018002293c001839106f62e841d683d1174a2e8c1c68445006100065d18003072a003c5b28001006a01840868b2f004e2c14075809b173e00245d083af00d20e84104820f174e2e0c5cb826901a6140c6418c9d02aa054c5ca8ba517360f444df40098722000e0078b650032000c004810d183d0026527803b160a00a400d809b173e015c5ce400381362e7c00d8b9d00123484309860b000610f42048ba28013003c5b280191bf61142001c013001e2d940938003158204d409b8ba10032002406680d3149e2e5c2e1800b09f100260078b6500322c1404d8b9f00362e7469086170b0a1e8c527810d0011004e00d8019173a003c5b2809b173e2c140098ba1002e06745278451005203341054017801e2d9400c843d1bf6004c5d0809b173e2e741db8a4f08a200c2009c01b00322e740078b6501362e7c00b843d1746004c015810d149e0e2c1188d208057003c5028b64802726a40078b651746006c00c8b9d01362e7c0868013149d005e00d800f16ca006404d8b9f173a06745278ba30027004c00b401b801e2d945ce8ba307ea2e9400d8c231741006e5ce8ba30032003c5b2801b00560674527838b160a00a406680530afa1624016800f16ca00640ad8b0507fa01b2015cb9d17460fd45d2800f16ca00640ad809b173e0edc21e845517420e1c018802b149d00c658280290d0100b60a68ac08037049c0078b6500322e745d183f5174a006c6fe8189006200e4560401b973a2e8c1fa8ba5005a293c0078b650032056c00d8b9d17460e2c00c8b050052049c0078b6502b6026c5cf8b9d06ba01140348031158201ac09a8c2116be2e8407680cd00a615ec2b4819f004500c60078b650032056c61080028037062400d402d801e2d9400c815b0057043400dc9a9021100665ce8b2f129600ac5828b2f01d6026c5cf8b9d06ba0edc022800f16ca01a40208d21003216942c8858907460e94256801b174a103c5af8031024e04d4560802d00ee031403e856d172e08bc0cf821718822e52018c00f16ca05640aa8b0501d6026c5cf83b700d22e8c1c38ba1041e29e40398b970b6a2b0200dcb9d01362e7c1ae83b7165e01041bc80190b4a16441d28469095a16ac1ac858908f634840078b650002057c018801b172a00fc019804917360164036c12516bd016619c84d7029e14dc15d864a80930f5427f403f824e00fc08f8b5e807f049c0078b65160a01b409a89cb15822e5c01680c500ed00c65ce809b173e0d741db8b2f00820de400c85a50b220e941d185ab06b234840158ba71b3213942718209170600c42068b5e8067003c01f8b648063011404d8b9f00d22c14075835d006215b40078b6505fa2e6c0a98033009200fe126803f17410126582803118ca16240078b65024e04d40788ac1035e01f2019c339064d006604d8b9f173a2cbc1ae83b700562c14075804500d20af40778da5174a2d7c5cd8209170600c401983a50c3e00640d1820080670004036875b013600ca020cb0501d6026c5cf835d076e000430786130b2230d41d282bd01de36945d28b5f173601b43ad803385fa3662015cb2f173a026c5cf8b05149e00a4019804100563482020ca4f007702fc5ce4033965e252c5ce402b8c26185c61a85850d52286a007c001001e052c0198ba101aa03442248ac114c6049c0b985bb005600cc06a8ac1007200ec1b3849306fd00ae0198ba1173a00ac01fc387174500ae04d8b9f06ba18440198ba10056012201dc03b173a0e1401980d51582003c5d0844902962c140008395149e038c01b403b870a026c5cf835d001e00cc5d0844901a20ee41ed862500561844024402b8056003a019c03f165e2c1400780410b92169c2dd803300b202440a3843d0076) (ReplayFast.packedGroup 6 0x14c0278935125a1564033810080e724d405182df00e612aa080c8371b2e21ea033c93501462e040f4404f80a624d4264806700a624d40278101126a156449681030d860b740d6893d06ed040e4d28836820324d4029804f106e2e040f140fd863204740f1404f925a013c05640f98db6036a078c6550d1a1972033c067125903be074885681db0f242fe408d80aa2c6a00ec01d0119036e3a785b307820c7c15386070be615dc19e833f14a230fc067814b01b5026e06983b30135035e29784dd08ca19143248d43079e120a004c4dd08ca0ae405d80090e9600cc56385f90cf60f3c32485750b8e19944e383b101a6035a074c1eb154e0b4a05dc559017632ac29f852b0a5212644de40bb995614fc295889901d2214405d89bb0a860b6c19885e3030502ee29f8529195614ac4de87410a8602ec01640e9995614fc2958d97137611e405940e782920ed4068832906b2026a009c5ef0cee004a006c00d1a0d0396006825481c70034637404b801a012a070c00d18d9037e00682f281b700346ec40d9801a31fa06bc00d0cb103560068568819b003430d40a1801a165204dc00d0b310266006866e80e7015c2ac807308f624cc0f58b0700020c6c04c888510da1dbc4104099801a24cc6cb82dd107e20bc29385f90d0e28842d4404f81321324066804e813312542178673181e156404c8885111e22045858927084621f204cc099019a15840da8085091620da04cc2dd0ac215644428cab0cea026426480a1092a026a066c559035a125406680990cea10ba066c495035a15842ac84c901360b74050c5591a46208204dcd9713dd0266320809b1ad20be44d2883c812f1d5c0e2400b8016248202dc73300b502565ac889a811715646594083913a216c6cb89d080ff0a2c0f0847680ef05b41eb8d6080d3000c5ec401785b210a2008c247034d0036008800d0cea005a033c0a500c72dbc0644017995614fc295873e80273684156400d8ab21b642ec806300ce003400981ad047a1b12009c00d00221764031806701661c6428c86c4801b211c3908011001a005c688400d80261d4c006849d0ebd003600880130ea602cc0068761195619d42ec806300ce347c0e586ce8027004400980178caa19dc00b401380261c7c034807709261d72034c0130e3e1c9c2478718802701a4033846909710036008800d002629ec38f401380221bac0098055001a124c0088cab0eb9004e00686eb002214fc29482e90e3d003637586750ca6003403f80830ab2194c03480671a4e004c1838cef0ea612e423484950e3d004e32985d90022018c03380551a22022c28c8012810700443ac801b144d01fe2ac86750ca617b403f84cf00221b7c04a86e680ff06ac1a086df0ebe01fc0d6806900ce28ac156400d8dd60034008805501061c6204ac47114a1020e00885090d8a19d42ec806700c608f40d6801100aa02cc38c407f81660042006c0110cea194c375807f1a2200346cb855900250036375867500fe194c688808b001a00440d5888f01060b72045c01100361b3a03fc07f011606ac3904091839600ea045c01100ce19c4249871e80ff06ac3a9875d00ef004403480670d2a32aa00bc02d0a85004606686eb00ee005c008807f082e1b2a03fc077002e01fc36884a50e5901fe03b80170d4201dc00b872d181a1afc24b86d309421c7c18f80910d9901de008872d00c6019c03b807f1a3e177c3338417092e1c7c182875080ff004403b872d082e12943a640778e5a01dc03f808b012a217c35240958e5a018c03b806700fe347c04584970e3e175c60786db0d69022e03180671a3e177c3338c0d092e128438f8cfd09ba1ba4045875c80ff01fc06b808b80c6019c0e6407f80fe1294373407f894a30343584077887a156439680770ab21cb436a8559092e1294370871f00821b7a03bc88b181a1e0a032c30b1245005e3978065002d004600886ba802f005c266872d0616248c38840178022005c03b80d50e4201a403384b70c9e1a3c68a872d0e221b8c60686aa80ef019438889a50e4d019600880d4802f033437540118e5a004400b403782460a4a00bc58b0e21001e03f8123044e0bec00b80068023049c04a806500d2019c21e855d01b20c6424489230022092c0708b61026a2c345b680db08c60e1401b839b14b100466b3801101be20e2008c0e10af201a4031855d09122b9c0088ae908be116c57e817f13ba2bac03b8add07ea0bf456d85510e7d0046031806901c215e418c892304862b3c117843d024e0bf456d801115ba0f440bb8abb03160884050401180c601a4573843d024e038c0458099012a025c034806308aa0e3c5728aa9070e0042071c177157503866b380df8aba0ea451e40d9819a156406c40db8aba04d46b0831118f9036636c830d1246018c03386c501b2127426584910e3e1bac39387211a3e18dc65c40d98e320194034806300ce14642eb86310e0e1c2c208872e81af1294250875881ab105c35d40cd81521cb2064c0ad0192148442140c9908e0efa063c05516620c2406380a5061a36341df80ad039e210a063c0c70826255a063c2b5082619cc6078b4d12e502b62ac82f70ab22ea4659407180de01c405680af0985030e6ca802281832eec5e6833b16e900d601a802280f3057c03c40bf955a0fe457140bd82022952054c2f108b9)))) (q (q (ReplayFast.packedGroup 6 0x127418681f50f9d013e26382d6803b00744b68559000e03f4026401d8a1225c2003c971003a1424027896f000e019c4b6406b83d612ca033c017000e25c405880bb0cee013400e831912e6149c0338673181e19d432984f51a760a3418d806b0aaa371407489cc80d700744b8897309ea149c05d8673181e34ec33d857519d62f0c0ab83b3045e19d432982dd0362092438480f680cf244c48b84db01e10076003801d00d601cc033807712e5019e4b880171b2e244c03389ce80e701cc4b98007003a25c4043807f09e9021e4b88017017619fc30386750bb2013448b885918aa08e4041c30d1a8d01fe4b88527002e001c05d86750bda01ac00e8673181e194c02680770516245c1568d3b061a148c18d81b705fd01de4b88527002e02c405d8673181e19d4329804d10b234ec186831b0aaa03bc679407388e225c2035c01d12e2005c003855910e6223c4128067851613d44b9401d803a156444e401d92e2001c4ed80bb0ce6303c33a8653009a0c3400e89d70aaa25ca00ec9710556124c041400792e2156403380070106001c3a3801d0099004e0d6807e800f005c4b8801300d625cc03b8d9700e620cc0438007011706e42fc4007802e1bc44b8831b000d021e026801712e201ac03b8d9700e620cc37881e880e725c403580771b2e25cc6558673181e19fc02680f9010e20b4364800910ae022c2fc831b00e5022e293812709be1384039831b0d0e13dc14685270aa20c3c60a814b01c5021e009804d063213340c081e912e225cc0268319002613340c08527002e01fe17d8357000d01de4b889730ab2005c439807700fe21ac0dc863a80ff25cc03b85590dba07a40264077802e15644398971195619fc303867b0aea149c026882505160c14674874511360c6c435807383d60c34666847280d725cc0338743009a01ac00ec1e9003901ae4b88cab0cfe181c33d8575002e244c026885505163154160807f060a30243a2831b06420c8c2a884d709be273406888db160e026418681eb041a2e642468bc11825004e0d6897100ce005c027801305ba244a009c97100ce013464f82dd0e86236c00985db0c060c340f488550472351c62a406788f202cc4b8401d809a0c640b1801792e2013403580170532007416a8054803b25c44b9801d195619cc607806b002e0a64033804d139a07944e78b0b0bf20c6c0108352803b019c4b8801b12d1005e0338971002e006c4e68973195619ec2ba801d138601cc4e8874b0882271a039c017013a013200ec1ab12e2006c033804d062600740fa89d080d725c4174805500ce12544e887cf003b25c44b9805500ce149c026801d0f99005e033897112e6013418981c5128e32ac2b286750ce6005c3298c0f00aa27342aa89ce80cf013403580670506022a035c971009a019c14181ab0a1a0c22033c06b12e201342ac8067093a15940c6889d002e1434470406b92e2013428481c512e225cc02683130aca063455c8559111e005c28688de803b0bbc2b28175003a142c229406792e2013428481c480cb3324357404d809a0d3c0ff87b105ea121a02bc0f502da10b2026c559009a02ec33a8085035a0b24546404d8ab22a344018dd5009a02140e1870d0fa1013624e804d010a06b405d86750cfe17b430382b112de096c26c88fa80a7236c24d88e0809b16b44b38565009a02a41a78085065628fc183873d00d5013e2ac8888809b02a41a781c7009a15642868a8c809b02944b4404b814a2622024c2b9014a201a003c0b1044e1334185830303e2001c042404193c202b442e4027804e125c0274027925e24dc02680270082019c02785591042219c252805305c224cc49689af10da012c18d82cd03b20122026c0270082019c02782b90ab22084520804d1a4607b443689330aba0b9c2e5844d1115009e01382a70082019c0278057148201344178933063e1b6c2e5868b0bda0abc09987e5061a248c07f4057804e0a9c020852f00ce013c520804d0616248c499892700ae1a2c423893108d219aa02bc6db1a4a23c2013c04100ce013c520804d1266009c476404d809e156c5b58836804f137402b80490086012c1918321004e2d046a182a90c7e19040ef8c0f0cbe318439d85050136141a013c02706420c8c02184dd07a6171c050828d0a0e013432f402788ca13742978065084e12041d9802680cb0ec41de83f28097119426e8d710b960774173868d0d1e033c06b844d0c86173433286271b55012623284dd008214bc033804f0536120c19086490c861a3c330873b0a0a141c22083b3051a0f6c310804b0dfa0194360404180ee24cc26e804900e6019c0278a41009201dc49980411146013c02b82e1036a094a039c4f100ad0126033804f14821564436852f008201dc49984dd0516305c18d886700ae013c49984dd0a5e33f4170866100920b32020c04100a624b42ac804f16ba01ca03bc4a5009d01060278041010d01ce054886c80cf156443d8057009e021c039808f107e019c47b804f01260be44a486010cbe0b0403b8c08811f019c476804f010e01cc41b84f109ba013c24b892e80e701cc4958413125101ce039885f009d01ce2a6804f1a6624cc2668067115e24dc49888ed08ce023a033c0a9009f24d40278053125a02ec33a86411b4624c2027c053009e019c3cf8073044e34ac61c812480cf) (q (ReplayFast.packedGroup 6 0x3e004830700da004405d81ab00aa351417486750ce608543298c0f0c66003c2aa867100550046004806d16361564036808500160c1c2b28da906c6135400881d705fe0d14197812480db079c035c0090f9d0196426822880b3078c0f44057857202ec33d867f0aea181c67e8c090582315413a80e680ab0b64032404f84562dfa01dc00913021d2c4c2402b903e105c4f6401b8012260a00cc00900b1005e4c280098036002402a80bb0cea1904015803b035a160c6b48722801302ec33a86411b4600644cb80190162005c01680bb12be19cc0048057131500660158017061600640b1401b908e00aa00cc501005613341858071044e28c469581e90249005e01580190616005c04280bb035a19d43208d6900360d24035890911f2240c02788fc80d700ac00c8017010a06b405d86750c8235a4693801b920a006c4c94017803200ac035890500aa089400b406b805600642688b6f03222cc200cc0190056266c268830b1a5e2cca00cc339195619cc60786750ca600ac185806b016200b4036834912c2264c00c8057131901b6035806d002f005c4bd406d805632ac3398c0f0cea194c5b88019092a12ba035c02b192e0c6c045406586560c1c0bd807480570194015877880cf0c6c035406580ca02140d680bb0cea190423a406580c6001c05684131085018e0c4806d028100860c685650532008422f816b00c9016626d82c312b5015e172800680a7088c5bf404d873227f2024c7630ed21dac3b682a70a721caa020c4a3001500760f980c706a5003e4ae804113e214744f9400b801e11e400540139b96277a007c0b30017156400580c9014a01240058053001e1e0c655867505f21de2007c00b00a632ac33985f5181e19fc293800f003a029406480b1099a0d7c03883ab009a21a400982dc809b01343c140538016003c05882db0a8619d44238294803b002c06480a50092156400e404989da050200ec027001e002c058884718f21e4c29e86750bda22944378a551061002e007801d164e003c00e855910ea009c02988351156248402481270a5a1bcc6558c9f144619cc0d981af0c522434003800b080a09f41ff80f306d603542cd4053801e007445580490bc61e5a00ec9890ab22314029805700b20074339867f181e17d40264057863e222c16b889680a7231400780490ab2014c058805709922dba02bc52d00ae209c430853f0ce619fc60780f880af10f418f81270a5a33a4448875519560c7c339867f181e17d430380db0e9e16cc03d8745067e139c27481550512038a029c807001e02c402b801d0ce6303c02988e911a6001c0dc8bfe80af009c12e85e300b1014e2a7800f0ab202c402b853f0ce6303c00380631142014c44b4063993e196c27b4057801e131c05840538846312a026c2a70c0a036c61f847d05d9003e00780550f6900766268dd2801f003c097801c801f013404680551312064402683e900aa2614013804d0532015411781d100a628a40078975130606e45d94053824e0ce40c382ef06a22ddc5de831b019e1a1c2fc814b09c205c42f3828e809b007405a80551311007600e8055010a06b464f88c480531054003401d80aa0acc44640178826001e00384a100a6018c013801d000e013400b83d700ae1cdc48883d9094a246200bc053003a00a400b891880af007402987948053014c00e89130052019c48a402992e6014c0318027003a00a448540538152001a00ec5591112001c00e82b70f610076003801d12e6014c29982a70aba015c395807680af001c2ad8057003a25cc0298c49036a216c1cb807280af001c00e897300a60c7c29982a70f62015c15b855d00ee155c233884716e101de00384970835015e00e897300a614cc153872a80a7001c25280070952001c3d88053181a015c1718027139210c44d38111013d015e3d88053003a001c1718c0d12e610c42548497004e015c1cb80fb08de11044cf405792ba271408a809e80a700743d8800700a612944704053800e014c24b88dc80a7014c46c8973072e107c4684053800e25cc02687370c32129424b83d7083223841f988dc803b01343d88007003a015c468807700a6126c24f85350922009c28f83e911b223741bf840100f9015e4b987b1009a001c03f8057010e05b4580835309360442043c0070f620074043854b056d021e026800702763534216407f8aba0c340c4861906220e0a02bc31f054e1ec4003807f13420d4c4e185f700ae2c0203fc31f000e127c013851f09220b9c2574077803a236a039c49710ad019e24b800680c712a4003401d803a1f3c2508006803b217c0034017894a001e4b9804d000e25c400b801d0162127403184c916de270c0038971002e007424e80631226253446d4063800e25c400b801d01621324031804c803b25c4003804d017619d433986410ca6303c00e8067045e01cc6b48559061a155424a809480e725c400e8067045e12b405d867f0c0e19cc60786750ca6001c00b804d038a1274489830d0aaa2734035831b06660cd4343833f07ce09fa033c06712e202ec3398c0f0cea194c0268319003a155400384d116de12bc24a800680cf00744b880bb0ce6303c33a8653000e01341868555092a215a00ec01d00ce01cc4b88007009a0c340fa80ad108101ce4b88007009a00b404b4067800e12744e7804d000e) (ReplayFast.packedGroup 6 0x2e41ea807502162f9c5e88b3f07f6086a008c01b005600440fe80010412083c01482b90006008402b8bbf17120f3c21b84ed15ad008615c8bbb170a0f3c21b84ed15a5004600f800300222f62006c02100560064006803107d2005400f81fd00da0b4200fc05700aa29aa006c00d0eca007c08c803100cd007e006802b015e00a400f8034804300fc0158021006e013400d8003001a0eb40558a650ece083c0fe810d162a2eec00082d1167603ac069826500ea03640a98bcc807f00ac0108037009a006c001800d057201d43b28b3b14ca07f46b540378056006c001800d0032005461683c3000e2f6c2058bd48043006c034400d805600642fe80870056006c00a808b021a083c10481fd001a2efc58b80d307022cfc00a801b003200bc5ec825907ba0ec45e889a30d062ee2006c015006200342a4803e801b00ac02b801b011607f40008087021a0064006825907ba00dc0428bb5167618e458a400d8056015c00d808b03fa0004104820f010e043406e802100060214138808516762f7458a8bbb057e054c1da800c804326fc010830d04ae13040e2408b811629ac02a838117b1022e026805707022992043c0870056006401884eb0029021e01580190bf90036069800c810b2f3402b8bd081070214041804d00ae29c2042ca7517d6013c5f8408394ee01545f6408196f2015c5ba405f80be2bf203fc03107d1005e00b807f1502015c543407f809a01545fc407d9722013c5c640218042057202dc02100b501ee01082ea80ef0084392407580421cca039c02108d50026262800880e30414004406d804213e2035cd610011019e010818480cb0084633406380423432030c5450011017e2ae800880b3008447c40538042066a025c0210325011e0108196808300843c8403f8a8e002201ec2f5001100ee01080411116247c48d897f1152247429984dd054e119465840278f9225741f987ca802b00242548009092e000c5eb801500121284276401580122f840278a69094a083c00a8ad5177a011401d8209170e01640fe800104ca06840a18437142e00f40138be5064a12b401f8281050a2edc5e781a5063a173a01fc0210572000413284fd1a6a1ccc5f18bcf0d5a055c086859706762dda01dc00917c2006c01b8bd7009e29a46de8767041e2b5425281fd041214945de8001170e1ddc5f240378036000a019c055171d00c62438008805b0b84004402b89520022014c4a10011008e44588e5017a2792010c0a90011007600e88490fa90076211841d0f85006e24b800880331294004401797ee30040278a8480270c2c004855d015234cc0098a030bfa110c33c843a802700242ae8d611ade002a008c04d14c9003e0078a0f009a2b7a007c057009e284a004c02b00120072005c00b08bd002600480630065002e188843a8013007401080230246003c004800b007e1a146444009803a00841af80190012004423380130036005c34685530075004600c801d0066017c2f1400f861a0bfc00e800706be00640048215044e002c23380290c9e1a3c00b800f03f20042009c00f00c2004c3a7801a8053018425a402397020c340324019803a124c00c8007093a211c0188029064a008c1b0837e8047003c1b080170096108c5fe4019893a211c0058559003210640118493006211a400b802d0d1a154c00d836500a630ca011c023047e3372011cb81006e088c0114037808e115c269830d1702074c040813b006e097a032c13f0185018600884db001d016656a8bbd046e2e1a013c36f004d015e1c3802680ab0e24013404f8716009a026c38d004d012e1b8802680831004013403f95ee016201dc559003100260048986806700243de40318012263a016c0090a2100ae004834e8053002421c401d80122d2200dc009119900660048892802f00244b140138012241a008c0091331003e004899c80172654004c00b010a003c0048495093a0dfc1048207004e01342b3400f894e0026014800b010a06b40088009017619ec2ba86750bb2003c3f88811101a00fc14584f510150046008800b04b50026004800b100d00460058085039206f41858b2b0045002e5c0800b006201aa005c0170022002c18681f5003202cc02780128033002c05d8673181e002400c83bb18ae019c01d40198012262200bc017093a00440138009002e260c05d867b0c92256c4c4855f0225005e00480170e3600440058509001e02ec33d85750dda1ca436387230d3233f426d8056802f00c40038009002e260c4c480bb0ce6303c2938c03010634ea008c011005a128c00484a70a8619cc6078007002e260c05b895a8023211c25180090f9e003c00484a311fe128c008830d03ea002442289850516006446280611311006614580090e2a015c0198499130100460078009094602c447f88450e2a260c2538017051613d402b400f801e0044284806500810046007801100160b6404881ab0656351451f81a905950046251800f801e0d04253800a801f003c14c801105aa00244c4800f00220024010800b068e193429d8019003a06e40ed4019801e0044010800900160d1c326854f0a8219cc607867b0aea0ce400d8985045e002407280190e910046007830700d61dec61b8085048e351400d854f005a14f433982ff181e0c6c0088d3b002d0046007806b010a30dc1238d450095))) (q (ReplayFast.packedGroup 4 0x28cc01d803114b615c40208013863a1e32002c0210032010c002801300e6022400e8d6f009500762ac801d0036000c014801f000200840238782803b010c2ce851708bd0016003801b0006008400c8001000a167409283f1003a005a002c021003e006c00c80290009011e0248a0b155e013c1a640058ab21e0c02384eb07d2298c002804880230044525404d803611543b2837d027900ce03e804d00650156015800101050116037801b0a4a0a0403d807904d60022011c0230bd50006108800080870184000403f841a000201ec207000100ee52f8a4914e6294c50884b1146900de5c98b5517962fcc57784b1176100d60fd8000801f003c10240318062015c523823714b900c65308237149500be54182c714f900b61f08337065a26b2011c41d0ded008601e8000803f00b40004011948e0fd41fc8a4d002228b200ac95d0f8a03ec3e440018056000400a801900fd00460b48070800300ac000400d80ea195a000c01107ae0034014801b00321564035837f0102007c02b804d089e299410781fd1776000402180210182016c5ed814b004601d412c8bdc8047140c01180de804300ec02c401f801a006c1bf808101a200441eb801917b201141d8801f041e08240fe8bbf171200bc00081a1004209641ee8bd110a62ee40a48c5a8043) (q (ReplayFast.packedGroup 3 0x29c00d80030032000421983e90046005a002c02900420014004806506ce048c01c80531bd10026002830d0086049c003801b0006008400f8107007a00d401f801900520004005845f001205fc1eb83ed01da018c1b383ad00ea04d4012800f009a00b4006826701960144070857d084a054c2c48037017e3384596400d94b6017400680bf07ee2822007c0150f950036519802d002208dc062866919c2161c00980cc801715640108783061a049c00d8003003e041c01e8035007e00640148001008610640068bc106020bfc00581350d460114616800f00aa01dc1b38025006200740178026806300cc0da836c803b) (ReplayFast.packedGroup 0 0x2b000a029c05580010876017a000c0070156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20660 : (runProg 6 (evenMask 217) (s20660,get4 s20660 0) p20660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h38 h46 h64 h74 h84 h93 h102 h106 h107 h108 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u105 := (R (R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110) u122 122)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u97 := (R u105 (R u98 (R u65 Z1694 65) 98) 105)
  have u34 := (R u98 Z1712 98)
  have u41 := (R u105 Z2083 105)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2119 105) 106) 121)
  have good : Claims4 f s20660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1008 84),Z5869,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2247,(R Z7843 u108 108),Z2247,Z2247⟩,Z3615⟩,⟨⟨Z290,Z5358,Z290,Z290⟩,⟨(R u71 Z1171 71),Z6866,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2634 u52 52),Z3866⟩,⟨⟨Z525,(R (R Z5603 u38 38) u102 102),Z525,Z525⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R Z7078 u74 74) u108 108),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,Z2878,Z4501⟩,⟨⟨Z791,(R (R Z5738 u38 38) u102 102),Z791,Z791⟩,⟨(R Z1816 u107 107),(R Z7479 u108 108),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3355,(R Z4787 u12 12)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5196,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1051 93),(R Z6743 u74 74),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2412,Z3689⟩,⟨⟨(R u7 Z317 7),(R Z5407 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1225 84),(R (R Z6897 u74 74) u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u116 (R u84 Z2707 84) 116),(R Z3983 u12 12)⟩,⟨⟨Z621,(R Z5642 u127 127),Z621,Z621⟩,⟨Z1562,(R (R Z7167 u74 74) u108 108),Z1562,Z1562⟩,(R u57 Z2941 57),(R (R Z4539 u38 38) u102 102)⟩,⟨⟨(R u1 Z814 1),(R (R Z5790 u107 107) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1883,(R Z7592 u28 28),Z1883,Z1883⟩,Z3418,(R (R Z4840 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5260 u38 38) u102 102) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z6775 u108 108),Z1105,Z1105⟩,(R u46 Z2456 46),Z3776⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5456 u38 38) u102 102) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1361,(R Z6961 u28 28),Z1361,Z1361⟩,(R (R Z2767 u113 113) u125 125),Z4205⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R Z5682 u109 109),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7254 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R u84 Z894 84),(R (R Z5816 u107 107) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1997 7),Z7698,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3495,(R (R (R Z4868 u12 12) u107 107) u109 109)⟩⟩,⟨⟨⟨Z189,Z5300,Z189,Z189⟩,⟨Z1129,(R Z6835 u108 108),Z1129,Z1129⟩,(R Z2504 u110 110),Z3828⟩,⟨⟨(R u71 Z367 71),(R Z5485 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1429 84),(R Z7018 u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2834,(R Z4311 u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5722 u38 38) u102 102) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z7337,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u126 Z3304 126),(R Z4719 u127 127)⟩,⟨⟨(R Z940 u20 20),Z5838,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2061,(R (R Z7759 u28 28) u108 108),Z2061,Z2061⟩,Z3545,(R (R Z4897 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5007 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6714,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R (R Z2264 u12 12) u42 42),Z3620⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5365 u38 38) u102 102) u109 109),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1196,(R Z6884 u74 74),Z1196,Z1196⟩,(R u116 Z2649 116),Z3881⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5607 u38 38) u102 102) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z7102 u74 74),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R (R Z2902 u54 54) u64 64),(R (R (R Z4521 u38 38) u102 102) u109 109)⟩,⟨⟨Z797,(R (R (R Z5742 u38 38) u102 102) u127 127),Z797,Z797⟩,⟨Z1825,(R (R Z7527 u28 28) u108 108),Z1825,Z1825⟩,Z3373,(R Z4796 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5210,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1064 93),Z6748,(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2417,Z3716⟩,⟨⟨(R u71 Z321 71),Z5436,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),Z6911,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u116 (R u84 Z2712 84) 116),(R (R (R Z4006 u12 12) u38 38) u102 102)⟩,⟨⟨Z653,(R (R (R Z5655 u38 38) u102 102) u109 109),Z653,Z653⟩,⟨(R Z1579 u29 29),(R Z7198 u108 108),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u57 Z3020 57),(R (R Z4544 u38 38) u102 102)⟩,⟨⟨(R u65 Z849 65),(R (R Z5794 u107 107) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1921 u102 102) u109 109),Z7613,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,Z3427,(R Z4845 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5266 u38 38) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,Z6800,Z1110,Z1110⟩,Z2463,Z3784⟩,⟨⟨(R u7 Z339 7),(R (R Z5460 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1375,Z6976,Z1375,Z1375⟩,(R u126 Z2800 126),(R Z4221 u109 109)⟩,⟨⟨(R u7 Z713 7),(R Z5692 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,Z7273,Z1644,Z1644⟩,(R u126 Z3201 126),Z4649⟩,⟨⟨(R u84 Z902 84),(R Z5820 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2013 71),(R Z7723 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3503,(R (R Z4873 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5316 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6843 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2518 57),Z3833⟩,⟨⟨Z386,(R Z5498 u127 127),Z386,Z386⟩,⟨(R u84 Z1434 84),Z7024,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2843,(R Z4367 u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5726 u38 38) u102 102) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z7419 u108 108),Z1765,Z1765⟩,Z3317,(R (R Z4742 u12 12) u107 107)⟩,⟨⟨(R u84 Z945 84),(R Z5846 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2077 u102 102),(R (R Z7765 u28 28) u108 108),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3550,(R Z4928 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5011 u38 38) u102 102) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6725,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R (R Z2321 u41 41) u61 61),Z3645⟩,⟨⟨(R u7 Z305 7),(R (R Z5370 u38 38) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1205 u20 20),(R Z6888 u74 74),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u116 Z2694 116),Z3886⟩,⟨⟨Z580,(R Z5625 u109 109),Z580,Z580⟩,⟨(R u126 Z1541 126),(R Z7123 u74 74),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 Z2910 116),(R (R Z4527 u38 38) u102 102)⟩,⟨⟨Z803,(R (R (R Z5746 u38 38) u102 102) u127 127),Z803,Z803⟩,⟨(R u98 Z1845 98),(R Z7557 u108 108),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3382,(R (R (R Z4827 u12 12) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5236 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z6754 u28 28),Z1077,Z1077⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3733⟩,⟨⟨(R u71 Z327 71),(R Z5445 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6926,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2735,(R Z4039 u12 12)⟩,⟨⟨Z663,(R (R Z5659 u38 38) u102 102),Z663,Z663⟩,⟨Z1585,Z7220,Z1585,Z1585⟩,(R u57 Z3030 57),(R (R (R Z4552 u38 38) u102 102) u127 127)⟩,⟨⟨Z873,(R Z5798 u107 107),Z873,Z873⟩,⟨(R u7 Z1984 7),(R Z7627 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3443,(R (R (R (R Z4851 u12 12) u38 38) u102 102) u109 109)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5284 u107 107) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1119,Z6811,Z1119,Z1119⟩,(R Z2479 u64 64),Z3801⟩,⟨⟨(R u7 Z343 7),(R (R Z5473 u107 107) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z6988 u108 108),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,(R u126 Z2813 126),Z4243⟩,⟨⟨(R u7 Z720 7),Z5702,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1653,(R Z7279 u108 108),Z1653,Z1653⟩,Z3231,(R Z4671 u127 127)⟩,⟨⟨Z908,(R Z5825 u109 109),Z908,Z908⟩,⟨(R u71 Z2021 71),(R (R Z7737 u28 28) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3519,(R Z4884 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5343 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z6849,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3854⟩,⟨⟨(R Z461 u12 12),Z5591,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1438 84),(R Z7033 u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2863,(R Z4440 u109 109)⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5730 u38 38) u102 102) u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,Z7437,Z1773,Z1773⟩,Z3326,(R Z4748 u12 12)⟩,⟨⟨(R u84 Z998 84),Z5854,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2081,(R Z7787 u108 108),Z2081,Z2081⟩,Z3568,(R (R Z4980 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5044,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1044 u29 29),(R Z6732 u74 74),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2401,Z3656⟩,⟨⟨(R u7 Z310 7),(R (R Z5389 u107 107) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1219 84),(R Z6892 u74 74),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u116 (R u84 Z2702 84) 116),(R (R Z3930 u38 38) u102 102)⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z5629 u109 109),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨(R u126 Z1546 126),(R Z7153 u74 74),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 Z2921 116),(R (R Z4531 u38 38) u102 102)⟩,⟨⟨Z808,(R (R Z5750 u38 38) u102 102),Z808,Z808⟩,⟨(R u116 (R u98 Z1856 98) 116),Z7585,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,Z3388,(R Z4833 u12 12)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5250 u109 109),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6760 u108 108),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2452 u107 107) u127 127),Z3762⟩,⟨⟨(R u71 Z331 71),Z5450,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,Z6939,Z1341,Z1341⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4077 u38 38) u102 102)⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z5673 u107 107),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1606,Z7245,Z1606,Z1606⟩,(R u57 Z3034 57),(R Z4602 u107 107)⟩,⟨⟨(R Z885 u20 20),(R Z5804 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z7648 u28 28) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3470,(R (R (R Z4855 u12 12) u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5288 u109 109),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1125,Z6823,Z1125,Z1125⟩,Z2500,Z3823⟩,⟨⟨(R u71 Z363 71),(R Z5481 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1425 84),Z7002,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2826,(R (R Z4271 u38 38) u102 102)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1657,Z7300,Z1657,Z1657⟩,(R (R Z3235 u61 61) u64 64),Z4683⟩,⟨⟨Z917,(R (R Z5831 u109 109) u127 127),Z917,Z917⟩,⟨Z2047,(R (R Z7750 u28 28) u108 108),Z2047,Z2047⟩,Z3528,(R Z4890 u12 12)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5349,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1163 71),Z6855,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u116 (R u98 Z2602 98) 116),Z3861⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1476 93),(R Z7063 u74 74),(R u93 Z1476 93),(R u93 Z1476 93)⟩,Z2874,(R Z4478 u107 107)⟩,⟨⟨(R Z783 u12 12),(R (R Z5734 u38 38) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,(R (R Z7449 u28 28) u108 108),Z1791,Z1791⟩,Z3341,(R (R (R Z4773 u12 12) u38 38) u102 102)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5864,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2198,(R Z7827 u108 108),Z2198,Z2198⟩,Z3579,Z4996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5004 u38 38) u102 102) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5871 u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2248,(R Z7845 u108 108),Z2248,Z2248⟩,Z3616⟩,⟨⟨Z294,Z5360,Z294,Z294⟩,⟨(R u71 Z1174 71),(R Z6874 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2635 u52 52),Z3868⟩,⟨⟨(R Z540 u73 73),(R (R Z5604 u38 38) u102 102),(R Z540 u73 73),(R Z540 u73 73)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z7090 u74 74),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2888,Z4502⟩,⟨⟨Z794,(R (R Z5739 u38 38) u102 102),Z794,Z794⟩,⟨(R (R Z1817 u97 97) u107 107),(R Z7491 u28 28),(R (R Z1817 u97 97) u107 107),(R (R Z1817 u97 97) u107 107)⟩,Z3357,(R (R (R Z4788 u12 12) u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),(R (R Z5197 u38 38) u102 102),(R (R (R u65 Z34 65) u73 73) u97 97),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨(R u93 Z1054 93),(R (R Z6744 u74 74) u108 108),(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2413,Z3690⟩,⟨⟨(R u71 Z318 71),Z5431,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1226 84),(R Z6898 u74 74),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u116 (R u84 Z2708 84) 116),(R Z3990 u12 12)⟩,⟨⟨(R u93 Z628 93),Z5643,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1563,Z7181,Z1563,Z1563⟩,(R u57 Z2946 57),(R (R Z4540 u38 38) u102 102)⟩,⟨⟨(R u1 Z817 1),(R (R Z5791 u107 107) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u38 38),(R (R Z7593 u28 28) u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3422,(R Z4842 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5261 u38 38) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R Z6783 u28 28),Z1106,Z1106⟩,(R u46 Z2458 46),Z3778⟩,⟨⟨(R u7 Z336 7),(R (R Z5457 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),Z6964,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2769 u125 125),(R (R Z4210 u38 38) u102 102)⟩,⟨⟨Z705,(R Z5683 u109 109),Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7258,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4628 u109 109)⟩,⟨⟨Z897,(R Z5817 u109 109),Z897,Z897⟩,⟨(R u71 Z2007 71),Z7713,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3498,(R (R Z4869 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5302 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z6838,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2506 u108 108) u110 110),Z3829⟩,⟨⟨(R u71 Z368 71),Z5489,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1430,Z7019,Z1430,Z1430⟩,Z2836,(R (R Z4327 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z7407 u108 108),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u126 Z3305 126),(R Z4736 u12 12)⟩,⟨⟨(R Z942 u20 20),Z5839,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2064,(R Z7760 u28 28),Z2064,Z2064⟩,Z3546,(R Z4899 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5008 u38 38) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1013 84),Z6715,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u46 Z2297 46),Z3627⟩,⟨⟨(R u7 Z302 7),(R (R Z5366 u38 38) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1197,(R Z6885 u74 74),Z1197,Z1197⟩,Z2658,Z3882⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R (R Z5617 u107 107) u109 109),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7103 u74 74) u108 108),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4523 u38 38) u102 102) u109 109)⟩,⟨⟨Z799,(R (R Z5743 u38 38) u102 102),Z799,Z799⟩,⟨Z1827,(R Z7528 u28 28),Z1827,Z1827⟩,Z3375,(R (R Z4798 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5213 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1067 93),Z6749,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2418,Z3725⟩,⟨⟨(R u71 Z322 71),Z5437,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,(R Z6913 u108 108),Z1288,Z1288⟩,(R u116 Z2713 116),(R (R (R Z4007 u12 12) u38 38) u102 102)⟩,⟨⟨Z654,(R (R Z5656 u38 38) u102 102),Z654,Z654⟩,⟨(R u93 Z1580 93),Z7208,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z3021 57),(R (R Z4546 u38 38) u102 102)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R Z5795 u107 107) u109 109) u127 127),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u109 109),(R Z7614 u108 108),(R (R (R Z1922 u97 97) u102 102) u109 109),(R (R (R Z1922 u97 97) u102 102) u109 109)⟩,Z3428,(R Z4846 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R Z6802 u108 108),Z1112,Z1112⟩,(R u46 Z2467 46),Z3786⟩,⟨⟨(R u7 Z340 7),(R (R Z5461 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1388 u89 89),(R Z6982 u28 28),(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u126 Z2803 126),Z4227⟩,⟨⟨(R u7 Z714 7),Z5698,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z7274 u108 108),Z1646,Z1646⟩,(R u126 Z3203 126),Z4654⟩,⟨⟨(R u84 Z903 84),(R Z5821 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2016 71),(R Z7727 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3505,(R (R (R Z4875 u12 12) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5319 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2524 57),Z3835⟩,⟨⟨(R u1 Z389 1),(R Z5502 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1435 84),Z7026,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2848,(R (R Z4427 u38 38) u102 102)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5727 u38 38) u102 102) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1767,Z7427,Z1767,Z1767⟩,Z3318,(R Z4745 u12 12)⟩,⟨⟨(R u84 Z952 84),Z5847,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2078 u102 102),Z7777,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3563,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5024 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1017 84),Z6726,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u62 (R u46 Z2351 46) 62),Z3647⟩,⟨⟨(R u7 Z306 7),(R (R Z5371 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1209 84),(R Z6889 u74 74),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u116 (R u84 Z2696 84) 116),(R Z3895 u12 12)⟩,⟨⟨(R Z593 u74 74),(R Z5626 u109 109),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u126 Z1542 126),(R (R Z7124 u74 74) u108 108),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2914,(R (R Z4528 u38 38) u102 102)⟩,⟨⟨Z805,(R (R Z5747 u38 38) u102 102),Z805,Z805⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z7561 u108 108),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,Z3384,(R (R Z4829 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5239 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,Z6757,Z1079,Z1079⟩,(R (R Z2449 u107 107) u109 109),Z3752⟩,⟨⟨(R u71 Z328 71),Z5447,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6927,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R (R Z2740 u54 54) u61 61),(R Z4042 u12 12)⟩,⟨⟨(R u46 Z665 46),(R (R Z5660 u38 38) u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u93 Z1590 93),(R Z7223 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u57 Z3031 57),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨Z881,(R Z5799 u107 107),Z881,Z881⟩,⟨(R u7 Z1986 7),Z7636,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3445,(R (R (R Z4852 u12 12) u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5285 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1121,Z6812,Z1121,Z1121⟩,Z2488,Z3803⟩,⟨⟨(R u7 Z344 7),(R Z5475 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z6994 u28 28),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,(R u126 Z2816 126),(R Z4251 u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z5704 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1654,(R Z7283 u108 108),Z1654,Z1654⟩,(R (R Z3232 u61 61) u64 64),Z4679⟩,⟨⟨Z909,(R (R Z5827 u109 109) u127 127),Z909,Z909⟩,⟨(R u71 Z2022 71),(R Z7738 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3521,(R Z4885 u12 12)⟩⟩,⟨⟨⟨Z247,(R Z5344 u109 109),Z247,Z247⟩,⟨(R u7 Z1148 7),Z6850,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2585 u34 34) u54 54) u58 58),Z3858⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z5593,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1439,(R Z7046 u74 74),Z1439,Z1439⟩,Z2864,Z4445⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z5731 u38 38) u102 102) u109 109) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1787,(R Z7440 u108 108),Z1787,Z1787⟩,Z3333,(R (R Z4750 u12 12) u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5856 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z2082 u102 102),(R Z7791 u108 108),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3570,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5046 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R Z6733 u74 74),Z1046,Z1046⟩,Z2402,Z3661⟩,⟨⟨(R u7 Z314 7),(R Z5392 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1220 84),(R Z6894 u74 74),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u116 Z2703 116),(R Z3939 u107 107)⟩,⟨⟨(R Z597 u108 108),Z5632,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1553,(R (R Z7154 u74 74) u108 108),Z1553,Z1553⟩,(R u116 Z2923 116),(R (R Z4532 u38 38) u102 102)⟩,⟨⟨Z809,(R (R (R Z5751 u38 38) u102 102) u127 127),Z809,Z809⟩,⟨(R u98 Z1857 98),(R Z7588 u28 28),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3412,(R Z4834 u12 12)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5251,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6761,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),Z3763⟩,⟨⟨(R u71 Z332 71),Z5451,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1353,Z6940,Z1353,Z1353⟩,Z2755,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R Z5676 u107 107),(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨Z1614,(R Z7250 u28 28),Z1614,Z1614⟩,Z3071,(R Z4610 u107 107)⟩,⟨⟨(R Z887 u20 20),(R (R Z5806 u107 107) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1993 7),(R Z7690 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3471,(R (R (R Z4856 u12 12) u38 38) u102 102)⟩⟩,⟨⟨⟨Z185,(R Z5289 u109 109),Z185,Z185⟩,⟨Z1126,Z6830,Z1126,Z1126⟩,(R (R Z2501 u108 108) u110 110),Z3825⟩,⟨⟨(R u71 Z364 71),(R Z5482 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1426,Z7003,Z1426,Z1426⟩,Z2827,(R Z4278 u107 107)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1658,Z7302,Z1658,Z1658⟩,(R u126 Z3301 126),(R Z4690 u127 127)⟩,⟨⟨Z928,(R Z5832 u109 109),Z928,Z928⟩,⟨(R Z2052 u38 38),(R Z7751 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3530,(R Z4891 u12 12)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z5352 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1165 71),Z6863,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2613,Z3862⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5600 u38 38) u102 102) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1481 93),(R (R Z7064 u74 74) u108 108),(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R Z2875 u127 127),(R Z4483 u109 109)⟩,⟨⟨(R Z784 u12 12),(R (R Z5735 u38 38) u102 102),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1813 u97 97) u107 107),(R Z7450 u28 28),(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩,Z3351,(R (R Z4775 u12 12) u107 107)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5865 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2207,(R Z7829 u108 108),Z2207,Z2207⟩,Z3610,Z4998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5005 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1010 84),(R Z5872 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2250,Z3617⟩,⟨⟨(R Z295 u102 102),(R Z5362 u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),Z6875,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u116 Z2645 116),Z3875⟩,⟨⟨(R (R Z541 u73 73) u107 107),(R (R Z5605 u38 38) u102 102),(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z7097 u28 28) u74 74),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4503⟩,⟨⟨Z795,(R (R Z5740 u38 38) u102 102),Z795,Z795⟩,⟨Z1818,(R Z7524 u28 28),Z1818,Z1818⟩,Z3359,(R (R Z4790 u12 12) u107 107)⟩⟩,⟨⟨⟨Z35,(R Z5200 u109 109),Z35,Z35⟩,⟨Z1056,(R Z6745 u74 74),Z1056,Z1056⟩,Z2414,Z3691⟩,⟨⟨(R u71 Z319 71),(R (R Z5432 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,(R Z6900 u74 74),Z1232,Z1232⟩,(R u116 (R u84 Z2710 84) 116),(R Z3991 u12 12)⟩,⟨⟨(R (R Z647 u73 73) u109 109),Z5647,(R (R Z647 u73 73) u109 109),(R (R Z647 u73 73) u109 109)⟩,⟨(R Z1574 u29 29),(R Z7184 u108 108),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),(R (R Z4542 u38 38) u102 102)⟩,⟨⟨(R u1 Z823 1),(R (R Z5792 u107 107) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1894 u38 38),(R Z7594 u28 28),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3424,(R Z4843 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5262 u38 38) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z6789 u108 108),Z1108,Z1108⟩,Z2459,Z3780⟩,⟨⟨(R u7 Z337 7),(R (R Z5458 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z6967 u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2770 u113 113) u125 125),(R (R Z4211 u38 38) u102 102)⟩,⟨⟨(R u7 Z707 7),(R Z5684 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R Z7261 u108 108),Z1637,Z1637⟩,(R u116 Z3115 116),(R Z4634 u109 109)⟩,⟨⟨Z899,(R Z5818 u109 109),Z899,Z899⟩,⟨(R u71 Z2010 71),(R Z7714 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3500,(R (R Z4870 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5303,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z6841 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2509 57),Z3830⟩,⟨⟨(R u71 Z369 71),Z5491,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1431 84),Z7022,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2838,(R Z4338 u109 109)⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5724 u38 38) u102 102) u107 107) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z7413 u28 28),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,(R u126 Z3306 126),(R Z4738 u12 12)⟩,⟨⟨Z943,Z5840,Z943,Z943⟩,⟨Z2073,(R Z7762 u28 28),Z2073,Z2073⟩,Z3547,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5009 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6716,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u46 Z2304 46),Z3642⟩,⟨⟨(R u7 Z303 7),(R (R Z5367 u38 38) u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1202,(R Z6886 u74 74),Z1202,Z1202⟩,(R (R Z2665 u113 113) u123 123),Z3883⟩,⟨⟨Z577,(R Z5619 u107 107),Z577,Z577⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z7112 u74 74),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u116 Z2905 116),(R (R (R Z4524 u38 38) u102 102) u109 109)⟩,⟨⟨Z800,(R (R Z5744 u38 38) u102 102),Z800,Z800⟩,⟨Z1836,Z7547,Z1836,Z1836⟩,Z3378,(R (R (R Z4802 u12 12) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5214 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,Z6750,Z1072,Z1072⟩,Z2423,Z3729⟩,⟨⟨(R u71 Z325 71),Z5440,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6914,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2719,(R (R Z4014 u12 12) u107 107)⟩,⟨⟨(R u46 Z656 46),(R (R Z5657 u38 38) u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u93 Z1581 93),Z7212,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u57 Z3022 57),(R (R Z4547 u38 38) u102 102)⟩,⟨⟨Z864,(R Z5796 u107 107),Z864,Z864⟩,⟨Z1977,Z7615,Z1977,Z1977⟩,Z3430,(R (R Z4848 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5277 u107 107) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z6803,Z1114,Z1114⟩,(R u46 Z2469 46),Z3787⟩,⟨⟨(R u7 Z341 7),(R (R Z5462 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1389 u89 89) u123 123),Z6985,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,(R u126 Z2807 126),Z4231⟩,⟨⟨(R u7 Z716 7),Z5699,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z7275,Z1649,Z1649⟩,(R u126 Z3208 126),Z4663⟩,⟨⟨(R u84 Z904 84),(R Z5823 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2018 71),(R Z7734 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3506,(R (R Z4877 u12 12) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5340,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z6845 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2560,Z3837⟩,⟨⟨(R u1 Z392 1),(R (R Z5587 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1436,(R Z7027 u108 108),Z1436,Z1436⟩,Z2854,(R (R Z4428 u38 38) u102 102)⟩,⟨⟨Z758,(R (R (R Z5728 u38 38) u102 102) u109 109),Z758,Z758⟩,⟨Z1770,Z7428,Z1770,Z1770⟩,Z3319,(R Z4746 u12 12)⟩,⟨⟨Z969,(R Z5851 u127 127),Z969,Z969⟩,⟨(R Z2079 u102 102),(R Z7778 u108 108),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3564,(R (R Z4941 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5037,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z6727 u108 108),Z1023,Z1023⟩,(R u62 (R u46 Z2358 46) 62),Z3649⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5372 u38 38) u102 102) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1210,(R Z6890 u74 74),Z1210,Z1210⟩,(R u116 (R u84 Z2699 84) 116),Z3915⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z5627 u109 109),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u126 Z1544 126),(R (R Z7130 u28 28) u74 74),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u116 Z2916 116),(R (R Z4529 u38 38) u102 102)⟩,⟨⟨Z806,(R (R Z5748 u38 38) u102 102),Z806,Z806⟩,⟨(R u98 Z1848 98),(R Z7568 u28 28),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3385,(R (R Z4830 u12 12) u109 109)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5241,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1082,Z6758,Z1082,Z1082⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3756⟩,⟨⟨(R u71 Z329 71),Z5448,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1337 u74 74) u89 89) u122 122),(R Z6928 u108 108),(R (R (R Z1337 u74 74) u89 89) u122 122),(R (R (R Z1337 u74 74) u89 89) u122 122)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4047 u12 12) u127 127)⟩,⟨⟨Z680,(R (R Z5661 u38 38) u102 102),Z680,Z680⟩,⟨(R u93 Z1591 93),Z7241,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u57 Z3032 57),(R Z4594 u107 107)⟩,⟨⟨Z882,(R Z5800 u107 107),Z882,Z882⟩,⟨(R u7 Z1987 7),(R Z7645 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3446,(R (R (R Z4853 u12 12) u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5286 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1123,(R Z6814 u108 108),Z1123,Z1123⟩,Z2489,Z3805⟩,⟨⟨(R u71 Z361 71),(R Z5478 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1421,(R Z6996 u28 28),Z1421,Z1421⟩,(R Z2821 u102 102),Z4255⟩,⟨⟨(R u7 Z723 7),(R Z5706 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1655,(R Z7287 u108 108),Z1655,Z1655⟩,(R (R Z3233 u61 61) u64 64),Z4681⟩,⟨⟨Z910,(R Z5828 u109 109),Z910,Z910⟩,⟨(R u71 Z2023 71),(R Z7748 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3524,(R (R Z4888 u12 12) u127 127)⟩⟩,⟨⟨⟨Z268,Z5346,Z268,Z268⟩,⟨(R u7 Z1149 7),Z6851,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z3859⟩,⟨⟨Z493,Z5594,Z493,Z493⟩,⟨(R u84 Z1440 84),(R (R Z7049 u74 74) u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R Z2872 u127 127),Z4462⟩,⟨⟨(R Z781 u12 12),(R (R Z5732 u38 38) u102 102),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1788,(R Z7446 u28 28),Z1788,Z1788⟩,Z3335,(R Z4769 u12 12)⟩,⟨⟨(R u84 Z1001 84),(R Z5861 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2194,(R Z7823 u108 108),Z2194,Z2194⟩,Z3572,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5050 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1047 u29 29),(R Z6735 u74 74),(R Z1047 u29 29),(R Z1047 u29 29)⟩,Z2404,Z3663⟩,⟨⟨(R u7 Z315 7),(R Z5394 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1221 84),(R Z6895 u74 74),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u116 (R u84 Z2705 84) 116),(R Z3974 u12 12)⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z5633,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨Z1559,(R Z7155 u74 74),Z1559,Z1559⟩,Z2924,(R (R Z4534 u38 38) u102 102)⟩,⟨⟨Z810,(R (R (R Z5752 u38 38) u102 102) u127 127),Z810,Z810⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z7590 u28 28),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,Z3413,(R (R Z4837 u12 12) u127 127)⟩⟩,⟨⟨⟨Z88,Z5254,Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),Z6764,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2454,Z3764⟩,⟨⟨(R u71 Z333 71),(R Z5453 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1355,Z6941,Z1355,Z1355⟩,Z2761,(R Z4086 u107 107)⟩,⟨⟨(R Z702 u110 110),(R Z5677 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7252 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4614 u107 107)⟩,⟨⟨(R u84 Z891 84),(R (R Z5810 u107 107) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1995 7),(R Z7692 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3472,(R (R (R Z4857 u12 12) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5293,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1127,Z6832,Z1127,Z1127⟩,(R (R Z2502 u108 108) u110 110),Z3826⟩,⟨⟨(R u71 Z365 71),(R Z5483 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1427,Z7016,Z1427,Z1427⟩,Z2830,(R Z4284 u109 109)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z7303 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3302 126),(R Z4691 u127 127)⟩,⟨⟨Z935,(R (R Z5836 u109 109) u127 127),Z935,Z935⟩,⟨(R Z2053 u38 38),(R Z7753 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3531,(R (R Z4893 u12 12) u127 127)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5355 u109 109),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u71 Z1167 71),Z6864,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2626,Z3863⟩,⟨⟨(R Z518 u12 12),(R (R Z5601 u38 38) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1487 93),(R Z7075 u74 74),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2876 u127 127),Z4485⟩,⟨⟨Z785,(R (R Z5736 u38 38) u102 102),Z785,Z785⟩,⟨(R Z1814 u97 97),(R Z7452 u28 28),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z3352,(R Z4779 u12 12)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5866,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z2210 u41 41),Z7831,(R Z2210 u41 41),(R Z2210 u41 41)⟩,Z3611,Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5006 u38 38) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z6713 u74 74),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2259,Z3619⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5364 u38 38) u102 102) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1182,(R Z6878 u108 108),Z1182,Z1182⟩,(R u116 Z2646 116),Z3880⟩,⟨⟨(R (R Z543 u73 73) u107 107),(R (R Z5606 u38 38) u102 102),(R (R Z543 u73 73) u107 107),(R (R Z543 u73 73) u107 107)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7100 u74 74),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4519 u38 38) u102 102) u107 107)⟩,⟨⟨Z796,(R (R Z5741 u38 38) u102 102),Z796,Z796⟩,⟨Z1823,(R Z7526 u28 28),Z1823,Z1823⟩,Z3372,(R Z4794 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5202,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1058 93),(R Z6747 u74 74),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2415,Z3696⟩,⟨⟨(R u71 Z320 71),(R Z5434 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z6910,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u116 (R u84 Z2711 84) 116),(R Z4002 u12 12)⟩,⟨⟨Z652,(R (R (R Z5654 u38 38) u102 102) u107 107),Z652,Z652⟩,⟨(R Z1577 u29 29),Z7195,(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u57 Z3019 57),(R (R Z4543 u38 38) u102 102)⟩,⟨⟨(R u65 Z843 65),(R (R Z5793 u107 107) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1919 u97 97) u102 102) u109 109),(R Z7596 u28 28),(R (R (R Z1919 u97 97) u102 102) u109 109),(R (R (R Z1919 u97 97) u102 102) u109 109)⟩,Z3425,(R Z4844 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5264 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,Z6799,Z1109,Z1109⟩,Z2461,Z3783⟩,⟨⟨(R u7 Z338 7),(R (R Z5459 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,Z6975,Z1373,Z1373⟩,(R (R Z2771 u113 113) u125 125),(R (R Z4212 u38 38) u102 102)⟩,⟨⟨(R u7 Z710 7),Z5689,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z7262,Z1638,Z1638⟩,(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z4640 u109 109)⟩,⟨⟨(R u84 Z901 84),(R Z5819 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2012 71),Z7715,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3501,(R (R Z4872 u12 12) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5315,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6842 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2512 57),Z3832⟩,⟨⟨(R u71 Z370 71),(R Z5493 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1433,(R Z7023 u108 108),Z1433,Z1433⟩,Z2842,Z4359⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5725 u38 38) u102 102) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7416,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R Z3315 u127 127),(R Z4739 u12 12)⟩,⟨⟨(R u84 Z944 84),(R Z5842 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z2076,(R (R Z7763 u28 28) u108 108),Z2076,Z2076⟩,Z3548,(R (R Z4926 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5010 u38 38) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6724,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z2310,Z3644⟩,⟨⟨(R u7 Z304 7),(R (R Z5369 u38 38) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),(R Z6887 u74 74),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u116 Z2693 116),Z3884⟩,⟨⟨Z578,(R (R Z5624 u107 107) u127 127),Z578,Z578⟩,⟨(R u126 Z1539 126),(R Z7121 u74 74),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u116 Z2909 116),(R (R Z4525 u38 38) u102 102)⟩,⟨⟨Z802,(R (R Z5745 u38 38) u102 102),Z802,Z802⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z7548 u108 108),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,Z3380,(R Z4807 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5235,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z6753,Z1076,Z1076⟩,Z2426,Z3732⟩,⟨⟨(R u71 Z326 71),(R (R Z5443 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6925,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2732,(R Z4030 u12 12)⟩,⟨⟨Z657,(R (R Z5658 u38 38) u102 102),Z657,Z657⟩,⟨(R u93 Z1582 93),(R Z7217 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z3029 57),(R (R (R Z4551 u38 38) u102 102) u127 127)⟩,⟨⟨Z869,(R Z5797 u107 107),Z869,Z869⟩,⟨(R u7 Z1981 7),(R Z7623 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3441,(R (R (R (R Z4850 u12 12) u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5279 u107 107),Z141,Z141⟩,⟨Z1118,(R Z6808 u28 28),Z1118,Z1118⟩,Z2472,Z3789⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5463 u38 38) u102 102) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1390 u89 89) u123 123),Z6986,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,(R u126 Z2809 126),Z4239⟩,⟨⟨(R u7 Z719 7),(R Z5701 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1652,Z7277,Z1652,Z1652⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4666⟩,⟨⟨(R u84 Z906 84),(R Z5824 u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2019 71),(R Z7736 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3517,(R Z4883 u12 12)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5341 u38 38) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6847 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z3839⟩,⟨⟨(R u1 Z398 1),(R Z5589 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1437 84),(R Z7031 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2855,(R Z4434 u107 107)⟩,⟨⟨Z774,(R (R (R Z5729 u38 38) u102 102) u109 109),Z774,Z774⟩,⟨Z1771,(R Z7434 u28 28),Z1771,Z1771⟩,Z3321,(R Z4747 u12 12)⟩,⟨⟨(R u84 Z997 84),(R Z5852 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2080 u102 102),Z7779,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3566,(R (R Z4955 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5043,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1030,(R Z6731 u74 74),Z1030,Z1030⟩,(R u62 (R u46 Z2364 46) 62),Z3651⟩,⟨⟨(R u7 Z309 7),(R Z5384 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1213 84),(R (R Z6891 u28 28) u74 74),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u116 (R u84 Z2701 84) 116),Z3927⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z5628 u109 109),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u126 Z1545 126),(R (R (R Z7133 u28 28) u74 74) u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2920,(R (R Z4530 u38 38) u102 102)⟩,⟨⟨Z807,(R (R (R Z5749 u38 38) u102 102) u127 127),Z807,Z807⟩,⟨(R u116 Z1850 116),(R Z7578 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3386,(R Z4832 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5247 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,Z6759,Z1088,Z1088⟩,(R (R Z2451 u109 109) u127 127),Z3757⟩,⟨⟨(R u71 Z330 71),Z5449,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1339 u74 74) u89 89) u122 122),(R Z6936 u28 28),(R (R (R Z1339 u74 74) u89 89) u122 122),(R (R (R Z1339 u74 74) u89 89) u122 122)⟩,(R (R Z2743 u54 54) u61 61),Z4076⟩,⟨⟨Z692,(R (R (R Z5662 u38 38) u102 102) u127 127),Z692,Z692⟩,⟨(R Z1604 u127 127),(R Z7244 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z3033 57),(R Z4598 u107 107)⟩,⟨⟨Z884,(R (R Z5801 u107 107) u127 127),Z884,Z884⟩,⟨(R u7 Z1990 7),(R Z7647 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3469,(R (R (R Z4854 u12 12) u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5287 u109 109),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1124,Z6822,Z1124,Z1124⟩,Z2490,Z3806⟩,⟨⟨(R u71 Z362 71),(R (R Z5480 u107 107) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1422 84),(R (R Z6997 u28 28) u108 108),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2825,(R (R Z4269 u38 38) u102 102)⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5717 u38 38) u102 102) u107 107) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1656,(R Z7289 u108 108),Z1656,Z1656⟩,(R (R Z3234 u61 61) u64 64),Z4682⟩,⟨⟨Z915,(R Z5829 u109 109),Z915,Z915⟩,⟨Z2030,(R Z7749 u28 28),Z2030,Z2030⟩,Z3527,(R Z4889 u12 12)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5347,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1158 71),(R Z6852 u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u116 (R u98 Z2598 98) 116),Z3860⟩,⟨⟨Z512,(R Z5597 u127 127),Z512,Z512⟩,⟨Z1443,(R Z7061 u74 74),Z1443,Z1443⟩,(R Z2873 u127 127),(R (R Z4470 u38 38) u102 102)⟩,⟨⟨Z782,(R (R Z5733 u38 38) u102 102),Z782,Z782⟩,⟨Z1790,(R Z7448 u28 28),Z1790,Z1790⟩,Z3339,(R Z4772 u12 12)⟩,⟨⟨(R u84 Z1002 84),Z5863,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2196,Z7824,Z2196,Z2196⟩,Z3575,(R (R Z4991 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5055 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u29 29),(R Z6741 u74 74),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2407,Z3665⟩,⟨⟨(R u7 Z316 7),(R Z5402 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R Z6896 u74 74),Z1222,Z1222⟩,(R u116 Z2706 116),(R Z3982 u12 12)⟩,⟨⟨(R Z620 u29 29),Z5635,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1560,(R (R Z7163 u74 74) u108 108),Z1560,Z1560⟩,(R u57 Z2939 57),(R (R Z4535 u38 38) u102 102)⟩,⟨⟨Z811,(R (R Z5789 u107 107) u109 109),Z811,Z811⟩,⟨Z1871,(R Z7591 u28 28),Z1871,Z1871⟩,Z3415,(R (R (R Z4838 u12 12) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5257 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6772,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u46 Z2455 46),Z3775⟩,⟨⟨Z334,(R (R (R Z5455 u38 38) u102 102) u107 107),Z334,Z334⟩,⟨Z1358,(R Z6942 u108 108),Z1358,Z1358⟩,(R (R Z2766 u113 113) u125 125),Z4195⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R (R Z5679 u107 107) u127 127),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7253 u28 28) u108 108),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R Z5815 u107 107) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1996 7),(R (R Z7693 u28 28) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3489,(R (R (R (R Z4858 u12 12) u38 38) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5297 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1128,Z6833,Z1128,Z1128⟩,(R (R Z2503 u108 108) u110 110),Z3827⟩,⟨⟨(R u71 Z366 71),(R Z5484 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1428 84),Z7017,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2833,Z4303⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1680 u34 34) u41 41),(R Z7322 u28 28),(R (R Z1680 u34 34) u41 41),(R (R Z1680 u34 34) u41 41)⟩,(R u126 Z3303 126),Z4711⟩,⟨⟨(R Z938 u20 20),(R (R Z5837 u109 109) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2055,(R (R Z7755 u28 28) u108 108),Z2055,Z2055⟩,Z3534,(R Z4895 u12 12)⟩⟩,⟨⟨⟨Z287,Z5356,Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z6865 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2632,Z3864⟩,⟨⟨Z519,(R (R Z5602 u38 38) u102 102),Z519,Z519⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z7077 u74 74),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,(R Z2877 u127 127),Z4490⟩,⟨⟨Z788,(R (R (R Z5737 u38 38) u102 102) u127 127),Z788,Z788⟩,⟨(R (R Z1815 u97 97) u107 107),Z7454,(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,Z3353,(R Z4784 u12 12)⟩,⟨⟨(R u84 Z1007 84),(R Z5868 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2212 u41 41),(R Z7837 u108 108),(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3613,(R Z5001 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20660 ok20660)
