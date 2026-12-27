import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s39187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 107764488273988) (lf 57349)) (node (lf 88521223348365) (lf 13422878792) (lf 88521223348365) (lf 88521223348365)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 1044923083875680268) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 9740205143286557491204) (lf 3162411) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12013854883) (lf 810731501582188568) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389089) (lf 9150566950839874437184) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474179749) (lf 1044923084546768918) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288473609) (lf 3391835) (lf 3288473609) (lf 3288473609)) (node (lf 828759099600830600) (lf 7379508363183486566428) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127007083520195) (lf 131956831289446) (lf 127007083520195) (lf 127007083520195)) (node (lf 129207851638955) (lf 8191246166121964421146) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517546408279848181766) (lf 774704900767711243) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737416605713) (lf 8855256905078282829868) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 891813890416492552) (lf 1695823) (lf 1695823)) (node (lf 141303419117745) (lf 7305703377987562766374) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1335429) (lf 3293449) (lf 1071971072872398928) (lf 1335429)) (node (lf 10805829787) (lf 14630838362) (lf 10805829787) (lf 10805829787)) (node (lf 12953526455) (lf 8412616117599299239990) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 909828289194442764) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1269899) (lf 3424565) (lf 1269899) (lf 1269899)) (node (lf 99517413499043) (lf 8043645190834743672856) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570601027) (lf 119860189937736) (lf 5570601027) (lf 5570601027)) (node (lf 131407277777095) (lf 7305766419586253045782) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 3359083) (lf 1204243) (lf 1204243)) (node (lf 15772016811) (lf 7379562406379015110684) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 630578720528236552) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 7305676353091263610912) (lf 1957999) (lf 1957999))) (node (node (lf 18143619751945) (lf 11543085067) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766673) (lf 8486484153190006341676) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 7453376393276635529224) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7453376409769309945894) (lf 1859795) (lf 1859795)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 999903577189843006) (lf 2483101701)) (node (lf 35736342732825) (lf 15704342539) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819259563) (lf 126456051843126) (lf 12819259563) (lf 12819259563)) (node (lf 122610177917086) (lf 936825694213242892) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 6346382602072256233604) (lf 3522881) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56628540203047) (lf 1053925882802651160) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530236715013) (lf 8855491107652069310536) (lf 55530236715013) (lf 55530236715013)) (node (lf 132506789404901) (lf 127553415872534) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1220629) (lf 3424627) (lf 1220629) (lf 1220629)) (node (lf 97318390243469) (lf 1035913683047989276) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 1044917586049024008) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927727) (lf 1044943975939096608) (lf 7449927727) (lf 7449927727))) (node (node (lf 720660063086346376) (lf 900819985864507403) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148170915) (lf 819754093999734836) (lf 12148170915) (lf 12148170915)) (node (lf 16174948497) (lf 5534689831825006821388) (lf 16174948497) (lf 16174948497)) (node (lf 16712130743) (lf 101166478983210) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 999907975236354118) (lf 13221666949)) (node (lf 725166411895472272) (lf 6715317487938654404632) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4228309023) (lf 8412616123096857378880) (lf 4228309023) (lf 4228309023)) (node (lf 15369789603) (lf 891794095985967124) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302667) (lf 3195211) (lf 1302667) (lf 1302667)) (node (lf 12416589991) (lf 9150620972045170425880) (lf 12416589991) (lf 12416589991)) (node (lf 125907571875973) (lf 1117021358502264918) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712081641) (lf 8191102050933888303130) (lf 16712081641) (lf 16712081641))) (node (node (lf 99516071190661) (lf 3441023) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 9150638988642703196188) (lf 7449600047) (lf 7449600047)) (node (lf 120410416439491) (lf 7674584199774221926408) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856716849) (lf 936849888569327652) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14698143899) (lf 105558888153099) (lf 14698143899) (lf 14698143899)) (node (lf 828761849185206420) (lf 8412616116499787612212) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14094467220) (lf 8781316788803793485836) (lf 14094467220) (lf 14094467220)) (node (lf 140754200363192) (lf 7674737344151785357360) (lf 140754200363192) (lf 140754200363192))))) (node (node (node (node (lf 548869) (lf 3326211) (lf 909835988728627270) (lf 548869)) (node (lf 87971467526284) (lf 1053952271081603079) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015642742935) (lf 8855473082258443518004) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549304248486395928) (lf 7305658327697637818380) (lf 1549304248486395928) (lf 1549304248486395928))) (node (node (lf 13490004101) (lf 3309867) (lf 13490004101) (lf 13490004101)) (node (lf 8338730055520019054755) (lf 8486313005409049673752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744801) (lf 131954281152576) (lf 141300197744801) (lf 141300197744801)) (node (lf 1062977070777794724) (lf 7305658333195195957270) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 5436219409) (lf 3318163) (lf 5436219409) (lf 5436219409)) (node (lf 1044936280432230536) (lf 8412526031313100505116) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1035941177416278150) (lf 136355548954736) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1062978719843958954) (lf 999883785980543002) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 6715326495144419672198) (lf 10470088732) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11215908654132681342992) (lf 105564659515436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747535) (lf 127555697967112) (lf 7449747535) (lf 7449747535)) (node (lf 9445818464107209818288) (lf 891813892429758502) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1335431) (lf 3244301) (lf 127558248497246) (lf 1335431)) (node (lf 10671579287) (lf 1026940571136852058) (lf 10671579287) (lf 10671579287)) (node (lf 16711622839) (lf 9150485880549023481910) (lf 16711622839) (lf 16711622839)) (node (lf 120410617757850) (lf 127555697999884) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185285) (lf 8633941001194523066392) (lf 11611185285) (lf 11611185285)) (node (lf 13356277955) (lf 8855419050058031251528) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 7305793441184017317910) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812127763) (lf 3506539) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131685) (lf 8486367050803601473564) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 828743704423596040) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856929839) (lf 1044931881311010848) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10330573015638421454868) (lf 864790088797028363) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16174817457) (lf 128654404042796) (lf 16174817457) (lf 16174817457)) (node (lf 16040845519) (lf 1044943974328483848) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1044943976341749798) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 891820484265033796) (lf 4630618117)) (node (lf 10625473221738958618640) (lf 16644104312) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12752142506) (lf 8486529194683838267446) (lf 12752142506) (lf 12752142506)) (node (lf 122610177917086) (lf 828744804740546580) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 253963) (lf 3195205) (lf 253963) (lf 253963)) (node (lf 88859811120685952352403462) (lf 8634058094784834912280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 1035947767908483158) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 6125039693076896153626) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 29138736029701) (lf 3408249) (lf 29138736029701) (lf 29138736029701)) (node (lf 1062944631225090188) (lf 125354795368476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 58829174300739) (lf 7305604282303086018568) (lf 58829174300739) (lf 58829174300739)) (node (lf 132507192090799) (lf 127554086961184) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 828750302635262088) (lf 12214919222) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12282388627) (lf 8486322028001467220020) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 6124985642184786214924) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 7674737340853250474026) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 73735) (lf 3244321) (lf 8781650087062056714310) (lf 73735)) (node (lf 864779649611399312) (lf 8412417942723020161048) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12953575583) (lf 9150485886046581620800) (lf 12953575583) (lf 12953575583)) (node (lf 15772442819) (lf 127553281654804) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (node (lf 15637880999) (lf 6715389547731715719196) (lf 15637880999) (lf 15637880999)) (node (lf 15369543813) (lf 131956025983066) (lf 15369543813) (lf 15369543813)) (node (lf 1925227) (lf 828759098794573850) (lf 1925227) (lf 1925227))) (node (node (lf 10537312389) (lf 100064618266635) (lf 10537312389) (lf 10537312389)) (node (lf 16040468655) (lf 8043591158634331406380) (lf 16040468655) (lf 16040468655)) (node (lf 14027415749) (lf 7231871349203642138632) (lf 14027415749) (lf 14027415749)) (node (lf 202317723467824) (lf 1071957877390688292) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 18143888236565) (lf 12885426187) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638307680295) (lf 981883680853770292) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775721031) (lf 6125012663782550487052) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014640652382) (lf 999895880608448560) (lf 210014640652382) (lf 210014640652382))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 127556637884486) (lf 548875)) (node (lf 4228128799) (lf 1117002666804314123) (lf 4228128799) (lf 4228128799)) (node (lf 9076653869361651925158) (lf 105565330604086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586635) (lf 7453250294686092181516) (lf 6107586635) (lf 6107586635))) (node (node (lf 13490135177) (lf 3457325) (lf 13490135177) (lf 13490135177)) (node (lf 55528894341157) (lf 819738700836945944) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 8855464081656258527296) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808136231) (lf 7305703369191469744150) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940557) (lf 3391845) (lf 14026940557) (lf 14026940557)) (node (lf 90068884478223274941366282) (lf 7379517370382741323804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964805) (lf 8855491124144743727206) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941739) (lf 7305649331493499338784) (lf 1941739) (lf 1941739))) (node (node (lf 819742003734659206) (lf 1053928081825431563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106114751783085) (lf 8633977040986658373676) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 855758701897170952) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 999900283486847014) (lf 974899) (lf 974899)))) (node (node (node (lf 1597579) (lf 3211535) (lf 882809986475393086) (lf 1597579)) (node (lf 14966579351) (lf 1117012562409111563) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184565) (lf 1053942375477067830) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 1044939576550342668) (lf 1826911) (lf 1826911))) (node (node (lf 9731940485) (lf 3244351) (lf 9731940485) (lf 9731940485)) (node (lf 15369281669) (lf 109961363914776) (lf 15369281669) (lf 15369281669)) (node (lf 13624729795) (lf 131954818023496) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 7674737329858134196246) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (node (lf 1351106279510458404) (lf 900805693153017884) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 128106595147913) (lf 5682272789415183171592) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211023) (lf 101165807894560) (lf 7584211023) (lf 7584211023))) (node (node (lf 84122774184073) (lf 12080021515) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466419) (lf 8634103141776224976940) (lf 1466419) (lf 1466419)) (node (lf 1513254010252492816) (lf 8781559980984648679432) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 999890383050309670) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 1044949475913236548) (lf 9463472261)) (node (lf 10625612834976674545680) (lf 1053967666459263076) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 104465551409306) (lf 8855473083357955145782) (lf 104465551409306) (lf 104465551409306)) (node (lf 6778806339) (lf 7305631310497920057364) (lf 6778806339) (lf 6778806339))) (node (node (lf 647199) (lf 3162439) (lf 647199) (lf 647199)) (node (lf 12282355879) (lf 128653061865496) (lf 12282355879) (lf 12282355879)) (node (lf 1614019) (lf 15704342614) (lf 1614019) (lf 1614019)) (node (lf 16712016103) (lf 7453205266386399789082) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516071190675) (lf 3506553) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 136349911810076) (lf 3288719399) (lf 3288719399)) (node (lf 12175328519692063694858) (lf 8781343808202534502408) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407411994799) (lf 8781397866791225835556) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404368998033136959498) (lf 1026920777309929483) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 29140480991253) (lf 8043645206227906461748) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728707) (lf 7010429357724455305228) (lf 1728707) (lf 1728707)) (node (lf 141303956300009) (lf 891813893100847152) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1122439) (lf 3195173) (lf 999913472794493008) (lf 1122439)) (node (lf 3422855203) (lf 8043555118842196099096) (lf 3422855203) (lf 3422855203)) (node (lf 12819292319) (lf 1035933474257289280) (lf 12819292319) (lf 12819292319)) (node (lf 55531981545509) (lf 7305604289999667413014) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695919) (lf 3293521) (lf 1695919) (lf 1695919)) (node (lf 15637815461) (lf 8043555121041219354652) (lf 15637815461) (lf 15637815461)) (node (lf 56630687899719) (lf 8855464095949909688410) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098538) (lf 891813891624452122) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1237015) (lf 702645113813434392) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 7084369473998944649260) (lf 12819226791) (lf 12819226791)) (node (lf 15906513093) (lf 1044926382142177288) (lf 15906513093) (lf 15906513093)) (node (lf 132507192074417) (lf 891802892078989348) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143888187405) (lf 1035933474257108999) (lf 18143888187405) (lf 18143888187405)) (node (lf 65424633159703) (lf 1080962874132316212) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 7305604284502109274124) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720439936224313406) (lf 882809992917844030) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 1071967774337515594) (lf 77978150488493595035746308)) (node (lf 6375596059) (lf 126452897726550) (lf 6375596059) (lf 6375596059)) (node (lf 9076653868811560468630) (lf 8855301946572114755638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287405265141786) (lf 828759097855049740) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 221195) (lf 3244337) (lf 221195) (lf 221195)) (node (lf 10773348927598900822020) (lf 8633895965198249279512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027619828400288) (lf 13422477384) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13208400242012120989734) (lf 936849887629803542) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 11879587985) (lf 3359079) (lf 11879587985) (lf 11879587985)) (node (lf 11611234467) (lf 8486322014807327686684) (lf 11611234467) (lf 11611234467)) (node (lf 48933166964745) (lf 5460866824533992112136) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177901) (lf 7305658338692754096160) (lf 16175177901) (lf 16175177901))) (node (node (lf 48929945346069) (lf 981879282806915079) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607919) (lf 1026915279752052780) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027448519) (lf 7674728314962298044424) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 1044939578295173158) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 8191246185913173721150) (lf 7158066364012550996100)) (node (lf 18144022470681) (lf 15301959780) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711688377) (lf 8634058111277509328950) (lf 16711688377) (lf 16711688377)) (node (lf 6376054863) (lf 8191246158425383026700) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049477) (lf 3375425) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229436549) (lf 9150485864056349065240) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 8855464086054305038408) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 936831191771381782) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 1351106279510409228) (lf 8633977032190565351452) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 128107132035209) (lf 7010438362724686807048) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076833839) (lf 7305766425083811184672) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 101715094462601) (lf 1080962874132037639) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691405347) (lf 8855491092258906521644) (lf 3691405347) (lf 3691405347)) (node (lf 14027448521) (lf 999873890375893000) (lf 14027448521) (lf 14027448521)) (node (lf 7986798679) (lf 792726998811541546) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 10000375941) (lf 3244315) (lf 1044946177512521798) (lf 10000375941)) (node (lf 106113677893785) (lf 1080992560946429963) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592311) (lf 9150666024534118629430) (lf 4362592311) (lf 4362592311)) (node (lf 7181459491) (lf 891813891221798932) (lf 7181459491) (lf 7181459491))) (node (node (lf 1187975) (lf 3293511) (lf 1187975) (lf 1187975)) (node (lf 8486322024707295297670) (lf 8634103130781108699160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369576645) (lf 1053967664244621398) (lf 15369576645) (lf 15369576645)) (node (lf 136904835899593) (lf 828753601236353050) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12147925139) (lf 3416479) (lf 12147925139) (lf 12147925139)) (node (lf 4228243499) (lf 8634112140179386712092) (lf 4228243499) (lf 4228243499)) (node (lf 15772278987) (lf 7674566185375712411656) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317913600174) (lf 7305703376888051138596) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10537361555) (lf 1053942377691824182) (lf 10537361555) (lf 10537361555)) (node (lf 169328347742228) (lf 8633941016587685855284) (lf 169328347742228) (lf 169328347742228)) (node (lf 14161584277) (lf 7674512144379207122956) (lf 14161584277) (lf 14161584277)) (node (lf 140754200477928) (lf 127555698294832) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 1122313) (lf 3227943) (lf 1071978764487606360) (lf 1122313)) (node (lf 11476967587) (lf 9150359763266782461976) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028272) (lf 8412697187890150195264) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603336999258325028) (lf 828750302432985110) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 3424599) (lf 2214731789) (lf 2214731789)) (node (lf 12416589961) (lf 8855211860285916020764) (lf 12416589961) (lf 12416589961)) (node (lf 98531217785703672605851654) (lf 128658162139236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245291) (lf 999900282681540634) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 47832447000599) (lf 10201653272) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 100067101294636) (lf 1450033) (lf 1450033)) (node (lf 114362766885004) (lf 792708307113869320) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507057856721) (lf 1044957170347261988) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10477894764999764770828) (lf 1080969471201902603) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 101717107957911) (lf 8855419039062914973748) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 8781343810401557757964) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303889133760) (lf 999903583229689918) (lf 141303889133760) (lf 141303889133760)))))) (node (node (node (node (node (lf 90117) (lf 3260675) (lf 999906881764573252) (lf 90117)) (node (lf 87971467575444) (lf 13422362635) (lf 87971467575444) (lf 87971467575444)) (node (lf 135802102669479) (lf 136351522422836) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426767385) (lf 6272631652368769122316) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 9740205143287027277830) (lf 3195179) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15235080355) (lf 8043591147639215128600) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744825) (lf 125357211287616) (lf 141300197744825) (lf 141300197744825)) (node (lf 1062977070778040516) (lf 7305649325995941199894) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 5435957257) (lf 3490139) (lf 5435957257) (lf 5435957257)) (node (lf 1044936280432230564) (lf 810733700605444124) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 927851487757353094) (lf 136354877866086) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071986469458690250) (lf 1044943975536443418) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 84023517546408279781031942) (lf 819740903416971292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446957) (lf 9150404810258172526636) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465227) (lf 936849886690279432) (lf 5436465227) (lf 5436465227)) (node (lf 9445818464107210014928) (lf 8191147093527231856678) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1597573) (lf 3326217) (lf 122058139484248) (lf 1597573)) (node (lf 10805829783) (lf 14630469643) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719513) (lf 8486403093894271664182) (lf 106115288719513) (lf 106115288719513)) (node (lf 122060489244874) (lf 936849886958714892) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1400971) (lf 3473717) (lf 1400971) (lf 1400971)) (node (lf 125905692565667) (lf 105563317338136) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033746499) (lf 8412697192288196706376) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 855766398478565398) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (node (lf 15771984035) (lf 864776896133988380) (lf 15771984035) (lf 15771984035)) (node (lf 12101460473106039095364) (lf 5534689829625983565832) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856929895) (lf 765699903489130528) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 48930482233365) (lf 11543863340) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607917) (lf 8855419034664868462636) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040714443) (lf 7674737322161552801800) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7674737338654227218470) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 127556100227134) (lf 4630585349)) (node (lf 35736342732817) (lf 16107044871) (lf 35736342732817) (lf 35736342732817)) (node (lf 12819259547) (lf 128655075131446) (lf 12819259547) (lf 12819259547)) (node (lf 14967062686) (lf 999876089399148556) (lf 14967062686) (lf 14967062686))) (node (node (lf 139275) (lf 3547567) (lf 139275) (lf 139275)) (node (lf 10846928735012479320070) (lf 119856968712216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1459221259681833026) (lf 9150639012831959007304) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 136904835916005) (lf 1071939182068957206) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 29138736029715) (lf 3473779) (lf 29138736029715) (lf 29138736029715)) (node (lf 792728653582860428) (lf 1053928081825906716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1044949476249747592) (lf 5903651732698609958920) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 110620845065368920025317422) (lf 936836689329520672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 828750302635278484) (lf 900819990360948790) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12148170899) (lf 8043600170231632674868) (lf 12148170899) (lf 12148170899)) (node (lf 132505178546321) (lf 5682263784414951669772) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577781943) (lf 999900283755282474) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221798021) (lf 3440925) (lf 127556637098054) (lf 13221798021)) (node (lf 864779649745649816) (lf 7084252369413516525592) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 11732417495893667069982) (lf 8486403099391829803072) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772475619) (lf 1044943975133790228) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433739) (lf 3244363) (lf 1433739) (lf 1433739)) (node (lf 11879637129) (lf 8855491081263790243864) (lf 11879637129) (lf 11879637129)) (node (lf 1876165) (lf 125358956118106) (lf 1876165) (lf 1876165)) (node (lf 16175145161) (lf 6494019610548032061466) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268876933) (lf 3473791) (lf 10268876933) (lf 10268876933)) (node (lf 11879702699) (lf 9150666010240467468316) (lf 11879702699) (lf 11879702699)) (node (lf 129207314800843) (lf 738665111585325064) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723713616) (lf 101166076330020) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14698111123) (lf 981890277923356683) (lf 14698111123) (lf 14698111123)) (node (lf 99517749035156) (lf 8486403092794760036404) (lf 99517749035156) (lf 99517749035156)) (node (lf 1605780) (lf 6272568601973985820684) (lf 1605780) (lf 1605780)) (node (lf 2105581) (lf 891809489148756016) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 936857586492899398) (lf 155655)) (node (lf 1302559) (lf 1053952273028038728) (lf 1302559) (lf 1302559)) (node (lf 135802505322663) (lf 7379562420672666271798) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 7453232280287582666764) (lf 1794139) (lf 1794139))) (node (node (lf 10268844169) (lf 3375405) (lf 10268844169) (lf 10268844169)) (node (lf 1351717) (lf 8855247886883911794712) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 136352327729216) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 747680007421476886) (lf 1892455) (lf 1892455))) (node (node (lf 9731940489) (lf 3342687) (lf 9731940489) (lf 9731940489)) (node (lf 1044936280432214152) (lf 8486313007608072929308) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035941177349128326) (lf 8634112179761805312100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071985919098699946) (lf 127553684307994) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 711652314142883974) (lf 10469212171) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11216124826914795126800) (lf 8043681230626878980140) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302214727) (lf 1071957875511640072) (lf 5302214727) (lf 5302214727)) (node (lf 9445818464106941382832) (lf 909828290939273254) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1597575) (lf 3293453) (lf 1071978769453793374) (lf 1597575)) (node (lf 12819095707) (lf 1080983764853276679) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297241) (lf 12214517814) (lf 136901614297241) (lf 136901614297241)) (node (lf 999919527894007962) (lf 1071957875780075532) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 9887580933094851559428) (lf 3408183) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15369347237) (lf 8855301930079440338968) (lf 15369347237) (lf 15369347237)) (node (lf 13624713411) (lf 125357748158536) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 882787996242837526) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5570224147) (lf 3539307) (lf 5570224147) (lf 5570224147)) (node (lf 26941055131661) (lf 8633941003393546321948) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 7305577260705321746440) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211047) (lf 855785095008075808) (lf 7584211047) (lf 7584211047))) (node (node (lf 10330573011789929414664) (lf 981883684142137396) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16174686353) (lf 131952938975276) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297862) (lf 8781541966586139164680) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 991351) (lf 8781541983078813581350) (lf 991351) (lf 991351)))) (node (node (node (lf 2483200005) (lf 3293463) (lf 8191246189211708604484) (lf 2483200005)) (node (lf 10625612834976808796184) (lf 16643981323) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12752142490) (lf 8634103147273783115830) (lf 12752142490) (lf 12752142490)) (node (lf 1859683) (lf 675621313871790100) (lf 1859683) (lf 1859683))) (node (node (lf 385035) (lf 3227973) (lf 385035) (lf 385035)) (node (lf 11745419427) (lf 8855419023669752184856) (lf 11745419427) (lf 11745419427)) (node (lf 1459221259681832964) (lf 1053962166686400598) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 132506789404873) (lf 6272613645666841002010) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182728842672787832836) (lf 3424633) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1062946280693858444) (lf 126454307012636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 58829979607107) (lf 7453178234893030866952) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058063) (lf 1071984265401319456) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269787) (lf 12214255627) (lf 1269787) (lf 1269787)) (node (lf 1466531) (lf 8855256909476329340980) (lf 1466531) (lf 1466531)) (node (lf 5839151171) (lf 6272559594774731063308) (lf 5839151171) (lf 5839151171)) (node (lf 25233924214) (lf 1044943976610185258) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 188423) (lf 3277089) (lf 1071984267951456326) (lf 188423)) (node (lf 1335331) (lf 8486204919017992585240) (lf 1335331) (lf 1335331)) (node (lf 106115691372719) (lf 981890277923536960) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442787) (lf 6125012669280108625942) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695879) (lf 3211601) (lf 1695879) (lf 1695879)) (node (lf 15637733513) (lf 7084324429206577840156) (lf 15637733513) (lf 15637733513)) (node (lf 1630279) (lf 136354072559706) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 7305703371390492999706) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12147990677) (lf 109960223064075) (lf 12147990677) (lf 12147990677)) (node (lf 11745452199) (lf 98967589650476) (lf 11745452199) (lf 11745452199)) (node (lf 14027415693) (lf 7305658325498614562824) (lf 14027415693) (lf 14027415693)) (node (lf 132507192107241) (lf 7305766427282834440228) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143888236557) (lf 12886040640) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638307680279) (lf 12080300084) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232775720983) (lf 6272586616372495335436) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652350) (lf 127555160703024) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 1071965575314260038) (lf 286739)) (node (lf 6375612447) (lf 1106006) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651925142) (lf 8412580088802280210486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 765688908372852748) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 7379382255801213173892) (lf 3522861) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 55528894275589) (lf 100065759117336) (lf 55528894275589) (lf 55528894275589)) (node (lf 869299194036617376) (lf 9150611986836148224064) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13208400242012121219142) (lf 792716003695263766) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 10805715081) (lf 3424613) (lf 10805715081) (lf 10805715081)) (node (lf 10994736874783047434250) (lf 819740899860201500) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 40136939708425) (lf 9150639029324633423974) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 738678305724858400) (lf 15906726061) (lf 15906726061))) (node (node (lf 1253401) (lf 1116978477548142603) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 9150485875051465343020) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731143) (lf 8191210127429340741640) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 127555698212902) (lf 811091) (lf 811091)))) (node (node (node (lf 1335443) (lf 3244303) (lf 7453376422963449479230) (lf 1335443)) (node (lf 14966841503) (lf 15301640199) (lf 14966841503) (lf 14966841503)) (node (lf 12416622745) (lf 1080963973643943990) (lf 12416622745) (lf 12416622745)) (node (lf 6376087639) (lf 7453376395475658784780) (lf 6376087639) (lf 6376087639))) (node (node (lf 95118293082253) (lf 3277119) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517413499013) (lf 8412616101106624823320) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161600707) (lf 136352864600136) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 891795195497594902) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3408241) (lf 14161191059) (lf 14161191059)) (node (lf 11068262641749675245580) (lf 109961632350236) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107132035269) (lf 5903633718300100444168) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584210991) (lf 999900283084193824) (lf 7584210991) (lf 7584210991))) (node (node (lf 101715094462613) (lf 12080734260) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691421747) (lf 8855464070661142249516) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540187664) (lf 936823495189987336) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974951) (lf 127554489614374) (lf 974951) (lf 974951)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 127556502880324) (lf 10000343173)) (node (lf 88521357631641) (lf 1080989262411497479) (lf 88521357631641) (lf 88521357631641)) (node (lf 1564735) (lf 9150620988537844842550) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 720657310145576980) (lf 6778806307) (lf 6778806307))) (node (node (lf 647215) (lf 3211591) (lf 647215) (lf 647215)) (node (lf 15503581351) (lf 131951596797976) (lf 15503581351) (lf 15503581351)) (node (lf 15369543875) (lf 16107044950) (lf 15369543875) (lf 15369543875)) (node (lf 15638257865) (lf 720660608680460314) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268876947) (lf 3539321) (lf 10268876947) (lf 10268876947)) (node (lf 4228259887) (lf 8486529180390187106332) (lf 4228259887) (lf 4228259887)) (node (lf 99740291233317385788735498) (lf 6051252706886319079432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080995317913796814) (lf 7305676355290286866468) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 87421711769747) (lf 1026920779927552054) (lf 87421711769747) (lf 87421711769747)) (node (lf 169328347856932) (lf 105565196386356) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728659) (lf 7231790286609372577804) (lf 1728659) (lf 1728659)) (node (lf 141303956299961) (lf 936849889374634032) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1237127) (lf 3227941) (lf 127557308186704) (lf 1237127)) (node (lf 2886000675) (lf 94568200896536) (lf 2886000675) (lf 2886000675)) (node (lf 864796144030826654) (lf 1053947873035206720) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542276) (lf 7453178242589612261398) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 7600842271574581133446) (lf 3342673) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416491657) (lf 94568469331996) (lf 12416491657) (lf 12416491657)) (node (lf 56630687883331) (lf 8855491117547673960538) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545428901930) (lf 909828290133966874) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 47830433718291) (lf 819738704125280280) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 7379517379178834346028) (lf 16040452263) (lf 16040452263)) (node (lf 14027366541) (lf 8781397851398063046664) (lf 14027366541) (lf 14027366541)) (node (lf 141303419363537) (lf 1044943976207532068) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2214830101) (lf 1053947873035026439) (lf 2214830101) (lf 2214830101)) (node (lf 11437512784544503578662) (lf 119858847760436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 7453178237092054122508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018097) (lf 891817192172601406) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 114361558040656) (lf 1106053)) (node (lf 4228112407) (lf 131948912230411) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719541) (lf 900819986804178998) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066955) (lf 7305703363693911605260) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 352267) (lf 3309873) (lf 352267) (lf 352267)) (node (lf 11611185315) (lf 8855256894083166552088) (lf 11611185315) (lf 11611185315)) (node (lf 1597507) (lf 1026930672914841672) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 101165136805910) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14027071633) (lf 3408231) (lf 14027071633) (lf 14027071633)) (node (lf 129204227498147) (lf 8633895967397272535068) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933703852101) (lf 5682227753418909384712) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941733) (lf 7674593220167616217120) (lf 1941733) (lf 1941733))) (node (node (lf 18143619768329) (lf 981879282806915083) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460909) (lf 1053936877918928940) (lf 12953460909) (lf 12953460909)) (node (lf 14966989007) (lf 882780299661443080) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 7305793449980110340134) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1089541) (lf 3178773) (lf 1044943977952362558) (lf 1089541)) (node (lf 35736342749213) (lf 15436144742) (lf 35736342749213) (lf 35736342749213)) (node (lf 136902151184537) (lf 8855419040162426601526) (lf 136902151184537) (lf 136902151184537)) (node (lf 6376054815) (lf 1044943974596919308) (lf 6376054815) (lf 6376054815))) (node (node (lf 10537246853) (lf 3408193) (lf 10537246853) (lf 10537246853)) (node (lf 8412526040113556504708) (lf 10201251864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 9150611991234194735176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 8191291199919214952470) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013756563) (lf 3539313) (lf 12013756563) (lf 12013756563)) (node (lf 97318390292645) (lf 8855337961075482624028) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476249747652) (lf 7305586267904576503816) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449960527) (lf 1044942876427452448) (lf 7449960527) (lf 7449960527))) (node (node (lf 88520954912905) (lf 1080962874132037643) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405331) (lf 9150638997438796218412) (lf 3691405331) (lf 3691405331)) (node (lf 16174948559) (lf 127552476348424) (lf 16174948559) (lf 16174948559)) (node (lf 7986798647) (lf 891813892698193962) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11074117765) (lf 3277083) (lf 936857580050448454) (lf 11074117765)) (node (lf 106113677893777) (lf 1117021358502264843) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592303) (lf 900825484362317888) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 936849887495585812) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302673) (lf 3342663) (lf 1302673) (lf 1302673)) (node (lf 11879637157) (lf 8855464059666025971736) (lf 11879637157) (lf 11879637157)) (node (lf 13490495621) (lf 1080989262411497558) (lf 13490495621) (lf 13490495621)) (node (lf 16712016101) (lf 7231871359099246788634) (lf 16712016101) (lf 16712016101))) (node (node (lf 86321931657349) (lf 3359103) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468971) (lf 8855473069064303984668) (lf 7449468971) (lf 7449468971)) (node (lf 14698504387) (lf 720650713075810312) (lf 14698504387) (lf 14698504387)) (node (lf 1080995317645164718) (lf 792723700276658212) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 120407060603027) (lf 1080963973643681803) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 8855301945472603127860) (lf 101716973625493) (lf 101716973625493)) (node (lf 1720516) (lf 666609716570521612) (lf 1720516) (lf 1720516)) (node (lf 1153058410315186360) (lf 1071957878195994672) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 9739988966106397196292) (lf 3260711) (lf 130857453863000) (lf 9739988966106397196292)) (node (lf 12013838499) (lf 6715425574329711493144) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028256) (lf 8486484164185122619456) (lf 175926223028256) (lf 175926223028256)) (node (lf 195719848296484) (lf 7010483406417541988374) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 3288473613) (lf 3178841) (lf 3288473613) (lf 3288473613)) (node (lf 15637881009) (lf 9150359765465805717532) (lf 15637881009) (lf 15637881009)) (node (lf 98531217821732469624815622) (lf 131956697071716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307900137643) (lf 7305793443383040573466) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 84022336846697872777953286) (lf 10200743947) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416622125) (lf 8412535047308448284716) (lf 35737416622125) (lf 35737416622125)) (node (lf 129756332376204) (lf 8781442887394336833544) (lf 129756332376204) (lf 129756332376204)) (node (lf 132507057856689) (lf 828755801064947750) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88521223397525) (lf 1116998268757737483) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015777091751) (lf 125356405981236) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 6272613637970259607564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162371) (lf 127556101013566) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 127556503666756) (lf 155653)) (node (lf 87971467575436) (lf 13422911560) (lf 87971467575436) (lf 87971467575436)) (node (lf 135802102669463) (lf 8486529193584326639668) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549287205854838808) (lf 738667310608580620) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 10268778629) (lf 3244331) (lf 10268778629) (lf 10268778629)) (node (lf 12013887651) (lf 98966247473176) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 126456722931776) (lf 106115691323553) (lf 106115691323553)) (node (lf 1062977070778040484) (lf 738672808166719510) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 3288604689) (lf 3277149) (lf 3288604689) (lf 3288604689)) (node (lf 1044931881714614408) (lf 8043591149838238384156) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8486430125394151096454) (lf 131957099724906) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458690218) (lf 8781541976481743814682) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 100615582834835) (lf 900805692213133323) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672337) (lf 7379562415175108132908) (lf 62125695672337) (lf 62125695672337)) (node (lf 5436465223) (lf 101164197281800) (lf 5436465223) (lf 5436465223)) (node (lf 9445818464107210014896) (lf 855785095410728998) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1138823) (lf 3178765) (lf 15570763864) (lf 1138823)) (node (lf 12819112095) (lf 14630871130) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184567) (lf 8633977046484216512566) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489244826) (lf 101164465717260) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1663115) (lf 3506485) (lf 1663115) (lf 1663115)) (node (lf 125906229436579) (lf 8412580072309605793816) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570650179) (lf 8486484168583169130568) (lf 5570650179) (lf 5570650179)) (node (lf 135805324288199) (lf 8191210135125922136086) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812111379) (lf 3441003) (lf 1812111379) (lf 1812111379)) (node (lf 8633859947400709554314) (lf 105563585773596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460469257547055112) (lf 5682263782215928414216) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7584211051) (lf 7305703374689027883040) (lf 7584211051) (lf 7584211051))) (node (node (lf 48929945329673) (lf 1053936877918584843) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030833297) (lf 125355869110316) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972615) (lf 891787498916200456) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 891803991590617126) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 1071984267414585406) (lf 1409392645)) (node (lf 35736342700049) (lf 16107233392) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819194011) (lf 131953610063926) (lf 12819194011) (lf 12819194011)) (node (lf 122610177917086) (lf 127552744783884) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 253969) (lf 3457347) (lf 253969) (lf 253969)) (node (lf 10847144907794593103878) (lf 8412697165899917639704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1459205866317692932) (lf 9150666034429723279432) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 128108608659657) (lf 8781650060673777647638) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 29139004465171) (lf 3252619) (lf 29139004465171) (lf 29139004465171)) (node (lf 1062946280693907620) (lf 119857237147676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1044949476249731208) (lf 6125012661583527231496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507192090855) (lf 1044949473497317408) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 828746454143238280) (lf 100061329932299) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1499315) (lf 100067638165556) (lf 1499315) (lf 1499315)) (node (lf 1080978823360086160) (lf 5903624713299868942348) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136356019617974) (lf 127555698245674) (lf 136356019617974) (lf 136356019617974)))) (node (node (node (lf 7231862348606289805445) (lf 3178785) (lf 1071965570348023878) (lf 7231862348606289805445)) (node (lf 864779649745649808) (lf 702645110525100056) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575607) (lf 8633977051981774651456) (lf 12953575607) (lf 12953575607)) (node (lf 15504007363) (lf 936830092259754004) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695883) (lf 3260747) (lf 1695883) (lf 1695883)) (node (lf 15637815463) (lf 9150666008041444212760) (lf 15637815463) (lf 15637815463)) (node (lf 1613957) (lf 126458467762266) (lf 1613957) (lf 1613957)) (node (lf 16712016073) (lf 828755800259641370) (lf 16712016073) (lf 16712016073))) (node (node (lf 12147957909) (lf 3539327) (lf 12147957909) (lf 12147957909)) (node (lf 11879702695) (lf 6715425585324827770924) (lf 11879702695) (lf 11879702695)) (node (lf 129207314768067) (lf 8781388844198808289288) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723713584) (lf 999900283352629284) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 8043492070650799079562) (lf 981890281211904064) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 101167217803412) (lf 8855337974269622157364) (lf 101167217803412) (lf 101167217803412)) (node (lf 52232775721043) (lf 7305586270103599759372) (lf 52232775721043) (lf 52232775721043)) (node (lf 2097388) (lf 1044943977012838448) (lf 2097388) (lf 2097388))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 108863999901766) (lf 155659)) (node (lf 2214846491) (lf 1080973869248479239) (lf 2214846491) (lf 2214846491)) (node (lf 135802505322647) (lf 864791189785149494) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087635) (lf 828755799320117260) (lf 6376087635) (lf 6376087635))) (node (node (lf 110511187435657) (lf 3391789) (lf 110511187435657) (lf 110511187435657)) (node (lf 29140078338083) (lf 7084369463003828371480) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197695665) (lf 8486529200181396406336) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365607) (lf 8191102048734865047574) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (node (lf 1400875) (lf 8855247889082935050268) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8855473108646722584676) (lf 1646665) (lf 1646665)) (node (lf 16175177963) (lf 8781650062872800903194) (lf 16175177963) (lf 16175177963))) (node (node (lf 819738705199775878) (lf 10470121500) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11216124835161333678096) (lf 109962706092076) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989323) (lf 7231979435594699227144) (lf 6375989323) (lf 6375989323)) (node (lf 9445818463007429755056) (lf 936849888703545382) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1204363) (lf 3326221) (lf 130857454469230) (lf 1204363)) (node (lf 14966579355) (lf 1080983764853276683) (lf 14966579355) (lf 14966579355)) (node (lf 12953526453) (lf 1026920777310191670) (lf 12953526453) (lf 12953526453)) (node (lf 745501) (lf 7305766414088694906892) (lf 745501) (lf 745501))) (node (node (lf 9887652990688889487364) (lf 3424567) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148056197) (lf 9150449835259330035736) (lf 12148056197) (lf 12148056197)) (node (lf 14161584323) (lf 126457259802696) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 1044942875756363798) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 24741897609229) (lf 8855301932278463594524) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 7674512142180183867400) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856897103) (lf 891813892027105312) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10330573015638421438472) (lf 12080021511) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 132504104607889) (lf 136350985551916) (lf 132504104607889) (lf 132504104607889)) (node (lf 1712209) (lf 909801897425715208) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 8781559997477323096102) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 1044943978355015748) (lf 4630683653)) (node (lf 10625612834976808796176) (lf 16644137080) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12752076954) (lf 8855464076158700388406) (lf 12752076954) (lf 12752076954)) (node (lf 6913040483) (lf 7305604288900155785236) (lf 6913040483) (lf 6913040483))) (node (node (lf 385031) (lf 3260741) (lf 385031) (lf 385031)) (node (lf 12282290339) (lf 125354526933016) (lf 12282290339) (lf 12282290339)) (node (lf 13490495683) (lf 15301640278) (lf 13490495683) (lf 13490495683)) (node (lf 16175145191) (lf 828750302701420570) (lf 16175145191) (lf 16175145191))) (node (node (lf 10182836931262867980292) (lf 3449251) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1433647) (lf 128653330300956) (lf 1433647) (lf 1433647)) (node (lf 12175256455500754599946) (lf 693629115311538184) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192058031) (lf 828753601907441700) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10404098780955983101962) (lf 12214951990) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1466515) (lf 7379562419573154644020) (lf 1466515) (lf 1466515)) (node (lf 12470404365078690807826) (lf 6493920523659648335884) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 206716307161176) (lf 8781559999676346351658) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 319495) (lf 3326241) (lf 999910174259609674) (lf 319495)) (node (lf 2617548835) (lf 8633778871607937433624) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372703) (lf 12885606464) (lf 106115691372703) (lf 106115691372703)) (node (lf 8634112179769926238370) (lf 6272586621870053474326) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433759) (lf 3244369) (lf 1433759) (lf 1433759)) (node (lf 12416589989) (lf 7379472334386467536924) (lf 12416589989) (lf 12416589989)) (node (lf 47834058006599) (lf 8486529214475047567450) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076604459) (lf 7453277323980437848090) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147925125) (lf 9060401163) (lf 12147925125) (lf 12147925125)) (node (lf 12819226795) (lf 8412526040109193527340) (lf 12819226795) (lf 12819226795)) (node (lf 15906463941) (lf 7674593206973476683784) (lf 15906463941) (lf 15906463941)) (node (lf 141303419363561) (lf 8781532974780047196196) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214830107) (lf 1026926274868150283) (lf 2214830107) (lf 2214830107)) (node (lf 30239992635415) (lf 1026919677798563892) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 828747003226963980) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640521278) (lf 1071953475720118320) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 936859785516154954) (lf 548883)) (node (lf 2080595991) (lf 704523) (lf 2080595991) (lf 2080595991)) (node (lf 9076626847213796245654) (lf 8486367065097252634678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 8191120057635816423436) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1138699) (lf 3178801) (lf 1138699) (lf 1138699)) (node (lf 10773132750418740527108) (lf 8412535036313332006936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231119024) (lf 8634112159970596012096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13208400242012121219110) (lf 855785094336987158) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11879456905) (lf 3457381) (lf 11879456905) (lf 11879456905)) (node (lf 11745468587) (lf 100066027552796) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 9150666050922397696102) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177957) (lf 1044925284241145888) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143619768341) (lf 819749693805658119) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460911) (lf 981879282807259180) (lf 12953460911) (lf 12953460911)) (node (lf 7449862223) (lf 1044939576281907208) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1071957877524906022) (lf 811059) (lf 811059)))) (node (node (node (lf 1597587) (lf 3260687) (lf 7674737351848366751806) (lf 1597587)) (node (lf 8191210140627843104918) (lf 15301927012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622837) (lf 119858981978166) (lf 16711622837) (lf 16711622837)) (node (lf 6376087631) (lf 7674737324360576057356) (lf 6376087631) (lf 6376087631))) (node (node (lf 10537279629) (lf 3309887) (lf 10537279629) (lf 10537279629)) (node (lf 125906229502117) (lf 8633977029991542095896) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235342531) (lf 8486529204579442917448) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 8191246163922941165590) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403111059) (lf 3441009) (lf 10403111059) (lf 10403111059)) (node (lf 1351106279510458380) (lf 8412616103305648078876) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912455598217) (lf 6493929528659879837704) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960551) (lf 127555698163744) (lf 7449960551) (lf 7449960551))) (node (node (lf 88520954929289) (lf 1026919680415924276) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187619) (lf 8634112148975479734316) (lf 3557187619) (lf 3557187619)) (node (lf 1513271052884099088) (lf 8191291192222633558024) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 974935) (lf 1071984265803972646) (lf 974935) (lf 974935)))) (node (node (node (lf 11074084997) (lf 3162395) (lf 1071984267817238596) (lf 11074084997)) (node (lf 106113677910173) (lf 1080989262411497483) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356211759) (lf 8855491097756464660534) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 828753600833699860) (lf 7181492323) (lf 7181492323))) (node (node (lf 81605370723245044590002182) (lf 3227975) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503646887) (lf 136349643374616) (lf 15503646887) (lf 15503646887)) (node (lf 15369543875) (lf 16643981398) (lf 15369543875) (lf 15369543875)) (node (lf 132506789388489) (lf 7305649328194964455450) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 8634103132980131954716) (lf 7449485359) (lf 7449485359)) (node (lf 13893198019) (lf 828750301493461000) (lf 13893198019) (lf 13893198019)) (node (lf 1080995317913796782) (lf 7453250307880231714852) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10671595675) (lf 1035927979182309430) (lf 10671595675) (lf 10671595675)) (node (lf 169328347856916) (lf 8412580087702768582708) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 7305577262904345001996) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456441) (lf 101166881636400) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1368199) (lf 3162407) (lf 1071984268622544976) (lf 1368199)) (node (lf 3422871587) (lf 8412490000317058220056) (lf 3422871587) (lf 3422871587)) (node (lf 1581121) (lf 1080969471202082880) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 693636811892932630) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187857) (lf 3277139) (lf 1187857) (lf 1187857)) (node (lf 15637880997) (lf 8412490002516081475612) (lf 15637880997) (lf 15637880997)) (node (lf 56630687948871) (lf 9150666044325327929434) (lf 56630687948871) (lf 56630687948871)) (node (lf 1630361895557480490) (lf 936849887898239002) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 30238650343447) (lf 864774695634010123) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 819749695953223724) (lf 16040583343) (lf 16040583343)) (node (lf 15906414733) (lf 7305676339897124077576) (lf 15906414733) (lf 15906414733)) (node (lf 141303419363505) (lf 936838888352776228) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214830093) (lf 1053947873035026443) (lf 2214830093) (lf 2214830093)) (node (lf 11437512784544503578646) (lf 8412697181293080428596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151126) (lf 693631314334793740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 936853188446388286) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 999913478834339920) (lf 1138821)) (node (lf 6375596055) (lf 136347495612427) (lf 6375596055) (lf 6375596055)) (node (lf 12416639157) (lf 8043681236124437119030) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 792710506137124876) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 614411) (lf 3375413) (lf 614411) (lf 614411)) (node (lf 12148056227) (lf 9150404799263056248856) (lf 12148056227) (lf 12148056227)) (node (lf 4765294659) (lf 1053952271081717832) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 999900282413105174) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14027202705) (lf 3424615) (lf 14027202705) (lf 14027202705)) (node (lf 15772000427) (lf 8855256896282189807644) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 5903588682303826657288) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 747685504979615776) (lf 15906676909) (lf 15906676909))) (node (node (lf 48930482233367) (lf 11543085063) (lf 48930482233367) (lf 48930482233367)) (node (lf 11879686289) (lf 119858310889516) (lf 11879686289) (lf 11879686289)) (node (lf 16040730831) (lf 1044942874816839688) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 7674728331454972461094) (lf 2023635) (lf 2023635)))) (node (node (node (lf 872488965) (lf 3195157) (lf 1044946176975650878) (lf 872488965)) (node (lf 35736342749209) (lf 15435874315) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622809) (lf 9150566945342316298294) (lf 16711622809) (lf 16711622809)) (node (lf 12913148743045081579550) (lf 8191264172823892541452) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 11610988677) (lf 3440961) (lf 11610988677) (lf 11610988677)) (node (lf 1368103) (lf 1026904284635775000) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8634112164368642523208) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1044949472826228758) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161240211) (lf 3359091) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292621) (lf 10469687324) (lf 97318390292621) (lf 97318390292621)) (node (lf 936859236700815496) (lf 675614716802023432) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449960495) (lf 7674737335355692335136) (lf 7449960495) (lf 7449960495))) (node (node (lf 101715631349909) (lf 864791193341919286) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282405043) (lf 7084369478396991160372) (lf 12282405043) (lf 12282405043)) (node (lf 16174948553) (lf 1044957168468213768) (lf 16174948553) (lf 16174948553)) (node (lf 7986667575) (lf 909828291207708714) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221601413) (lf 3293467) (lf 8191291226307494019142) (lf 13221601413)) (node (lf 106113677861009) (lf 1117024657037197323) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592287) (lf 8043681241621995257920) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 101165002588180) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433745) (lf 3457353) (lf 1433745) (lf 1433745)) (node (lf 12416508069) (lf 8634112137980363456536) (lf 12416508069) (lf 12416508069)) (node (lf 15369576645) (lf 1053968763756265558) (lf 15369576645) (lf 15369576645)) (node (lf 15638241481) (lf 7305658335394219212826) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 9150620974244193681436) (lf 4228243495) (lf 4228243495)) (node (lf 15772246211) (lf 1044923083607244808) (lf 15772246211) (lf 15772246211)) (node (lf 1076488969238724782) (lf 8781442902787499622436) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14698127515) (lf 900825483422728199) (lf 14698127515) (lf 14698127515)) (node (lf 101167217918116) (lf 900818887292551220) (lf 101167217918116) (lf 101167217918116)) (node (lf 1720468) (lf 8191020978444014092300) (lf 1720468) (lf 1720468)) (node (lf 140754200477880) (lf 7305766433879904206896) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 79791760533807327459983364) (lf 3309863) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235063971) (lf 7084360455804573614104) (lf 15235063971) (lf 15235063971)) (node (lf 175926222913568) (lf 8634058116775067467840) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108474425541) (lf 7305631311597431685142) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 5435957261) (lf 3277145) (lf 5435957261) (lf 5435957261)) (node (lf 15637815433) (lf 6715425576528734748700) (lf 15637815433) (lf 15637815433)) (node (lf 98531217821735768226848774) (lf 136354743648356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962027) (lf 7453376403172240179226) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84023517438318590189256710) (lf 10201686040) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688749) (lf 8486322023603420708908) (lf 62125695688749) (lf 62125695688749)) (node (lf 129755929673868) (lf 855785093397463048) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507057660081) (lf 1044928583178731558) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521223397517) (lf 109960223178824) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015777091735) (lf 126455917625396) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 7305631306099873546252) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 891820490707484740) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 1071964475802632260) (lf 286725)) (node (lf 86321998758028) (lf 1026930672914726923) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015642841239) (lf 8855464075059188760628) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601495359512) (lf 828753600296828940) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 110511187370117) (lf 3260715) (lf 110511187370117) (lf 110511187370117)) (node (lf 15235113123) (lf 8412526029114077249560) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744817) (lf 128655746220096) (lf 141300197744817) (lf 141300197744817)) (node (lf 1062975421309026468) (lf 828753600967917590) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5436088337) (lf 3277151) (lf 5436088337) (lf 5436088337)) (node (lf 1044936279761125512) (lf 98966515908636) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1035937878814244998) (lf 136355146301546) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458493610) (lf 8781587012478017601562) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985504407) (lf 10469212167) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446929) (lf 8043645201829859950636) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376005711) (lf 999900281473581064) (lf 6376005711) (lf 6376005711)) (node (lf 8892402629997261095088) (lf 882806693175001126) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1204359) (lf 3195149) (lf 130854232637528) (lf 1204359)) (node (lf 14966595743) (lf 1026940568519524363) (lf 14966595743) (lf 14966595743)) (node (lf 12416639129) (lf 8855337975369133785142) (lf 12416639129) (lf 12416639129)) (node (lf 122060489179290) (lf 999900281742016524) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (node (lf 12148121765) (lf 8486367048604578218008) (lf 12148121765) (lf 12148121765)) (node (lf 97322144410151951708749891) (lf 8634058121173113978952) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608413863) (lf 1044939577221431318) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5570207763) (lf 3457387) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 8412580074508629049372) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 5903624711100845686792) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929871) (lf 792721501253402656) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 48930482233353) (lf 1116987273641295883) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953460881) (lf 126455380754476) (lf 12953460881) (lf 12953460881)) (node (lf 16040714439) (lf 8191246156226359771144) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 8191246172719034187814) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 2483134469) (lf 3227927) (lf 7674737355146901635140) (lf 2483134469)) (node (lf 87045020344130017658339344) (lf 16107044875) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12013887643) (lf 136351656640566) (lf 12013887643) (lf 12013887643)) (node (lf 14966964382) (lf 5903633724897170210836) (lf 14966964382) (lf 14966964382))) (node (node (lf 647185) (lf 3178821) (lf 647185) (lf 647185)) (node (lf 10847144912193109417990) (lf 8486484142194890063896) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940559313576148996) (lf 14630469718) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257893) (lf 1071984264730230806) (lf 15638257893) (lf 15638257893))) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062946280693907596) (lf 8412697168098940895260) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1663051) (lf 6272586614173472079880) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 999887084515426336) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 828750302635278472) (lf 12214255623) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12282388643) (lf 8412535051706494795828) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7453376411968333201450) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1105927) (lf 3211553) (lf 1044957172628963398) (lf 1105927)) (node (lf 864779649745617040) (lf 85772107743256) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575599) (lf 8855337980866691924032) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 999880487445659668) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (node (lf 12416508041) (lf 6641602571436743295004) (lf 12416508041) (lf 12416508041)) (node (lf 15369543813) (lf 128657491050586) (lf 15369543813) (lf 15369543813)) (node (lf 9150666052579048063176) (lf 7453250302382673575962) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 99516339626117) (lf 83571943604235) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819243183) (lf 7379508371979579588652) (lf 12819243183) (lf 12819243183)) (node (lf 8634058124478159274122) (lf 828753600028393480) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792661942320) (lf 127555698196516) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1286173) (lf 12886007872) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 9150485879449511854132) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 675616915825278988) (lf 48934106587207) (lf 48934106587207)) (node (lf 7449862207) (lf 936845485422542896) (lf 7449862207) (lf 7449862207))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 999907981276201030) (lf 286731)) (node (lf 2214846487) (lf 1080973869248479243) (lf 2214846487) (lf 2214846487)) (node (lf 7010591510958326464662) (lf 8043645207327418089526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087627) (lf 7305676342096147333132) (lf 6376087627) (lf 6376087627))) (node (node (lf 13490069641) (lf 3440941) (lf 13490069641) (lf 13490069641)) (node (lf 55528894275619) (lf 7379517368183718068248) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197695649) (lf 8634103152771341254720) (lf 141300197695649) (lf 141300197695649)) (node (lf 56631493189671) (lf 828759098526138390) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11879456909) (lf 3375461) (lf 11879456909) (lf 11879456909)) (node (lf 10994466657705893576714) (lf 7084369465202851627036) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535120453701) (lf 8855491123045232099428) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726117) (lf 7231862355198526914592) (lf 15906726117) (lf 15906726117))) (node (node (lf 819742003801809030) (lf 1026906483658555403) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11879702701) (lf 8412616112101741101100) (lf 11879702701) (lf 11879702701)) (node (lf 7449731147) (lf 7305766411889671651336) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 101166210547750) (lf 974947) (lf 974947)))) (node (node (node (lf 1335435) (lf 3162383) (lf 7305793463174249873470) (lf 1335435)) (node (lf 12819095703) (lf 1080983766665396314) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703129) (lf 1035927976699150390) (lf 106115288703129) (lf 106115288703129)) (node (lf 23354621980) (lf 7453340366678639755276) (lf 23354621980) (lf 23354621980))) (node (node (lf 9887652997286160605194) (lf 3522871) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15369412773) (lf 900803494129762328) (lf 15369412773) (lf 15369412773)) (node (lf 15235326147) (lf 128656283091016) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 7453376400973216923670) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (node (lf 26941055082509) (lf 9150449837458353291292) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 666607517547266056) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 936849888300892192) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 88520954929301) (lf 12080701492) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497320592) (lf 8486529189186280128556) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843434569) (lf 1044946173351772168) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147479) (lf 936839987864404006) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 936856480538820676) (lf 4630814725)) (node (lf 10625612834976808763408) (lf 1053967664244621323) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11946770586) (lf 8634112154473037873206) (lf 11946770586) (lf 11946770586)) (node (lf 7181475939) (lf 693635712381304852) (lf 7181475939) (lf 7181475939))) (node (node (lf 385055) (lf 3342661) (lf 385055) (lf 385055)) (node (lf 15503515811) (lf 126454038577176) (lf 15503515811) (lf 15503515811)) (node (lf 125907571876035) (lf 15435874390) (lf 125907571876035) (lf 125907571876035)) (node (lf 136904835915977) (lf 7305631313796454940698) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 86321931657363) (lf 3473785) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 131951865233436) (lf 3288719403) (lf 3288719403)) (node (lf 12175328513094792527882) (lf 1044919785072312328) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411994831) (lf 7305658340891777351716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85232590831888008332066826) (lf 1026920777309929479) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482805) (lf 864790090273521716) (lf 1482805) (lf 1482805)) (node (lf 1794259) (lf 828743704692031500) (lf 1794259) (lf 1794259)) (node (lf 25233924184) (lf 855785096081817648) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 581639) (lf 3178789) (lf 127556905533514) (lf 581639)) (node (lf 2885984291) (lf 6715389545532692463640) (lf 2885984291) (lf 2885984291)) (node (lf 12819292335) (lf 1026926274868330560) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 828747003898052630) (lf 1876069) (lf 1876069))) (node (node (lf 1695903) (lf 3260753) (lf 1695903) (lf 1695903)) (node (lf 11879620745) (lf 774704903586414620) (lf 11879620745) (lf 11879620745)) (node (lf 56630151028807) (lf 8634103167064992415834) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098570) (lf 855785094605422618) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 6641530511650192507012) (lf 1105931) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 8855247897879028072492) (lf 16040452267) (lf 16040452267)) (node (lf 13624713357) (lf 747672310840082440) (lf 13624713357) (lf 13624713357)) (node (lf 132507192074449) (lf 7674737337554715590692) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944730714125) (lf 1026926277485690944) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638307581975) (lf 1035926877187522612) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 7010456379322219577356) (lf 52232641470535) (lf 52232641470535)) (node (lf 210014103650366) (lf 1071984266475061296) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 111063023157322) (lf 548899)) (node (lf 4228112411) (lf 125351037157387) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651826838) (lf 8633941017687197483062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1044928581433901068) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 106507) (lf 3211569) (lf 106507) (lf 106507)) (node (lf 10773348923200854310916) (lf 8486322012608304431128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231119008) (lf 9150666030031676768320) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13208400238163494748198) (lf 891813891356016662) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14026940553) (lf 3539301) (lf 14026940553) (lf 14026940553)) (node (lf 129204361732267) (lf 8412535038512355262492) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453641) (lf 9150666053121420951658) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974509) (lf 828753601639006240) (lf 1974509) (lf 1974509))) (node (node (lf 13745439023113) (lf 864785690750451723) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686383) (lf 11543429164) (lf 16174686383) (lf 16174686383)) (node (lf 14027448523) (lf 7305793433487435923464) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 7305766428382346068006) (lf 679987) (lf 679987)))) (node (node (node (lf 1597603) (lf 3293455) (lf 891817185730150462) (lf 1597603)) (node (lf 1318945) (lf 15301640203) (lf 1318945) (lf 1318945)) (node (lf 12953526425) (lf 8412697182392592056374) (lf 12953526425) (lf 12953526425)) (node (lf 6376087583) (lf 891789697939456012) (lf 6376087583) (lf 6376087583))) (node (node (lf 11611021453) (lf 3350935) (lf 11611021453) (lf 11611021453)) (node (lf 125905692565637) (lf 8855337958876459368472) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 8634103157169387765832) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 1044943975268007958) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (node (lf 1351104630041640972) (lf 8486403079600620503068) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128106595131529) (lf 828744803935240200) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076833871) (lf 1071957877122252832) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 101715631349911) (lf 1035926877187244039) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187603) (lf 8855473077860397006892) (lf 3557187603) (lf 3557187603)) (node (lf 12396716465226540187664) (lf 1044949471886704648) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974903) (lf 7305703380186586021930) (lf 974903) (lf 974903)))) (node (node (node (lf 13221568645) (lf 3195163) (lf 909835982286176326) (lf 13221568645)) (node (lf 88521223381137) (lf 1053968765970890854) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356211743) (lf 9150639002936354357302) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459523) (lf 7453250299084138692628) (lf 7181459523) (lf 7181459523))) (node (node (lf 1187979) (lf 3260743) (lf 1187979) (lf 1187979)) (node (lf 127005875298467) (lf 8486529178191163850776) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646789) (lf 1035953265466703958) (lf 1646789) (lf 1646789)) (node (lf 16175145189) (lf 6272640667264605274138) (lf 16175145189) (lf 16175145189))) (node (node (lf 10537312403) (lf 3219847) (lf 10537312403) (lf 10537312403)) (node (lf 3154468903) (lf 8855464061865049227292) (lf 3154468903) (lf 3154468903)) (node (lf 14698537163) (lf 7305631303900850290696) (lf 14698537163) (lf 14698537163)) (node (lf 8855513644349823500462) (lf 765702102512386084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 120407194837147) (lf 1053942375476805643) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387137825643986964) (lf 8486367063997741006900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 7453151215494289850380) (lf 14698569875) (lf 14698569875)) (node (lf 141303956185273) (lf 999900284157935664) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1630343) (lf 3211559) (lf 127558247759960) (lf 1630343)) (node (lf 11208532131) (lf 8633850929201975492632) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 119859653066816) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 8781343815899115896854) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1140957193) (lf 3359063) (lf 1140957193) (lf 1140957193)) (node (lf 15637717129) (lf 8633850931400998748188) (lf 15637717129) (lf 15637717129)) (node (lf 98530627489893313900199942) (lf 126459138850916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245347) (lf 101165405241370) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 47830836387863) (lf 83571944112152) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 8043600165833586163756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129756332376260) (lf 7305703361494888349704) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507191877809) (lf 999889283538681892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1946329101) (lf 1053947875249963072) (lf 1946329101) (lf 1946329101)) (node (lf 11437512780695877238806) (lf 8486484157588052852788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511405016791359471638) (lf 8191048000041778364428) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248952513) (lf 104465953390654) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 127557308973136) (lf 1204357)) (node (lf 6375858207) (lf 14630469639) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974297) (lf 109963377180726) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245001371) (lf 891813890684928012) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155211) (lf 3391797) (lf 1155211) (lf 1155211)) (node (lf 15369281699) (lf 7379562404179991855128) (lf 15369281699) (lf 15369281699)) (node (lf 5033730115) (lf 1080973869248593992) (lf 5033730115) (lf 5033730115)) (node (lf 135805726957799) (lf 127555698081814) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7674638256168252833928) (lf 3457383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452195) (lf 9150404801462079504412) (lf 11745452195) (lf 11745452195)) (node (lf 48933166948361) (lf 7305541231908302716936) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941677) (lf 1044926383752790048) (lf 1941677) (lf 1941677))) (node (node (lf 48929945346057) (lf 11543830572) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174686381) (lf 8412697176895033917484) (lf 16174686381) (lf 16174686381)) (node (lf 13893198023) (lf 8781532959386884407304) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 8781532975879558823974) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1409359877) (lf 3227925) (lf 8191291221909447508030) (lf 1409359877)) (node (lf 18143888220177) (lf 15704580202) (lf 18143888220177) (lf 18143888220177)) (node (lf 9150449853405433594008) (lf 125356540198966) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14967062734) (lf 8781559983183671934988) (lf 14967062734) (lf 14967062734))) (node (node (lf 11611119757) (lf 3473729) (lf 11611119757) (lf 11611119757)) (node (lf 56628540137507) (lf 1035911484024733720) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530236715075) (lf 8855473093253559795784) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870067985174806694) (lf 999881586957287446) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 3391859) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95119232770189) (lf 1026906483659030556) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 8191029983444245594120) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927759) (lf 891800693055733792) (lf 7449927759) (lf 7449927759))) (node (node (lf 101715094446217) (lf 900819985864507399) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482931) (lf 7379517383576880857140) (lf 1482931) (lf 1482931)) (node (lf 14027399313) (lf 1071984263790706696) (lf 14027399313) (lf 14027399313)) (node (lf 16712130791) (lf 936849888971980842) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11074183301) (lf 3326235) (lf 1044949476047454278) (lf 11074183301)) (node (lf 7084274890716363292816) (lf 6641530511643681980440) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4228309039) (lf 109964048269376) (lf 4228309039) (lf 4228309039)) (node (lf 15369789635) (lf 7674737328758622568468) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (node (lf 15637733541) (lf 8855473066865280729112) (lf 15637733541) (lf 15637733541)) (node (lf 13490495621) (lf 1080992560946430038) (lf 13490495621) (lf 13490495621)) (node (lf 136905372803273) (lf 7674593216869081333786) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10537345173) (lf 3408255) (lf 10537345173) (lf 10537345173)) (node (lf 7449468967) (lf 8855491083462813499420) (lf 7449468967) (lf 7449468967)) (node (lf 15772377291) (lf 7305649318299359805448) (lf 15772377291) (lf 15772377291)) (node (lf 1974385) (lf 891813892295540772) (lf 1974385) (lf 1974385))) (node (node (lf 10671579283) (lf 900825483422728203) (lf 10671579283) (lf 10671579283)) (node (lf 101167217918100) (lf 109963242962996) (lf 101167217918100) (lf 101167217918100)) (node (lf 14094467220) (lf 1044916486805815308) (lf 14094467220) (lf 14094467220)) (node (lf 136905708339384) (lf 8781532981377116962864) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 9740205138888510980100) (lf 3326247) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11476983971) (lf 7379508360984463310872) (lf 11476983971) (lf 11476983971)) (node (lf 106115691389105) (lf 8855419045659984740416) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474425509) (lf 720658409657204758) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 2214731785) (lf 3342681) (lf 2214731785) (lf 2214731785)) (node (lf 15637880969) (lf 7084360458003596869660) (lf 15637880969) (lf 15637880969)) (node (lf 98531217821735768159698950) (lf 128658296356966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 7674737332057157451802) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517546404981246148614) (lf 1080947480969019403) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62126769446959) (lf 8633895976193365557292) (lf 62126769446959) (lf 62126769446959)) (node (lf 129756332327052) (lf 882806691161735176) (lf 129756332327052) (lf 129756332327052)) (node (lf 141303419314385) (lf 828759099599880230) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 86322065875085) (lf 13422362631) (lf 86322065875085) (lf 86322065875085)) (node (lf 135802505339063) (lf 128654940913716) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106505241) (lf 720652912099065868) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 936856486981271620) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p39187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8ae43a5874a03ca8c6c11904c1235606a918d02f920ce06a882f106625544a2881911aa01f400484f6a4030354417883312aa251440c88d5240213da2b3c0a50acd482647485b0a40f01d41b280f2a40b14742d851fd842e02648fe52038ec216ca900c00900fd47fe1f7916ca3fb04a41f791baa3f700f405651f9903a22128fac58300d2128c8fa51f780d247d628b84f8a2c7458c06a4839907203528f9c0d5105e255440c807ea3e301a40cd817ca3df207447651ed905e03528aed15d058924fe4ac893f0f3147468e8887ca3d301a48f44899903a22628f5c0ff010701a404151e9808201ea8f3c19b01fe0d448b6519988ee0e328b6c0692332242443e82c30026001c8b6519980d220844259198a317462c16348b3925a22ca8b7c0d522de093a8f2c84710b145ce00c80d522e61ffa444c9091111217610b809910b9232e4a288caa3c709e41a348db916e236a42ec463039a22d4484885ca30f461c06a4831906203528bac0d522ea0732859c0d5216616c28f0c0d50b6e42ce859882ea3bf473c23e51dda37a091a8edc81d10510c3e04d830ea3b3211c43451d7925a221a8eac8f3116e20b28e9c88923a3242441551ab813e043c1a091aaa39f252c45e4807900e23ca8e6c9091009472e3d587caa1cb257c480c9591201252e4a6894a906f20dc06a4881910243941c451c9a27e0f4a8c1c10d2305256e4ae895b2289471e2ce80f2a38b16a43224bb782162eda8a8c0db01c245428e1c073045e0ff40c451c1862203548b98882a37f25544404879928a21e28dec869103b251440e51b180da46c28ddc06b01aa46340c151b9812e0cbc05651b787a646d689f87caa367220c8c9838aa1b3014c86c51b1807e01ea8a0d1410f95209e4ab8826a2ab45541c551afa12a243a8b2c79922ca243a8d6c4bd0bb546ae02d80c0a33b026c0368273233a0c4443b91a992ae220a8c5d18b10f1469e036919ca30f20bc4aa8824976f027c02880c090eb1c945db480b91b6201e06a880b10711ff643a887d0ffa201c40c88d9230d469641980d4a30f461c03f51a381aa13e441991a1928a23528cfc87d121223628cec2730589466e25185f109fd466603d800502f5465e0548389232b209c8c9c957112d4646052918f8b2e03ca8c4d18901a9211e4a28846a31b211c8c5c9451065462641a90d502f5226e403889aa30f002427c518589a61a0a8c1c09f040245428c0c955108545fe035804101fe066c8bec07b22a703548a98818a2f724b442d5169a2d221d28bcc21502f545de4aa887490af255c42b48d192aa23428bac85722e7255c418517190ca09228b1d163106d45be8a9886490932124496887aa2db05ec03d916b908645a64aa8818a2cf255c41e516592ba24f2864c0a52191458e1619161900e21f28afc95f12472564491515d90fa03544038836a2b709cc16151598dba1a0a8abc38922ab035444a915392aa20ba8a8c0590181453e21487da926f258c3b28811902224da8a6c7ab102e1faa8a5c4e30d05452626e85daa133169432448af8f56426240ac815115d0a0614082830f4d205e40b895aa28f02d42bf51458f561fb28a1c7cd22830f5489fc949113f256444f513d8b9e44ca407c94b101e22f423c48f791ee205e40b89470f9944ee1bc8478a2731ee427885f2a26f0ef41ef51358b9e1772899c4d70bb544c60a083d4901b203444f83d5225f05042ee512d8f821fd421287dca2271fcc889512b8f561f32894c6e50fbd449e8668038a24b1edc3f65123917222a64ae88a8a24303c4323511f82be177288ec0f108e52286450847b101e22f288dc95b12ba227288ac433222944661d983d4a22f02442a15115877e05941ef494182f20fd2429c9410f31204e4098852a2271b243ec51118dbe1f62887c80f115a0fd2886c95d11ed442e225844d07960c92884d1050f4d441e43183ad929a22821ccc3ad073203ca3b5c76b0fc9441601980350cd9440e12d80b5040944060bc85f4a1ff0e1c122847ca1fb0dac19250fb8e36138c2bb50f98e22157c2bb50f78fd21d8c87ac95b12ba24c2879c7b708b20fca878c27b04f2113a877c44b089e028c13c836d064943b6052859f0962159a875c42d07b943a6096816ea1cf21d4872c9551129438e06d80df0c8943862d290df8462190286ec0df01de098286dc5151b51140e03b8502a1b301c408981bb0125435e46b90d5925a2122869c5050d3b1a7435287a6a1a30efc1ee50cf81ca03ac01c50cd84f609f43d350cb80ee167c28150c98b42159a863c3db02dd43162d480f2a187089c32050c18fea1f8285fc7bf0fbd42f62c185b4a177044c11181b504c109a606c80e704c9098e13480db04c542e62cd85c4a16f03b413250b582320eba859c95511d142c61b4875aa15f166c2e280db0c89190e2cc80770a4e12a4282463f8c8603bc31f50a78b32429a856c2272157166c32250a980e2045c29a8092a14f14bc2e250a585720a9401c50a38f9619d4850c94912232564488509f8e3e1f9284ec7a50f3a08a41158412a137018410450998f961fac84bc947212b25744ad50938f5e18043e6509188561f72847c13d03c942363d887cca11717442e98038a1131f343c883d2a10f0e0c3b4508584fe0dac16c508398da17f462f5081985617f460f507f87060cc283ec4f10a45) (ReplayFast.packedGroup 6 0xd7410b9162a5b3089413352d78466191a8d8c0bf04091abe33591b08d531aa435787a6a5ab182c32452d38b9e18a2968c66d0f4d461e8c391a6a59f089412f44b5896a12cc3d3517581360d648ba52cda2d20b12965c3ef0246456c424817aa59312443f252c78b321412243c4870fc94b1626b8092a58709b48f4916905854b061de83dca57f169428552bd8a52141295dc58711bd4ae6039822f01e549761ab925ca33300f428e919900f94ade0d9816ea56b06dc12f52b383d602aa3bac7170eea1f92958c7110e11448e8918478a55f197434152ad87362eda918c07324611df63c0877d0fc94aae07b803d00f54aa610b81cca54f0f9c23952a588e64a8e1e2844ea54311a4079529f86ce08cc914529d8e2e1f9294dc23321894a663ad8759252f198c3845295893a13da949c74701e54a460968190a49708bc039924aa51f1a2c282528d904e219a3ccc5a924b1129e2538798a18b0dd4862528b8cba1c22944c70d0e114a1e8f785b0a37b46f412452858b4a140a8e9c10503e201148e95283a33201ea8e9c32b23a54a062cc8502a4ff0f4c44f88bb08f149f63bc810d0b891de63bf87790fc949ee3148648a4f320649215277869e490c92e8818a3b317ac12491d902f949d685485e2a2e3237c8b8527382aa0a7401c4417864e105a938c233235149be12491fd10d149b64208802a4d71c2432e866b057549a6254850aa4bb09cc92e52678d16142a932d0cd0575498e40e807ea4c312a428251e7820214848f3525f8d020c2292ed1bf0625496e404889ca4b30dd43ad5257893a13e292ac5990a15494e1179251825a062291bc133226546ce1a791b3062148ae38887e4a2ff45fc47551dd841a07a401f91dca40b1c4c1a351d38152474c18851fd907e052a440c09b065209bc44051fb823609828fbc8c108f512be25784ad0f4d47c610c88dea3db01ec8b59178a3cf1d842c485b2a3530dd4239519f915222728cec7f30fc1466e1a8915d81f6011c197915ca333206c41380aaa32f066c8bc441783ce0302207c40f0f3e105a8c5d19f09f1461e43b917fa3520c4a440c34f1101457604b9196906b025c41a50db812e461a869c06d22b92576036918a92b301dc869480b8b16202a3fec06f0ff9255e107917e90b70d6442d4955820648124a6c5870b6d25161a9919892870d748fe493d8b1a466a49cc20f246d24be03b922a925b083c8f84927841e479a490c58523ed247e04b91fa923b0d5c8ce49198a42436a03fc06900fd01ee034807a810301a4040407d80d201f20e6c09903990b0e03682c2815b025c056431181360c420e7c099039d074604c81d089f701bc27d44f980de13e2054c0970151153e04e854e89ef01bc27b44ff80de13fa27ec06f09f90b2603682c8858f01b4163418380d6060a0bec06b02f905fe035817e830301ac0c0417b80d605ea2a6c09d0a99154604e85508157025c05540af812e02ba189c09b0625154e04e855290a725344294913929a247247cc94d11f122b64a688ac90a32534428490d929a244a446c959111921864ac8860900325144004873928a21ca41fc945107d237e4aa91ec8ff725543fd48c392aa237a460c8c31181229e46188a69127230c4494903921a240a253c939094d245649c8926921724e448f48dd92722372484c939122920264ae8808920f2574490490592ba246245bc8b7121523fe45b88fe91e722dc47948cf916e233a47ec909125d18be496862e8b9b24b42e648f5925a241a464c92d11f921ae496886a8fff255c3ff48c592ae2322438c95710e11e664a18798901324f43cc462f920a18ba2e6c8f50b99129e46284a68033202400c4805900a0062401c8030031200640080188fff1ffc00c47fb8ff600628eec0ff00d24772927c21706b2118a8adc06d22b545e6094806b22f149161069244a42f166490b50fd814643f2888c7f32221429e08b90a6a49b046c85c42d980ea0b62192c0a30649141603b8504831301cc0c4418f80e6063a0c8c0730321024e03880928183027c060418d80e606320c5c0730315423e050908e83cb02840f2450780ee141a284c0770a11444e3df9112a19712c4865508580ea4212925c375238d49260d38248a48f01cc11181b7031147768ee807aa48b026409281e9039946c63348038907b00fc08091b11036255c41e814a912324e44485243820246c2920c073044606d40c4523f8e3e0d1291ec353020a11dc1c45193826e114242dc09b042e216c0e6488191020c4a441d193110548ee38f85768a1701dc28551d7865e0a5242dc31323ae216a45ac9091169239e45b88e6a47316f42bb485592aa21528e6c09701f60cbc02380a890fb00648e6887ca46f048c0ca817aa46b02841169228a46704bc01c5231844603ca917c185027d42a602b90a8a45b0dbc3ae4835865e03ec8ab42c580da0b1206ac83501a948ae08e859901e548a608e92278b3603ca8c3d18701590e561ca80f2a44b0e5c0794841925a2102911c477048d210e42189551076052a910c09b2375487e4688818901701a404e880b23e9487642b88d2a437109c2085219a1da1afa90bc0750a5a1a9c28452158d26484e49f891aa423027c052857aa41f4764127518ba31603528adc35722b5483646988e192ae2382905c0a306c603ca417c06901aa20bc4aa881900fe)) (q (ReplayFast.packedGroup 6 0x17fc5004541a1ee10e403a85411f6201cc75f8a131a7e43dc07480e701b252541338f47033610a44b983ef08e641022a0ca131f4e34fc03980771d6a1464500807700e21b9426b85409f4f43dc21c8a130bda34fc0cf90f7292a10a403b80e700ea3e9c074897307de11cc81c5495887a43da69fc07700e601c46dc8d3f0bda369a87bc0712926361ca4994949d771ecc87b49fd80e601dc07580d90b8a41c475d905d0a3217b44fe50f78e5643daa4ac07300ee408c8078e9d0a3217b44fe86e52051524e075949181ce191aa47cd85033a34daa46c2c91092060aa45d4870fc952260cd8f32a90f03ac06c87170b89521606c80eb0ef21712a41c077201d520603a80730f820f1420a547f88b24494a3ec47928f723044b25479913e0f52a3bc07500e60ef420a541981d60364a0c5475903e235c28b84f7001201f2a39c35121a51ff63fe82c4a8e31e843d28288a8df0f14225546d893a144427b546b84da51a61af82c4a8cf16c4931d26311d95196028810b0125518e011802b006200dca30d08b0bbd517e8678504a8bb169c282545b81be03743ae54598c2a0742a2bc2150252060aa2ac06b043a20daa29c4b90f4d51460d7818a8f170d5c16447878f0e1f8c3c5544fa6261f3aa26c9071139512e0c58418a89301cc0c5802d01e5511e4a489110ce549562a092550a8951163e084290fb9510e3278672a883107c89b543fa87e242433a878f0f2a1f2c89f83d6a87f228c4a783d7287b1e443e5543b844a4ecaa1cc55f0af91b1632d86c4a69b4d341ea54378fc615642bd54358e4a193c9ae86eea8670f0c0ac83e2a8631c7c05f834689c3133c2708038a85f116423d5297814a028c94b542d86f21d92a15cf7b1f161bb47ca5429921a24d2a13c7bf284b1fd43ed54238c9e19d49a9d353122d508644f83d6a83f027c051871d056a0d22966d2cd00fd1b163628682a83b02940508626a837128c8b954198ede1712a0bc091038d505684a87ea8e171c24385870d0eb5504e39087eaa8230abc342540f8cea503648488a2a807027c05183a32805502e1d9814707a9502604f80a1040d501e327867492831ef44a05405814a0284969469b8d361e9aa01c719068d50063d89400a21f443c4b0540187ea1f3440a8952a7ff17142bd53a5807a4e9403e53fd813e028410253fb90a625829fcc1ef1bfd4fde72e8ef703de38929fad16b02f50a1614282870f4d4fce04d834f106d4af625492bca7e3163c251869109fd4fbe34884fca7db04a446a53eb813a163446f53e986ba087c8d2429584da0a529f3c7b30fd54f9611280f2a7c7046411380f2a7c3169c284508988f622ec45e889f129642224adc95b128d4f7e32790a2a7bb19ec9edd0a10f954f663278678a7af4c0c37853d58eca4f4e408894ea7a34c4c84653cf8c9a195462552e9a5d213da9e6cddb033e37029e5c197034a3a4a9e4c11b021a37629e3c6ed23654f06240822527814f1630a854ca787148428e8eaaa783037423953bf844a4ef61b38472a77712a42bc5393808e4e4a8fed1fd10514ee68ed80a8a76f03dc01e92f903ce02aa9dac04d02954ece051836d01e54ec63888704a75f040403d53ad824604a46e153ab8f4a17729d4c7ff10354e9e03d93a59036209c48f48d580d623529d1c1ef23cb08540e691e502f947e68fc830ea7430cac9cfc273061d4e760318038a73719949ccc7c30f4d4e5e06f80dd0eb14e561d0871f016e0d1a441c34f0712220c1874311869e09bc1948310a7270cbc0569195a32a0e2a9c8c229026a06429c7c5a50a114d862cf9360a71b1bc49c5c453061a11229c4c465270f0f1422446358c6a1cec3f45385817e08229c1c64d0ce94e0634a937f920a243a9bec43507bd4dee21c90c0a6f305741ef5377854e0f729bac165085e0f7a9b9c7f50fc94dc639287eaa6df1e84341536d86da11ca9b5c5cf0bb54da63f9929ca6cf1c343f253658b521d6a9b1c7f508761f729b0c4b10a094d7e3ce85daa6bb19cc4868924a6b7046c13353598fe61f929abc7950cf14d5638a878ca6a7229c1e9535189ae178a9a7c94922554d363ca8672a6970efc22753498c6618629a3c5cf0bc14d1604b809b06690f9621783e4a68702fc0ee8206a683173c99fc4e30bc14cf61d9845907e94cee27185e2a67313642f15337920e222a99ac1dd2667157c314533189c61a1a997c31d089d1bce39286f2a65b1974381532b88a6112a994c55f0c454c9e0ee8624a64b02442a253238fee0ea424c5321918a23aa98fc9490f994c763fb87e4a63712f4339531982d2178298bc6610cbe00e298ac5cf0c450e9604e809b0de50e4e1c983a4a627473c23d531182d60f8a19ac38306694c3e4498336a61b138c2ed530b863a1c12984c31d08914c1e13c8324a60b027404d9300a607252c49253018c9e1bd297fc06d11b246848b091a5001e0b1297ec09d0b1e237a97dc09f021a03ca909d2130d294be608d8264a5ef13e490f807ea5eb089c08d9226a5e701ac2f8893d21ae060a978c1f101514bbe3318702a5db20dc45a8462a5d7010c28984f925d3487c03e5241826a4902973c71f0af94b9630e908ea5c7037c06e92590cc61d62946c0a9251a0922970d0c104c94b7e2138190a5bb086c1f7817aa5b712a4942528b8e1e4a2a8d9c32904de46ca8b1c09900da) (q (ReplayFast.packedGroup 6 0x17143bc8eb69aeb073c291850d01d603642e28d751aee01dc3bc877d034200fc71d8fe51076476c9214d7781d6036428685c5290e15ac03b87e50ef21df43b9906b06be068407f807700ce41647f292fd24f135d607580d90a1a171403b80750ef23ea268fc1410bc5073e03b80710a463604a6e81cf1b4920ee0f8883a92ef036400d833f018125c604d82730ffd20ee07c80aa839f01c403b80731a7606640a080e7004e44d441d8d1f039e35240f281fd12ed073e038807700e634ec0cc8141226a20ec68f812301d608540be884510ae073c4b885e30ade3684a2c90c31b4d25c6038807700e634ec0cc81411aae07040f48970839f01c403b80731a760664091821502fa21148b388571076347c0f3814b039e01346cb856f1b4218546ba8da692ef07044bb4d7581d6039c320483b80e201dc0398d3b024620ec9d18d4890770114038807700e634ec09180751ad6039c01381e503ce052c41d883f230220a496e817d1b1e031422280a91aee35d2a6ec52300e201dc0398d3b1b4a17ac6d3814129b9542e3ce85dcaa031e842f054f98bfa150452454ed8fc615fa6bbc32b065a35dc1768d5ea99f0fbc49351bda37a01ea8cdc81900f5431e32d86829fd7253c3e74d2d86a24552695c8070b69286613682c292e71cac349496d8e5611649f346bd8d7a360428f8ffc8d7b14642888d7e8a47148ca7689730d7a25b450c8d2d29f1286603b807100e654346d2496da9d201dc039896d14321484a858eb0943301dc72f949500e6416c7f18eb30b0e0d4417a8e6723363cfc4b7895692db53a403a807329ea146428b8faf1d723f9c17a896d299e3dd24b9d4ed0a4634ac50c850d290a25ca4b6c59100ce08742f8896d1ccb04041a888df11aa2064002807a92e725cc03a807300e2019c013801b1cca53ec7348feb1f663b042b4857302020d4410e906f1c8a4fac01e8305104a206405583db00f6079c0c9816e9ccb25cc28680eb01b217143af807700ea01cc0338027003639847f18eb31f4a53f4080821d06a215a42b990571c6e02742c693eb007a4554412881901560cbc03d81e71ee2064c86349738a1a25cc50985fd087a292250ccd2b0a46143407580d900ee01cca6485c52832286428c950b1d2d286603b807500e6403474d8f8f204e17c434886cd143134ae2918d2b1a5b540403b807300e25432695c50d00e252146dd46bd80ee34ac73286bc9a5701dc0388d2d1a55543669d950b8bd6284aa80c5e9142553b628680eb01b253b4a8094e980ee53a4a83d5070a32542628b901aaa0f4034a82c521201553b6a8294eca95b01c4a7a94ad0a2a36daa82c50d2a0703ac06c95018efa1712a7fd1db015953f6826851f20c553ee289851920a553d628c94f4a9f301cc0388d3d29ef17c450954ed86f201dc03882fb29ee2464a7c94ed1b4553e628c8db6a9ef52b4a7694f58a2e41caa79c27321a553c614883d9281a19ea8d3c357234d4e9e080807700ea3d3c7048041065e4e9aa77c03d23d953b603b8e5f05f63f842908fe2a9d7256c8e554e980ee01c46c08d850a2a360aa73c38b10e2225aa72c32f22a9538e6d485111b39537e38c87e4a9331ec48da9118a8df15c43f249fd83ba51ba291c5230a1a03ac07394990a2e535c51d94910c8e1b344fe54d789e2284aa4cc0eb01ce01c4a6b94aa8a4725bc29180e700ee01cc03894df0b5a5254a6b90631b4a403475982f50206399c17d8fe306a2466c79f9499041e249c4ab897923fe0f9c2c48437206e46a4832519b81ce036403b81bd04c2099c0f3820108ea466c71b54df8a82537c07580d90a1a171403b94d70ef2418aa6bc54129ae2922a70c949113e4462a6fca4900ee535c82d549580ee01d47d294951f45399e7b885211edd397e82f852120c5148e733807700e234ac29186bd9cbe148473045239cce1af42d6850d01d603642a08a490b8a1b3451d852329af17f450945238a8229243d687c9129e251c46e910d0a4612f42f085c72272284a732c5190a2e3992733d4d70a32399ca6ec0eb01ce5302a6dc7c929b320244a34d2d9a5e145469654d780e201cc6918d2f29ab17b450954d391ae468486a91a5001a05f2a68c35d23fd533e03a8faf06a201cc75c80e701b2064c0cd8f4304c2099c0f3820108ea457472054918a3203aca489076a99b227c1ec46bd80ee398a35cc6bd0f361ae2a65c77f0fc9532681285192021531e2898ffea98b1de43be8308a987530c76781ef1bf9530e0f881e91be1530689a8640a97f1e5c3c885f2a97b066c72554bb80ee01cc73e81971ca152e6a2387cea96f1eac3f454b58abe1c0aa59c61f0c8952c638f80bf0afd52be1369472a95b01c46dd54ab8c8e36e2a54c4731b214fb6251854c9a8708549f64d25913e0f4a68ec64d0ce5346e68d8d271a3207ac6924d1b9a3634740f78d429a3707c40f48d1aa94f0a4433d51fda3fa02aaa52d4a11b0152062149480a5ef005c00392f6a947010c03e84c7118a206aa50c5170a3a3ff2a4fc81911a213daa12c7c1084a5092a4ec71d0fc9526e03b80711b72145c830549980ee01cc28b8eb303363cfaa4bd1e910320b0446f527f876649fa975c49d25d5525603b807500e214542908d6aa927496c1e950f7a81a19ca7d3d3532705226644c838a8a83524c2a04eb588a610624b9c9791426) (ReplayFast.packedGroup 6 0x21240c04edd84da0d741614ed58b9e1892761c7a7095e3ade3338038902f1eac40b4eaf89524a02755c7f70f113aa624f854c9d231a84a2e4e85822e14e4049427f84fe43f2741c0f7277201ea73ec5a12965399e09a91c29c731c44334855d0e0538d601f93ae9c6712ac2ed4e2d845e11ca3aac27705b11d4e3a980f10ea9386e18e83449c1f19349c1872b2701382e43888769c130cf46fec05d018137d62c2849d0a36012407e8de5898a4c842d84dad80ae14dc0494da18f5a1934a2387ca8a931934291d4d90f95019e3489468803701d4039850d0a46006c2a480671b42146401f85130a2e3a2c7558eb91d8215cc17d8de71d2603dca0c8ec30d220bd474291b923a251aa6d0c07300e234f450985e929f121ce4148873052d205e40b87e89aef07cc1244d75901e1f3a69fd161058925a630f81e492cf083c08288d490870c3c44493f2907b025c04e8e0a89db07c40f48df480cf143407580d909da17143bc801b29ee524403344ed8036019c28b85190a46050407580e7142617c4a60907080cf019ca6a801a80cf148c091801b00e220f40338d5b041e210c2c284ed0b1636cc0be8dad108a15a44138d9b009a20ec2b58d20908720f40388523028201cc03381c112ce356c2a4801b1b76083c03a80711ade048c07580e705f635e41a8810511aa17c43238d3e80cf20f42a4801b0a4601c442194ad1b66143c2c28d9b1aea25a46bb8da1024601c40339189012e0274690856f1b59368603888431b66148c0a080eb01ce0874a60949a92d301c400d88431b6615242918123107a16144b480751ade03a407383e707de52a26bac07500e235bc1a88d749aef01c40848d7585f635e24b4c07500e235bc033848b090235e46c8835102120fbc10d918912ce108c4b448438a1a03ac06c85c510861fdca45484380e2039c06c883d04ca03ac6ba8d2103ce52ac29180450246006c42183889aeb01c428680eb24fa36ea41ec0710a4606546ad819300ea35bc2a4814101ce036413384811b220fbc03a80730bba27243ce87a508311526a74807100ea143407580d907e353142e24389843a073e2f8817c8037073c03b801b0a1a541ca4294c88037073c291807700e620f46ba801b27963f8c2908fe11fca01dc2b98e1b01ee00fc1c4881b00f50e2607b807700e63a4403a8f81007e209c05580ad05ea07bc7ac8eeb065a3bc47db92c3088a0fbc7ee401b8a1a35d41f88523039e00fc03b81011b42065c0918d770a9215cca4a83512486206440d882122ee459c44d82f51cce09b4162868b01ce036400d84e30296079c060832707120e2c23a875f04be10f4373454980ee15226bbcda10246065c073807700ea35dc72f8e3b1f52490c40c881b2302209c96e903b09024eda6bbcda1032e040401f850d00ee3794a4a92431032206c8c0882705ea35dc71a85211c6d37962b48197020200fc03d88191036460441382f5274e0d446bb8de50ef249326bbc077015602b40f791b9065635dc76a84451ea5379603b80671c7238cc10e93ea9b43040401f807700e63acc29081a51d6201ec75b881b104e15cc6f280ad065e0bd47414d7780ee01cc7418f6b02464b726bacd1f0a4525de1c1847c907b0bec03b850d2a06397a2a4ce5f0ae653f21f8c07707e23cb42a48f2500ee0bec7a045498a4601dc03983f11cfa048c03a8f190282073ca5d924306a220648df918125ba3ce42a4883d1bfa530c22293a11e4120f629181cf07e201dc796854903ce01cc73e8123028252ec03a8f19248620648c092dd1e72208444d83510202036400d80c1064e0e2423a8f4100ea01dc78c94bb107a0bd4788483d81d2039c95392c28a9301dc0398e7d02460504a5d8075107a3c621f8c1cf00ee01cc6ba83f10a92083c75889718a423aca2a4c1cf0a46068407f803f23790fc66ba81cf0a46068407f80d900ee01d4039801b03ce07c40f483f11f463ac471a8eff041e0304193854923560cf47b78fc923d209b41ab91f88a9301cc03b8eb100ea3e8c7f08ef1248647fc40c9035237e11149cf8fc887e3148c0f881e7039e068407f807701b201d40398067003614746d083f11d2e3a246f28ea91d6e03042b7832705f63abc7488ef1013a160c92188191042237c44d84a784760e221f8c1e70a46073c28e8da103e201dc06c807500360fc47c48e091f363ea406082fb0ade15d47c08fa1013a160c2538977088a3d3c7cb835312ad129e17d82f506890fc610785230246079c0e7851d1b4207c40d080ff007e01dc0338d771c3e38ec17d8e1b1de2490c49391ff1032206c1f883ed1c5a4604222892d1c1e026c93b897111be172c2a48657094d35de073802703ca35d40e7852301b2006c0608edd23560cf4a74851d00ee3bf47e3856f05f63bec7b98fcb013a35da7e3c51d00ee0bec8264efd80ee161c2c18efb0ade187c8254efb80ee0bec82c4edd9df63bc4073802703ca147403b856f0c3e412c2c3896f1db93bee778820f0a42068407f80771df63b742c190569df7026c04e8fc7088a47fc8194ef180ee0d441ae83571fba11147db4edd841e068407f803f00ce45f26d0c1e9034203fc03b807500e6019ca618edd1de239c477d8f03041e15bc77e82fb013a160c775924306a2454a6bbc35712ad23de3d788f70be535d66ba820f00e601dc28680eb01b2)))) (q (q (ReplayFast.packedGroup 6 0x25244a38953041e227c49188a91182560437790f308f21cecae7c105295d57362e7912f1141572e2e780632b93017c2f0532b83964caaae3c7352af6457c9f355c58c6656e2ae1c3c50f821e9aa3ad47506493aae38c8eaa901f203c3e555c18e2a165cab58566aaff1c54876865b0d8255fc34185a309a6159aadfc473089153a63d594e92af556f622c927e8aab029407880ef0aaa00e423995bb879a11229edd3db288556461bc9590ab7355ec8af95b4ab6f096410454758cc251d29abd35707a556d639a87b30fd1536e1d994daaaeb0b54aba55b3873e50c2ad8c30d069156be1928448ab5b0f14227955b03c955760f2955d08995136a2683d28dbf1b7c3f04425878a4e2423287c1084a09fc20855a989e217f4ad487ccab5724144a355a9929e242c34955a78c9a1eb485155a587661eec404553b913e248ca9d83d4ab47195439a9486ab43230444988a708fa568419c513b88a644eaad0c1f107b1567e1d48494ab3b50341ec559b8dae1e32accd47d2a2d565e3e18414ab2b311cac18bacaaa355448465593876647268e487cca29f1fcc8a75591846e11f2ac7c453089148961d59224ab1b0904542514f8f821b848a7558b85aa486aac4c29116e9561e3d687caab0b0de43c35583852256061d983d2a8a712dca29557f8d82559c35c82db0f0d55f614883d8aaf7195439a86eeaaf31f6c1708784aaef0f14232844aaaeb1f0c81947838fe6165c2d186e10f0555ce1d9956caae350341eb556f8e6a2f5a450c459114112e625c866caadb0a2c1e9556b897212acab4c6d70d05559e32d86c10d0955962eb81e30c49558e1e2939aaac314ec02b8542a3ef47dc4b2555f85560d12aaec1e52549556e1e2847108915566224955784560792aaac01b1401554e1c9954f05460d12aa8c3b32391553e1c980392a9b02f41a3554b87260d141a380bd053600e2aa4c4b7027a433c2b355478ad2165c2ed85d10b9e159aaa2c5fd0f91550e2cb85c4aa83037c2b3553f84822b32a9ec6e50a7552cea5987ccaa771e5437a5539814a422c2ed85dd0956055c01c553783b2081a89fd13f0f9d54d62b385970afd48be0a9922eaa6732aca98c603159954be01184e5017a159c2dd857eaa5b03bc2395233814a176c2ee84ab246554ae12093d0aa5307940778566a633139498c5527924a2434a215525825e05baa48c5fd19a14f4622c93d09417006c50553a183c60c642e793a1007202dc272857f0bc20474a48552381e2159aa90c73519d9547e22983f2aa2716fc0794f6ba9620de42d68f6a805700aca89551d88a61fb28efd1df0f99546e11b9384aa330e7c1a555178f6e11643f5551584a603caa89c0eb0acd52a605f94b12952165c34195118972159aa87c5ad0ec5148e32a87ad0a45543625c84ab0d05541ea6a93cba7962582362c4d90d89540e395914ca9fb104ca7dc229026a0792a7cc11b0b8953de8e487ce9143228488c54f592921f2aa74d0c31249538636d93aea18f1b0c86354dd924653664998762a74f0e6c9d354d58f661cac3f454c986120cec18354bb875a0f6265fc7250e6a32fa680c7250e6a3402a59d4cd129152b6319947ea95718cc66754a98ef215faa4dc10923c1525679281c6a923017c1a5548b81da099a4adc95b0f99521e2788692a90b1c9440b547584f21a1aa34c39b069532f665e8cc0a8cf42549dc545d8d8e1a12a2cc72522995146031857ea88f136c2bf5441914e0f52a0cd4e121194fe64539118a7e71bcc39293ef922a258c3f553e989ce0adc34346d58b7a1b5426c853ea797252c8e553b98e564f9a9dbc22101e53aae1d18eaaa75f0aac34453a785560d2a883d10707b14c0e98186f2a7470e741a553a1862a0784079539f86de1d629c0c10328cd4a3607c928ca4e70ab493951d9842647628bac21722e93bee0818efa92e71ecc4b9537b820651d29a4c06d27d1492607f9248a5e7087497952cb84364b2a8e9c34f23a5202e081880a9dfb027c77e4e1b8e26386a8dcc04723714cdea7d94fca65b0864a2c429580820a52990c59327dd4c3e07e80aaa3cb04a48f252f1808a4bc297cc5c92691466607e9198a3bb06848ee52f786b20c3a4a6c107129925160828944927b01bc49e4ea98b063aa273ec22d1cf938260878e089077011441d52e584465142953c459224949f611392f8927301ac49c491f81ee247a93cc3bf089149de387932c82bb0574a20504b845a4b9281ad277012e026c4d08a37206a29024c8c097013626444c0904b131d49de4d08291146d490e17c82ff0f0d47e634887fca3a3077431351c383ba18943d2844ea37b1b8c29f50fd8b520dbc07950c585220cda861c94b0f95415e0ee8ed4a0974c14148930f125540d619b9337260940ce1e284109fc310f43f04fdd8fc63f2e2ed8fc98f3a1f727e3c6e526f53ede3da87e89f531e743ec4fa192661d92419c833000600449744f978f8610543d186ba9f03066ca684f6b8ed24f4c3e74f5982021ff27a9c7a508293d3e8b5807c9e730efc22544fb893a13ea792c18f25220722790c32924793c662d1836f0dfe1d5a3fed2f70ff91e2e139878a9e230e3c15d44ed89da4fe47694eff8f86141a65ec72b0e4a32f272fc44f067643ba48cce5f1b6e24646dd4e5fa9ea397a741c03d1d053bf6038810b21893bee29085b69de3) (q (ReplayFast.packedGroup 6 0x502c56c4a0ba6d2551c48185cf20ae18942ab855b2aca029471995a10b9e44cc5058c871a0e2ffc67c8b4d0bb61eac3e5894711524254520855b0b9e029425e84e5007209ac1e58da119fe579c62183b32b9a545c95390f30476090c2ca835f21a538ce2e7913314161c5c27190890d8217842bf805901820374087875d0dae1e1a713cd0729662ffa61ecd0717fe33e4a548ba892571984ab447838e2e1e0c2b384b71c6524a620c90330856062a481d369120522860a382411141240e98f8c032bb2240c38b8e272a75240eaec95a10e2e4c7c713802b21da02942a3892b0b8e1e743d087a50ba2159c07880ef0b76168caeb908b28ea563c239910b0892072c186827f26021afcaf48929120630f4aab8618987b30f422c8c80ab1f17442b385a301de174c3d2879d21da151caef958f08a657a2ac7c44904fe1064819818b036e057c104957f8ade178aa3ace270ba2159c2dd87a51c4e4c7c38b854719fa138cabf94752b1e57a2495d5a1125656e467e864f19d6322c5d68c4708b20a441d987b72b3a56044b0889d0fda183440455b9ab8215541e595e292571c5c1e295b92a8e578caf38cfd0a8e24ac25e95e908a611241869301124a24349ec8291175957a6ae38d029257151c2f0857f014e07fc227830d260224ac44990c51759579e3e186670f4d578e38b84e328ea17842bf81ff089d576698f8e2726b956ce02c810f0181555e3198cd4a6bb33ac3168b50a63f568471395d9006600dc2b380f101de4c7c18c95b32ab94c7e71395d9263e4d74aab55dd84fe11229aec0370ace168c2dd80ef01e20f2c01095a10e2e00ac87680a50a8e57745fd95e3097a579c5fe95ed0c9e0c349ae9300abcf193c9ae957aabc700dc2b385a301de03c41e590ed0afe176c3ce87a12bc62ff435f95df04fe56faaf1c0a50a8e571c22985e303fe442aaefc7a10f3a57baaeec0370ace16ec1e5871709c651d4af3857eab5b0f14ad6812f089d576671395570e2e00ac05295472bb200ac98c9538ab731c5c01580a5078a551cab581d92b72576684595d781765716272857eab73029498c8039095615fc0ff85e0aad7113c225836d06491556ad087170056138cae0956b28ea56e42bf8567078a02ec2aa55b98e2e138cae0956b28ea15fc2b3844f017607648675557a63e389ca74cb070c5a2fca98fd5a1263d52a63d5829129654c7e98f8e272bb252a4a7487172a7754bc0159539063256caa74c7ab2a96151ca74864f0e2e00ac87680a50bb61e743d087a50ba2159c07880ef0b76168c2bf80bb211654ec35f827f05ae56faa9dc7ab2bba2e9aa54d53b295154a63d285d32a52555c227553b8f56578aa54c64f0f565774579531fabb2389c98f953b29521c5ca97802b21da0294adc84ab2a72159c18c80f101de168caeb55b9a962165c2b384b70bb552a638b84e3295154ee2a38b49168a5704abf8b4b2b72548e3198b3ca63f4c7caef5475aad6548ca3a531f805643b405285472bd2138c27284ab09ae338c2b387ab01e203bc2d195392bae0a1c186827f263e17743ce8ccd0d7e571298fc14102be54eca99931eabaf0f2caeb95ed8cce57b4224879d08e657be16b86beabdb00cc1e58ec308921f0c23955e98e2e43b42a395e904fe176c3ce87a10ba2159c07885a328ea1afc6718ccd2b8b571467b55e9aa8e57a2af5c7cd0bc225240a09478abd31c5c2bf85db0f4a579e22781ff0bc5577eae88b48abb3576471395deabcb114c22655298f4a17442e9952908a1577e327862d0f56577caf1d54b0e2e54bc01580a52bc60c64af055e3873e1c5ca97802b014a0d1414d95e1a116176aaefcb9d2bbb0a4485155d99c4e5762aebccf72bae251c84a95d52b69576e3d18448abb3151c3168ce309c61b04a748ce4abaf561c67b55d599c618cc66655d18e2e138cae0956b0afe159c07880df01de51d4060801f2ab9389e71395a18e2e4c72acec3ad121a0f5caa78678aaa712f42f0554b897a4f6aa7bd0a10f914e860a091189c4f389c9a7c5cf26194726330829f0d09422638a81e12742554a360c7150cb61b043414e27aa96389c6018cfd175a0a442e785db226a12f40a0959c9c4f389c84490571691389e71390891905389e7139089aa9657442e785472266176c25e9135028256741489089171a17f45cb5089a06a4224148934f0b9e5752844c64f0b9e26745c687cf1292244444f89230cea19cc98086ef051e0a4c25e84bf06b617841878141110a0f541db88009c4f552cae885cf226644d40a08ba51956389c2fe8ccc9c4f389c844878f0f2a450a844c5470f9e25244a9892311821bbc37a832908fa11e412087e708b255ec5668c3f19ee109c36690289c4f389c3c787952391389e2e7854729ee1f3c1d9894912a630fc44f89232b420f6437786f5065605040f981470bc24224566856f084e1f9c713559dab3a4f62aeac911113e4f64aa783d8aba32fec2e791330b9e176c25e8bdf288624244a7912b0bfa2faaaa7c4bd02821782aa5c5cf0c4a5594aa785570ab61c640f080a51492552aaa7c5cf0c4a55942ab855b0e3207842e780a52ba2193caea93a10726553c1a2828b219a1ea485155d5a2665552ae8c5570ab61c640f080a5146a4e84ae8554ba742552aae9c3c508de1122ae8c719014a28d4aa5473b88b20ecc84693d12802) (ReplayFast.packedGroup 6 0xecca494431acda152c212864f26d210c4252862f11122daa317c54b084a10c43178c2b17d60ecc1488fa72d06333a317d66d0a9610949b48431094a1ed4319862f05225a04b418d008c5f59b42a5842508624da425286330c7e2f14600872526c65a1454281792d061d4c76244a58c9e079c5f98b9d198e30d467482910f6a0ecc392862f2d12239449289610dde58f41e98639113a1534252880891132e5c5bc93fb175510c6218854a8fdf4e34672454ba6fa59b4327960b26d23edc4948453295a496c93f90350fde26745cb8bab0f6a172431987250fda59f44af89651222248c49f88c10dde0edc1da854b280e0a4c402847911120dfc18747ef85221fbc66987b50b9218cc3f6895f12c22594488889f11f223049ec84bd12562b4c23d83d92cee51360ca85f48fdf0a441c187250ece1fbc3f5860f0f225134a54527f96d6300493f838328f954be0199600a95b2e2463b8c6d17a6322414887b50c661c94b40527f97d654bc600525b97e62e74674969505220e0c39287669f6f4da432796971f6e2dac5ce8b9717562de439285c92a2e59ec4b04fb78c9e496c1c1927f0e4a52b414887672a2e3edc61547678c9e257c4b18911111a248c40893d906721bbcb348766a95b2f14a568beaa4ff2fcc61a969324fd5a5e63b8c6d17a6322460893fb8f6a172431993faad2b331ca978ce8a1cb18cc97c90e5254d5a4e22c8c34ad2318cc953525b988a33a46008cd305220ecc2e487bd24b65602b47c7bd0766496ab46c0bb04115a2e5e2963d18015a261d9967b2d0f171cace567b87661ef4429565d85225972218c3bf086259ea9fdc3b327f55a169c8818d00660f34ab553fba7f658f2b41c439284d5a063f4967fa35e501a9b1d3630f3a447ab3ed66f22be1fbab3dc16b07bd59e60a081a8acef068c1ec5675897a19e2b34c0a7097a151cb34511ba54e446cac05673897a24aab38c4d10bb54fbe9f7966f8c9e1bc243ac73510e952ee14894bb066d59b62e7953b83ba18a499385572a76191aa11c29128454df61df816b26f959aeb2a8478acd316b42bc5667913e213ab32c16b26a1598e26b892aacc31684320565f8b46514c2b355138b72544a969c1dd25a559761d98fa6acb712d4285565981be191ab2bc7af16e9595640888beaca704e40c6565188a60c3493c537988664de2b27c7252b99593649289612719592e2a384bd0aed580e1df961b0072580c074847324f110ee21d90c0ac93017410356478e4a545ab22c4290fbd590e21587dea6db113c9b6844aac830e0c3b2563f920a24c21bdc38106f60352b1ec7250f6e1fa2b1dc3832b9958e618686f0ac6f0b3c35d563584de2004442830eabe309e4af855678e2a559ab19c7150d1158c63928762a733196c9cc562f8dae58b61588688ac570e0c40753d7a7ae1f2ab14c71b004602ec2739534ac4f1cd4378562587661ec41f9553b81c254eab11c59b0aae15dab10c5a10c8d4ffe04f80a501ae03949ff561f81420094b04561dabfa1122b08c25904064e440e15603ac22580ab0dc0a1005e55aab0cc661053e1a1ab05c4e32c15585e4d989af2c0558560ab85e0ac27178c0af960f1805582e9b5960aa6df176c3f1936eac2303a4192560f950a18045f5560d844a080ab05c5e30bb61c6c3d087a50ba24cc487781ff2a695826225844d014657f2b03c0a101461132b02c0d701c2099c9fe5603abfa00e4b00c1d92ad557feaff86010c063262affcab10bfa2aeaafec3cb079a00e2afdc7b10f5e3032afcc203040e04341335535aa6a15f2afbc1110b8957d65d48c872be70e0c23c55f186c60c92af7c7af0f6230aaab4c7152ad157b639294b6a71b195439a938d27cd56de0af95b6abd31f0c16a865b0d8e1ada898c5c70f2e44c2ac5c7c32b155796a3e87eaabc711941e284192066108c0c54fb78c663edaaefc5c70bb557663928949128e248c84a86f30c1e52daae8c633296d57369ea91caab831cac3b155b98d761adcac7c5a70a0554ee076823322151b1638d86c48cb30c34af246358e4a1edc8e588af1292253c4a3845f08c2248c40890950de61bbc3b287630c6a19640848842aa7318cc3f45131a2621782494c7c1078a1124225827f03aa0764494552f8e4a1ed43f5552989c6431aa5dd4bb111d52a639286ef0f1e1faaa13c6d1284d51d636890be8a7f2edc29f543f89e225ca9abc7ab1a494d4e21c8e9ca63f0e0c93fc29124fd44fe89f83d89a4b472c85189490f2a3492844cba919f2282e148943f0282282c61ec4bd0bc5282e14893dd294e1e449a9478380b203022aac7a10bb500ae4818bff141600ac481885a8057155405f8717141654bc015953906320a6c1a445558aaa240c505878310b7339c3168b4c8f071e0c68387ab10b61e0c5d48cf9052230f42ee913302be32bc713c60315a130f671387cd028225242f08911113e12f49ab485b8f061c5c01580a50ba2159c2dd95d7211609ac683885b29223344657860109ae2b44495c15f0bc5216e3d581e70a8e339c6688c3d10b61f340a080a71292081c48081cb25f1216e3d58ce71752334467c87cd0c660a444a48947111a227c4809095066e0f4c97c87ed076e216a2aac7171416570427185552a5e52c42ed802b014a54a418c908a8aab138c38b95a12ba224ac2aa4a7796fe502c53b4e339896))) (q (ReplayFast.packedGroup 6 0x150a8afc459115d45162e3912ea2034c1c93c5035982e2aa40bc8c729fb33cd47ec84771ff52eae1868baa9d6f07743144eb58ec234aa5d5c5470de9293606e80db08e5267625485069207193c37746358c6618d244ec42d26451fc60bc8e9a8ecf18c4953473ba71659ba375d49307b919e622c84788cb31c949ea912a8c6b172488046138b5a1da2308c723290d183648894d888630e0caf2442588b247dca8b43d7ac1610941eb8cfd0862129666685fd0c021292218c3d72c1628d451c842519fa18343d283b1077e0f145fd8431187d1836b0583d7084a33f43d5966d19c633343e686330f5625244a390950c1a4cac3f6460da12a33e4491938d19ee443448087ab0b9218cc97c85f50fda52dc3758453127e11241f5827f29b630fa2a5cacd0c023332252ccab2cc62b32218d3190f6257f426895ea87af10942a583b1077e0f141eb8bff1a0e2ea4621829107a6229c4a987b10f950f5e2a583cd07960ec43d283d7086217742ed814102be05a425e84a51206267c4d18a730072180c2668b8c894b152c3d284310bba05a40af85db07ae0efc1e58a852c2e180c2668bde886312941eb854b078a582c3068611086226745bc8b9d0c2656845d546138c9e24a4a4286130c6910c614884308c23193c81a8a0b16f22e745c4892908b21844ae3873a8c1b12941eb854b078a0ec43d281dd264e18a431885470cf23ad40a087f0894b0f5c327854b078a0efc1d88bc50f6212945f986590f9a25244a3893f212a1834ad0968a8cb32f143d88bd30f9a11644a48947127e42543069144894b152c1df83d7078a2f143d887a503ba4c9c31486310a8e19621ebc4250a960efc60187a5175a0ec432782912b3a25841e28c47149229341e683cb0f6e1d9c6759319007213442f0814107ae22742528809191618349534eb596f21ec432c4903852255c49ec48a38fee0e6424c46598f9a25244a38923212a4c0432c91448fe30a441eb88a3121246b49ec47678a961e94a9d46798bc215bc103454b8cf21d9c3f8864f0a9659b433c952f12064e24abb830d04fe0754af187a90f863ad45cb8b9d174e18cc39a915f0fd13ad62a587f10cf259b4481938904fe54bcabb81d52bc61f0c3ce830d0522193cad08d010de257d449249038c9e240c5cb8b9d16f21724494860114e6057c21b961092070a44af793de894b0a44675864f07661294acc860d2b4258f468447f18cf210945d682912cda33ac66a85c90fe2311c3de84a48fe310942a5966d19d619e45d682912a5e4e24abb827f03aa578caab87c31a064e0c8d795b48a9719e42a58767884a341cb0590888a97152c33c864f2cda1eac4818b97173a18cc3f88b791d6a424c3b387cc9d6b25244a38923212a4e348a28ba708a61f0c16a921b2895240e2a58a0b0cf11fc62e489290c021d9e2fe8a732cc62e322e1c6651d6d152e212966d19d619e45d682911916193c1e78cd50b921fc431f95570f6a1d9c68489030a9622e465985ff15aa057c2ee85e30f3a12f49ec890f212a1fb422985c291731c5c26b92388a971094b368ceb0cf233542e4864f0fe218fc6458679084a2eb4148955719aa1ed475a88b9084e152c229967f0fd922e6212955719aa2b54a2588b92045512ea978449089609fc0ea944a9d6b1e743e195f52c9a340a45cc7b50b92114c1fd83ff0fda3ad44b0889d117223e41ec944d08f51d9e39283830ece1fa2a8ec6672c6d536e3e18eb48cf354bcb0d867917fe05ac1f18a3f29b519e633c84252b2a54745f596130bfa135c5ef551daa3a59b4aca867917e62fac31994852b423002a8ed5950cf25474aca966d17a62dac33c87ab17e6193c3e68949128e254c491909511824e345fe967d178a116495384790c1e1bd419490a2acfb0b543e18eb517d559eeaf380389d6b443484a85c90c6617d43f6817182e23ad2b3bc1dd089559d625e95deaa3b2facb0785fd2cc62f7a33cc425180610940b583e321de0774675828b1a0e193c524961b19aa555c3da85e30bba12f403186792116243c13c90952a3a1122b34d3cb2bd9580e479886c92b71eac4ad4feb9fd619d2b00c4212b3f1fdcacf44a58c9e1292692c2911a4957d648683ad07b20f4c0a087952bbb59d42f0559992be2584b43893eab2b05ac1ef842d02d60f8c87781d507be54bc14e82ad083a580ca93c5d10bb9536e14e82ad292652b684594a989a21782a49c29d055a00e2a3ec7c305aa199428086baa82b43bc0fd83dea7f7428c9bec28b21d54d8e239837506e21ae29a9c437264549fe38b857ea2bf457c378525ba1de0f8a850c10911053fae4848fea9f6f549cb37443188621f3a421c34f10853b1608487611a0b0d548aa49298f62536a472c30d0e421bc23f8cc472d1e56522e1c4270a950eae1d585c30f0d10c68509406884b10c4b0587f126c659b46718425187e2b34666863f2d0a05e431993528fe3582c2188c8326d233ecb368ce311ca1fc461f48f5a82a24c23f8c4312c1633e43928ba50706333449486330f6a114ca3e87f091cb10c4b058c83174a4da467d838319f2222622c87252b3110c6444842508624df45ff8ba918860ecc1488fa72d0633fa444c43117524df45ff8c872cda4da46828ce7052233443da86332236310c49484530fda259446095f48c5f035447a863c8a970f14aee9032894b) (q (ReplayFast.packedGroup 6 0x107486845e78a8229243e5894912224e0c4918291133e1504524872b2de109a6138854114921ebc039807102f225e42f384370866006c3e589af140225241d986dd113e28d41ea8da1028212f449582690381179e2f3854114921ebc03a807106020de42a08a4900ee01d4038801b0f9628044a4894f0dc61b744888811148a28d49c187651b421da4396804f2702359c3488d808bcf150452487af0516006c3e58a0112921b744889383146915261388437084225e40bc89c8891701dc03a8073084e3e5a1f4c541149201d403983b10832114c8a642718a82292403b807304e23acc30089790f5e3a5c2138433139226bc1d983e9028244d424585c914410fa64bc807300ee3a5c21989af084e27241d9854122822922138c54114921ebc73d8271084e10cc4e489af07660fa42f3848b02824502245c54100362804524807700ea177499c879d0f4228d42a48a3b0da61aea1f4ce7b04e210cc4d7842713920ecc21b89e70a82064c00d8a011a7629243d7896f00e601c469e95932802450c22b814103823b0411b86d323be28ec08084f5292d09c673d8d3b0a822924039807112f218041f48e7f1a5e09c421689e7048205ac4c4427180e601c42a08a4912f2180469e8d3b1cf60fa473f80ff2d16006c3d7896f135e424c8a194b3128e1e5c1388041221a01fc2fa8819103a16448bb934900ce45321f4c07300e234f44bc801b12de03ac07380d904ce12041308475085a10842458ea3135e272474983e906ba04044278e4b007e01fc89a881d0c823afc2c89348909f079c11b8141040206a46f3884f22ba508273dc07301d6039c74d85e90c8e3a7269dc07500e63a1c69d807300ee01d4744854114921ebc07580e7084e10cc4e489af07660fdc4558815113e254c1ea87cd028217a489a86411d1934ee03980750a8229244bc86011d1534e69d4807e8a831504a4089c88a8334e42a08077142617c42f5817912f210f48064d398a8203a407380731a7225e469d9481139239ec21d8a1313ce11cc2f484591d4539ee69c8979087a01dc0398e969a7703ac06c807700e601c437086e51cf628042e28eb112e325c469d4d399a721b94aaa4e7b8dca280436894d7147534e669c89af086a5bca69cd4812de610e44f3819301b2039c13389c9076603a4039807108e61edc22c933d1a7239ec45581a128f15bce0398e9eade322bc22983c508920c3418e966f147d5bbe2f88004addb59bc145830d06895bae38c87f707461e1236ac07700e21b52b74c07700ea01cc3e196b70f461062b73c37909295b9638e95010d0d5b8e985831d2bb54c2e389930aadc313749b5487d84da21f476e4e0f8f66383ab51c70d2d455b0e36696c2adbf02fc973547d8da651f29f4c71f27d1538638e94e0a6631c6c9984efd84663bf28dcc0fb237150e63889438a5e303e497856b38e3a5aca972c12d25c9525e0369496a31301ac8c454d380d6534a8c5c6912316019a9bdc51d008601f2974c87b103e01ec00382c4800b066c9bd851721aa24b400a800525d1350e04c8d4287430154893439187420e4407956dd80a6024ab6dc4f120195b6634191c909c15b5e08d91c6a6274c4c3e556d5828e450ab69c36927c5504632d9410ada339746c281971d355b3e07680ef0eb1587e38a961f017e0aaca8c56cd813e02942be56cb8142029431456c9a66e36eab63c3ff0f4d5b160c28414ad870e5c3a68786ad831e743cf813ead7f0e5c3a48786ac3f1c5436b83d70cba452a952c0a10146038407192a52c3d56e63e182d52b71461632f9184ac5f1c54274962e92fb25f43018a04ad7b198414f82cd078e0a22b5dc40f05b61a143d1879b08255ae616682888d631ac43d356b78f861aeab5ad40902be5812b59c66105461a12b58c133040d5abe06e948aad5b555c67556ab80720764b0454bd844a4db20aac209040a0554a5e56a9877a4e6ab53c15f22695a9626a9462ad471d1438254bd814200e2801c0a10146113a7dccff120061f9c8034f5b814a52f27abc6451cfa3876119844a9c0b38147dc8e1d065a3d6a702ce0506520cbc7094e059c0a0cac7ab56a18b36191ab4fc79d2b715a7686586b8a7ab076c9ea569b9ec638941978fd4ad3308a40c5530f80924c3ab4bc3bf07bd5a561148135031152f625580389a5f5a2c72994bd1a5d5a3e091817cad175a2469e81a11cfd5a260ca81971ab55a1e20a8411045e062ab42d6210c515a061ba875c83a7074c1018223027d59f63db933cacdb17c46a1564d8ab615dab1bcf47208211dc7f4561b9fee408cb0bc7e7204d467eac0919f2679075e0eb8624ac273a6c6c28fd51f1e249c798423583aa11c41298187046958463e1959d0f4d582e01f807cabeb1054af7c1390f4d57aeace841087870f041e18038ab3b0f1cace55e38462071aacec3c9007156663ae87869ccb01b4732556fa8660f8c1e0803897b355bc5ec5595a0421f9c7fa553b8b9218cc89c552fa11600e40ab85dcaa2b18c499554db817e15ea741cd851d063892a6cc7a50821521e7fb8fd508ee3cc2a42cac3289b18cc55d483380de20caa25c8ad12c1505609881330f4d4f7e06f80ef04cd095e12b9514a7b310ac20853d58bae18929e5c713063a02fc1558348a6574f2ca5b52a188ce4a821eed41507b91cee39d9370a647114c9b852398b4a) (ReplayFast.packedGroup 6 0x2d2436d90c0930f0ccc38d92ed16962c94199919f0e2e2d3c395898b130e2d249018421115e4aa4ac38b1508c2117c9cf520396921c5c5a787c724054bb61998717164a0ccc8cf92eca44f24449139406a5db5a0c5a887ab25da10b4583871b1692349438f8af2a5db2d3cb4192030e362d22901cb510f561f8c8e58947212a480c579839b0e2612549918b4ca4072d443d58d252405467e592828b0e362d248cf8b4b2d062d443d590a30c9e1c445a6519f8fc6467c5a7871915e64aa4ad391b716a14aa63d9842d08722c1c6928b50a33f19343d9872b2706463c4888453214624cc5a8876508725b9a7e7c2d50f861d7633186b68ca7114c15e84108c33242c4b143f58e5619343d989091216204433989730d2a1d8c28782bd16661b941814333964a467c4a7894710224254199968308721fd45a591f3169e1cac9dc876508a65b9a199cb25233e251c84a8949113e2d443d5833316920fd43f584530c322d3c3fb83a90eba12541578421160e55cc58a4619964a467c4a390950f560fd43f594b7129e20444a4889f0ca618623c2c39b1c3518664a48923128e42543d587eb08a618649984653843e262c4c382ab055e2bcc583956d0ec657341d9858706fa0e1497646198c961e8c32e84492c722d321fad19f1292227c06c87210c322d3c1fa87250e560a2c14f82af05622d345a58b070cba49dc36383d30d060ec41d98f5b162a55dc09e93988c331fdc1d486d70f090fd6392872b169a2d2c32e945c86672c945a887ab233e251c84a894f1022252449195a1169e4aa45798d25160e10b419994b70fd61d94318845306f2124c4c680d924f25a5c8688f39061a017c14e812f044259bc01c81e5169a17542b2862286672d443d595a1169e2bcc6928b0725ee10b48cf8947115242544a788111292240444689111316036439087250e621ccc3958b4d1696198c9778705061a5a5c86883230642017c14586750f26194c30c87ed1f9e119458a83f307ea087486983850ed203f41994fcf885a43443908ffb1e720bc42498fcf14921d84aca46198a8e263406c84530fce3ce40e5812f0c3200e42b28b44a5ef1e541d893faa5532c94ad08b4f16a2467c4a39095129e20444a4891107364bdc99e92a8a73f251c84a894f10221d8ca5b910f0ec94cf63929068a5ef0c9c3d58b251316261c1458675280e192c5a6831d26164e243908b150ec652dc3f592c18eca087c22f910ea553386c5a652278522480e8688b068ebb0ea43fb95670dae1e343c286850d12167432e875d28b60dcc1818305086e015c29a8092a3e710e48dbc6e12181467e8e5937316a1463e9dc91af2705108e21182590925462e20d9136a287106c960510f8212161c8ab50698c9e242448a96ed0ce93e5ea6e86ee9eb3018c7ad4eb18ad2176a746c7b7233d3a2e30a8ed89d131a448084e7b86a23d626b8c7b7221e449269dc321062a0f5a524c2210142046c8c74417a552105c97b4a458212480a51fc1ff03c928ee03491f2946b1f843f985c4944308742f5968e94271644a364a01822e01c4119922693cf028c1b580f29393162c25184f6935f149c96d499f842649224c4c4890fc925e624e8511098925be37f939e909f1974382472d9f1e0fbc7fb46d5820201fa347c6632615179e0ee87a50895152607b94ee8a830b0434a448b9d3a52246c342718b2609b48c540eb8f3a44ca074c4d70bc1039e374875681b3284c2a08a4900ee01d403887af04e2036451d80e7135e006c50086d30d721c8407489c902f225e4219830906f203ac52283e98eca09a69e987ca81d701d403880d91476006c50086d301ce26bc13880e9139205e44bc843306120ea4134845913cd03a63e1841d28ed039e06c8a3b01ce27243e182710a8229243d7807700ea006c50086d30d725adcb74848b0e42213c2298979084218044f387cd07d2254c8a188c1032a11ea073c0d9147609c407580e700ee01d41d9801b14021b4c35c87210c8e09a41f780e884d301d406c8a3b00ee006c50086d30d721c841f382710a82292407580e70c8e45342f585ed290640e42a4936281d309c4074854913ce545ca2590f281d301dc03a8f890be23e4206cc541149209a406c89c90bce26bc1d9801b14021a3c51a80e90a4628fc32e870f09b21a0a347c54114921ebc06c89c90bce26bc3e589531182253c40883b304d209c44b7807500e246dc1458291060e0c144cf854906f20e7c4f3847d148a203c22a83ef0eca35c439689568bcf09c406c89c902f225e41348541149201dc03a807108660c1c14582af1f26404451a85ed0d1e3faa074c5c92dc2288206cc0e90bce1504524842712f2108420e89af0c02006c50080d901ce099c134827100ea01c44c4913f05160c141cf899f0daa0a4451a40e98bce1504524842712f210844f3841d135e180406c80e704ce09a434582710f5e03ac074807500e229144c4913f05160c141bc875b23be1cac0cd8dbe9313065c0ca8d5c8bcf09a42a08a490f5e01d403980710612103c1bc84530bce203c4f3484f80ea01cc3d1879b0829179e03a8073081e114c0388269061209c42a08a4901d6039c1d48647148a1a2c07580e900ee1d7c39595030eb617ac2f6906884d309a44e4854114921ebc00d87cb1402252437186dd1222291451a9383051617d42f389ae8beb))))) (q (q (q (ReplayFast.packedGroup 6 0xca41c557b18802373abd7c5e91bb5186e2d0861aaf5b0fec6e754f3813653ca8cdc2c712ba45dc001919aaf3b5e9cbce57ab8d22164c8d0887909f25ea600b8066af4f04241af851723f12476194891c9403162c2c28dd71bb2029450057a58ad2374abd1c09b0132372cbd0c4451b855e7e1a8806d21a620dc8aa826b04e623f41938dcb0e86111437484412ad55e7668c979b85e6373abccc21f042e377430f8dc2a59b000c00792ccaf2f1a846ef51ff9b824f348ff517fa2fe374410b8e7d1b8545fe2d080c5019e1e64b40875f0dd21bfc2d9917f1b955e56bc48dceaf2737341aa81090a2e47e46e4979305ba373abc9cdcd0a2e16140848dc7008201fc41188f314895e461748dceaf1f08bcbc68189003e376c28a85191bb234647428ddeaf1b373c0dc8d192f1714646ed52e38b0a164c6ec8de125361704971578984165e246e281b7031d5e2610693911b855e1e17f8dceae7706e46e7504f8d2212742c984fe861f0ca4187469f821216243b085b48d371a7c34d4db38a523a426cdcdb31b36145c8274db38a1e144c6d94e798e320e7cb9d47558eaa0c2a6aacf311aaa067c73c57858c9a1a5a723c19f034a069c72352638206498c8f94181841e17b40c0578382464622badc09b2eb54e9607b93a4af0347cc37688eb11c2153abafd75f06915dfe10a886b04915df608185210b6e47bc03e577b8f7e1d763a2875caef32354a699777802a13dabbac44f04561122bb9c7a30dfa113abb8c39f2edf0a2c70d576d8c8a5014079576b822e5b72bb4c24108494b7e37f857a8383072496f81c0aecf0b541845765814a028c9445411814a028c05084510f4a18a2726c71b282113b638d976482ab13b47264025804a027c018801d005e5014bb389b302aa2632bb3c62d14495d9627196cca807198c95853a78e3a4e9a385d4030146400c1eb87a32d461c2abafc01d005e5d7abb1c10911055d860b594089c9f393c953575f873e0aeabaec09f01461f8c1a4575b86b2462294bc713252d5d6694c8706ac8b162c51d54c38f825912a0dc58b28354a8e05180a125451da6a618768a63b1c5498e5757814a027c2bc470b81ca038c05280a30e154d2e05180a12695487649e921d26595406271950126615106a2193db122e1e44a20511d8ff2191c3e0911cab8b02dc38f834906960c6408e95c5007153dea7b9442aeab0cf41b3844f045603caba9c57f0af612f42a39434aea32c943168c76ae9f44cc26b85d12a695d3612c815f27095d2eba383192c395d262e79670ae8f00e40f19608ae8b13442ad92e6ae87028c052928a854719841519330ae83138cb9fd4b12a8e5b7ab9ec2ab26615cee1538344ae730edc0a283d4ae6f15642bb573586ea1c12b99c5a324b1476e8ed891eae630af4180572f8c624ca2b96c48124e105fe091817e84eb09b413a83d2ae571ec48da9580ae531e541e9572791a223ea040c0812e4b487c4e45723863a4e228b2d1650ce55c86136971f86a20b12b8ec5850b615c6e10d968ea6f7040c9bd57198f624c4a4bcc04d12f15c5e3e18418acff59fc9b857158e26198c38253d78caa1c8c9eb518d84424632b89c345227649e2b88c37920d1186e25b861b0acd3dbe18c844e9ac3358428c8f6eae1f0a2c851570d8d8e196cb85c71b22955c260898260ada716a4b69570786060c14048843e9c3b08b470e5705876a0f52b81c06902020d3c06a515d88ee0d4c8ae4029806e00bc01480212c3948be2e783c503c648ba937c123041e49bab80c0610bb55bfe39286f0adfb220cb3756e18b525b82b51c6632d455bee2c48a44adf321dc41391b8adef1c6c34456f5825e04cc31256f38e8a4bbab6bc0a306de5b5a8acc70f22b15bc61ae82c6addb176ca6cc79d29b147e62c991f8add303dc03f547b8422041c41c4e538b321422728c7970bed393ea3d942e8ed31da46ea4e4d9bb6393c0f58e528ed339440f58e4c84d309a43b44873808e0cbc43991b8adcf010403e56e186ea1d62a47d48f034e066c74d4d359a6a069c0cd8e929a6b34d40ce8d78ad6f00cc0b75699807a02a2b45c12902f958e6a0a816eabf321b4ab8c8f30b6139d630581e49a9b55c46a6819b1ce945be1a9916e9a6334c473a85191ce1149e2938eaea56f04b495b55938946162c27c5573807a01f2ab8c1a7033a34c2ab6c13903212abe2f68aaeaaab151c311550380c600e426a919ea9df026c04c8dea910709bc1948882a41f083c907817aa9bb06546e7515781360d3c1949156a9af55c4a5354b79f120fbc7f95497919e20b2a44c7c1085244a2a41c1130446099aa40c107049151de8d5833d051151b6afc82230405517609a9698a1d3014c87454298226099aa10c18f031a036c00f8092a7f7167c258850aa7a74bfc27c93a980224e7e00b90d2a73314542d8484f8e1e213a9a9c65b28b94cf6035806d07ed4c8ea328300a5ef211c40085cb2d1d06ce0d992ed825a0632954c22f031d489e31286290b4212ac95096089133040444c807ea40709649a951f38b0616ca8cfc06305751f6e3cf87a30fb61f8c34250c1878600e40a883de9f431eb439a87e8930f05ac89a43f58ec650a43394333964a0ccc8cf92ed130e2d448f98b4f08722d2c3f1872b07ea0de41cd8af30e361c445a48b4d244e3e821fac439092a114c9dc896307ea) (ReplayFast.packedGroup 6 0x371c1368801008245e2a2bc21f2f120ff46e851e1842647829d6c04327014e662969280925f16242c9858f1bb237546eb80a5125d4b762c29398a41f0bfc6ef51c786d2471a8cbc0ff034e01f27c0c72109d60b2435c4f4fa9a613da353c4a928c514ce6e486a71bbd13f68b0878a839f5fac0e785331bb208a62908dda839f14cc6ec82c1039e161c6ee82291f023462114cddb2f2237242998dd9039e161c6ee82331ba208c46e083ef044e371411693ad0582067496e920e839f082c27e8dc5039e3744117822b046637049d68ddd232e376c2f5817d109a23fc30241cf8a66376416081cf1e9e346411484fd1b8a5e446e4806d04160d7406a886b25ba5fb412753bb8046024a96ec4772f71465e0ce8dda845314cc6ec82c12f22372404c80cb1b8608a4115822d1b8237446ee97dd00253d3e27e8dc50a66376416097911b92465c04c8003001a370c114822b1b8237440cd8f4f25b9465e27e8dc50a66376416081cf2f223724105882f06ba3744117822b2ff637046e18083103e07b4bbf44fd8a66376416081cf2f22372410592410442089468c8dc31ba202641ae882e8583040cbf541cf8d16073c6ea82c11a325f4c0e78dd50a6603bc282936127750b0627e97911b920d741608dd12ff65ff48cb44fd8d16073c6ea80ef09fa4c866e992e9a57a377a27ec0432fed073e27e81ce9287143c94a41cf8a6637640e78dc1046237746ed85150bd2326227ec5331bb216140e78dc10452370c04c820b2f22372403682231b8a041c1178dd106ba46948d082311bba03bc076850d23c21d7c6ed85e909fa4c84345875b1bc1073e6ed85331bb21614bc88dc90bda073c6e292410442089468c8dc31ba2040c4a141cf8a66376428a8585020e073cab8884c839f0674bc88dc90302073cbfa5179af6e3462299cddf0a665e1c68c4533af223724036820b1bbe45e46e88225045e08ac11997fb1b8a37046e193ad1bba03fc04c853328ae37549748dcf05f63abc6e68dd306a2010c8be52e98b2a16346f092e91bad515e8bc8dd10456370c04c82251b8a03fc1198ddd045e37049d697fb1bbe5e446e4820b0b2217c41c48e6521aa373440f91e9300914ce28685330a5a374c6ea80431e9e0e228bccddf22f2515a974c4b11d2145e6bf491791b82088c6e280ff041611dc12797e922f237041118dc501fe08a46e1809904623774bc88dc906ba01b4105886510d6237c97485910d165fcc6ea5179afd25e446e483ef06ba377cc0191791b8a03fca6792c3300160161788dc6b007212c8b097911b920fbc6ef820b29a23b7408098019b8e0bc46e657ff8eee1712bfed16b01055fee112822f1b8a066c6e057f7afd25e446e4806d041645f404c8dc3045208acbfb57f98cc61bfc35b4f81af22372410582310466089c6e08f811ba15fde8ff8dd0afeb0fbc6e84f819f023712bf9c58d27f6375abf8d3cd1a315fbe08097ea839f082c117822b046637049d681cf1bb945e611182211b8245e46e15197844a08bc1158dc5232e3702bd6d7ad1ba113ee27d8dd2afdb5fa4bf5d2411a315fa66ed93cd034e088c6e257e785d23722bf2c5f109f95f8ea468d18afc35f7c6e65791af22377a8cbd1971b855f7e1708dceafbb17ac6ed57db820628eabecc5a70a155f5e1178190afab160c24f854eafa714c46ef57d185c6124aa46c2e71b9d515e6e682c985f6373a009c21b00d60fbca2b91a5237621e400982c8a8af0034007948ca1cf1d84084834d06e20db46e48dcb2f3a371c8d390e72f6521261a6836506ce37246e8827307de0b244249456abdf04dcaf757cf88fe49c2be6c1891b810c3e1a7830ea89317c4a2457bdaf7a3462be5c6a31bbd47862c391e0af93069c041527b84661bfc93d57c78ec20e2abcdcdcf05ba371a9f8d79b1b8d413e9f8904f2f4b5e946eb573b91ae236486a916102fa004c16256f180e2045407955eb9bba5ebc6ee978d11a2021c0c980f509ee00440048dcf00fa10041fe881d1b924d246e8516984220d4c46f41b781360d648d24087810e5bc4046c1b71b9d021e0da808722d23762043c1b900e616142c185891baa375c6f080a509624fec865808d0f861acc04395eaade307242008dc91a32064c1f380c70b02376c0e4840507f20ff46e891691bb216142908dd50106596c40c868b2de145a60c2818722d2045c0e05169830e01cc0c983e71bb65cec68c81c9080210141fc8dc922d2375425a97c5a5025f0e2968ddeade345dcb785169818e034c2c085190b16164c6eb8de1014a03cc1b78dcb04e60b0c8b48082811b160405285850b0e16246ea8ddd1bc212c4281808d25355f066e784011b914e76257939caf7f08c40c55241af0e377a742c26d06a2161403781090b52168c6ee8dd7013a3a146e2821311be23a4bda971c9d0b02742c2806f2f6a3a1446c91a122c24694161821d04320f9c6e092411b853a167428ddeaf7b5ed46e68109008201fc40c88d12f2637842d485a31bba375cbd789c8a89306446e04a018b2228046ee4e858946162c4e484f91d0a378434882eb1b913a16bde91631b82088c74251638bda376a742c113036a062ca2e818f2892007c6e183e706d20dd41b783731d0a37346e88dcb1b923764084827322c55ef62d497af1bb95eee081807eaf733734bdbc2f91b9d5ed628a8ddaaf67)) (q (ReplayFast.packedGroup 6 0x458446d86a90d5a373441780671a32005c00384ff02f245f2356c2171b825e446e48dcf027637542c9821501960264035883722c21a44176946b1b8d1aa609d8dd50b26085c6e0821501960264bc88dc90d222572299c13b1baa085c6e08121004e00b40e780f5058203cc6ec859b0b2e37749798dd6827b04ec6ea82171b82026410a81210196458c8dd413b90be14cc9208d1910be1a2c3c582171b8200d41f786a91ba2031410e821502ea37746e185a5027604f42228dcb234e45dc40c86ad01051aa610b8dc10f160fbc6e880cb10be1a2c990932d07ce073c6e786a91b9a11fc23946a990be4e7c2d380cb2fde4c8434592411a3253cc6e582171b821e2c1f78dd1006a11146e1850301321aa29cfc0cb2fde4c8442f868b29e6372c10b8dc10f160fbc6e88de11bbe4e7cbcf80992f414e7e6f080350ec24e646ec532d86ce0db46e68dcb2fde53ca990d7eb042e4f3499080c70b0200d4041850d0a054c862c0812101a2085c6e08819230205f40e78ddb0bd64ad6a608ddca53f37449d98dcaa40f085c6e08027005a073c94f811d1ba2481c1f78dc8a2f71d7c3b087991bc116ce16085b290bf00d442f850aa2eb11146e5485f842e370406581210b0216942cf85991bba375c6ec821d013a0b0442f917511a9217e10b8dc10b4a5f746ee478b842e370406581210f1616042d2859f0b3237746eb8dd9043a027416097dd23751e2e01a8503042e14348bd90d5103e490468c92b51b921e2c6e693cd2fde020a3c5c1cf0f160d94497885ea56b490468c917b21aa207c42591610a1a032c93392b51b9a031c3c552b58a1a032c8c9d19300fd499e36a9193800e0b0a8bdc2171b8245ec10e8ddd039e191a8bdc2171b8204840bd9175a4825fc27c0d2cd12b91e2e10b8dc100d6032c01a8f8106ca0d9c1b18dc91ba2372c10d809b0f1646941608dd92f86140a7c0c2171b82032c0908035004e00b40e780f32de203d408c8d191b8a066c107817b2312435404c8003103e370c03e813b027a1ab242fc85f1bc13326bc88dc88f1721e4933878a92b35e5c6f0489790b221e4139839987de0b0a10bc399042e37841b78375026a464a10bc399042e373409a836706c6464a10bc8971baa085c6e4839901e200d4169850a912f085c6e492411a3201a409a8dc307320dc46e8836b1b965fbc06e8121039e164c8ba81e7112e11d423b8dc5256a373a44bd7ef11065e6a417d7ef0d2252bc9f846ad8a1a25646ef46ab905e28ec34580432641085e01a82170b12164c6ec97c51ba9085ebf797eb042e01b409a8dc30132032c8d2839901e200d43558dd52f165eaa355c50b0a061a2c354c50d105d085e1cc80f101ba04d46e18139026e032c01a8027005a031410c82171bba374494d924106e2378468c8dc90d52375427cd78b23f10e6609c8137006a13e41cc8dd50d53142c34e8dde8c57375c34593fa87330e646f0802d004e073c27c80f301ea1ab46e886ab1b9204d46e180cb0d22164c3548dc5041a18aa354c0f524824f242a8d7b523f234621ccc135027204dc7c083992ee61e9a1ccc4f90d521d6c3af81cf026a04dc3568dd11f0245ec6eb802d004e03cc07a8dc301960484206844f08e611d41cc8dcd071a225c42b932d0aa11aa609a813702723e048bd8dd70d161aa46648dd4a2f71bfc2274f8189f21ab46e88139026e5a0434d8dde999300b401381cf09f203cc07a86ad1ba21aac6e481351b86032c2c5862b041a371492093c92f6a1ff468c462b813225749e983e72f1d154e1fe8dce89f313e43558dc9026a370c09c82c122f237646f085990b36165c6ea8ddd0c56375c3488615248234640808dcd1bb617a47c08cc889f31ab46e884f91b9e0ff4bc444f98b021aac6e4806d026a370c04c80cb01aa20dc8d2917b22c246842a98de1273e167c2cb8dd51bb21a44bd485812f6a13e29cfc1351b86026406585810d56372403680d522f6154c6f091a52342037c3568dd10242007c6eb932d1bba16942cd8dd51bb21a4425191f509f23464286978f030a024a2a9c1210b52168c2a95179804e00b40e780f5058203cc2ce8dd891cf4e7c27f46b5806a007c01396088d5b04d4229813708951aaebd88139026e00cc16c86ab1baa1ab435a87a68d5704e409b803305b203346f081351b86032c473948d1a3245e435582191bba166c6ec927bafbe5e4a8bcc1012fc11aae066948d1a3237842c9806f01321aac72f48e7afc600b401381cf01e603d409c813700660b640668de10b2601bc09a8dc30132032c35588e71cbf45f4020979a91cf00b401381cf01e608641068ddd1b8a4f249f197928d57073c0c9818e81970d343558de10066032c47397cb05b1239e06597df1b9a0d4cbd6485f806a1accbec46ab8d56032a358c71125dd1aae1aa97e08aa737741c9d32d1bad033635586b081970d34013802d0066073c6e4835f06a20d5c6f08dcd1b96032c07980cd064a0e4c9cb40cd9b920d5c6e5835d1ba21114065835f1bc2073c06685519bba034e93d85d70c9103366e483571b960d7c6f086ff1bae1ba41ae8dd1088a370c06981210c2a4cb442f88e70aa1032e6e4835f1bc2168c6eb85a71baa128c2d48ddd004e0d5c6e583511b9a0d746e880d3019a032c0908035003e00b4afe84451b861854996885910be239c2a986e91cbe) (q (ReplayFast.packedGroup 6 0x46fc8bb886b058a097c3458dd10f320c3c6ee8dcb027a3c646eb425f834e04ee108813a8037376c08d97ef0ede167400d83111b9620648df82c91b920dcc12f4311a48234642ce8013039e0c44041819303164f32188c51f0a32374c6ea86a125790b260099177234e456c34583e7248e37041f78dd106ea1d5c374925c8037490468c811b0ede16740e780a306de5b5c9188077003637046ea8ddb279a17b4041921f1392375c78c868b0ad213ea12fc1cf00ea1a8c4f382df0eae372c6e386e90621085e2548db283a30b246ef41838e260d2a09ec21327d504ee23b824e81a704748e340cb802600bc00e8031014a375c6ef858b1baa1a84296945e804f073c2c08646802704ec6ea80d31b86004c2c8858b1bba39f46eb401381a6370c10b8dc101960484013802d039e097c6ee8533002604f46f086a90b5203cc0c18dd9279248d408b8dc51b9a34640cd89668307004c12f8ddd027a378435483930a6604ec6ea82171b82032c09081831b8a083c00288d51a32483ca6e4183802604f46f086a904be37741c9853303a2372409d8dd5042e370403580cb004e00b492096d32f6a34646e692010306236446d91611046499c0ba8082830704ec6ea81d11b925ed40168027027a378412f8ddd2da637349208d191cf61a2c10b8dc1019601ac299801307261aa490089c909ee375c00b917e827b004c12f8ddd004e034c6e1813d1b9a48d46ec813b1baa07446e48393019649042a8413d827637540e88dc90d22097c6ee8013072614cc10b8dc10196009c016813d041e371492092f51a325e9c6ec40138a6607446e4813b1baa085c6e080cb030611fc6f08691002637441b3836d1b9a372c87391a71bb221fc46d904e830703c429981d11b92097c6ee813b1baa085c6e08121018a0b04bf78dd91b9a481c1b48363030637846e5884b0d2213f223fc53303a2372410b8dc1019604841ba836f1ba2372c10d83ef24410dae17b8d1883a3085c6e0813b1baa458c9208d1908fe0d946e697ef042e37041b88dd104360dac6e5809b0196074223fc25f1bba034c6e18027005a073c23f8de10b5203cc0f190e288ff11fca468d19027649ec6ea45338276375410b91631b8111fe12f8ddd072604ec6ea82171b82009c01681cf1bb24bd42cd8dc501e6083c08b8d190336458c09d8dd5042e3704065812111aa20cc04e85132f490e4e013802d039e03d416080f30b36376212fccc904be37141c98dcd0276375435d8de10d22085c6e080cb1b9e11fc07f86ac88ff08742f8813c84bf1aec6f083931b9a034c6e181d904be0d9c3f38dd084bf0e4c6e681190276375435d8de10d22085c6e0821d0be2034c6e180cb004e073c3c582c10a6637641f78a491ba2373c6eb847f127a097c0c9973a8f1704ec6ea86bb1bc21a4410b8dc1043a17c4065813c8d770e4c6e682171b82087409d8dd50be2034c6e180cb0242073c1b491790d5223548dd86bb03260fbc6e28dd1090a04640ec825e8d53034c6e180350d511aee1c98dcd06d245e410b8dc1043a04ec6ea85f10196048446a819b29ba1ab617c8d1887275facbf782171b82087409d8dd50be2034c6e180cb006a04f43488de107261aa604d809d1b96375c2d186ff03c6159a1c9c2171b82032c10e813b1baa17c40e8c121279a235209ed2ff275213fa069c13b1baa085c6e0806b0196026410a97911b920e4c6e680d32fde1a2c09e8ddd0be2164441c88db11cd04f63c58dd1005a0e4c6e680272fde04f406986a91bc25e4410b81cb2d8204ec6ea8035003e07442c585851bae376497186bb0ede25bc41741d1805a0e4c6e686ad004e073cbf7813d01e6085c6e08215013201ac06581211062215c0e8860b21c51e2e1c98dcd2f22372410b8dc107de1e2a1c9c6a91bc25e446e482171b82085404c813b1baa032c0908027005a073c1b49179027a03ccb788119023a34646e28dd9033616146e7966d231237741f383ef2f9e374209ec6a91bc2085c6e08215013204ec6ea806b019616042d185a90b3a20e46eb8ddd1bb2236c09e40d38d52378410b8dc1042a026409d8dd500d6032c6e697ef109220e446d80d30b4616a42ce8dd71bba376409ec4a30be25ed427b40d3839600d400f8027005a20bc10b8dc1039e072c3548de11b9a1ab409e97911b920fbc6e880d31bba00b401380f32fde0854065809900d6212441888570242516c37f839281a700b401380f3006a007ca2d95fd01a6113a424cdcd0d5a1aa46f081cb0276375401a801f004e00b40e785810b1603cc6eb945b0dfe20beafe844e827b373435697911b9204ec6ea82171b82009c01681cf0f16374409e85810b0a280407993c91a32249c6e2413d9b9a5fbc09e478b8d5a5fbcbc88dc9027a04ec6ea82171b82009c01681cf0b0216140798dd9022e4f2468c94cf1b891ab6bf786a91bc25e446e482171b82085409d8dd5019604840e780f106ea0dbc6e88dcb07de225c09e81d10b22182c3248ddc8d535e446e482171b82085409d8dd501961a442c986ad0f163734bf786a907de4cb46e8478b8d5a04ec6ea97911b921a4410b8dc106c6372c8b188488d5b04ec6ea97911b921a4410b8dc10242009c01681cf0d5a03d416080f31bb2166c2cb8ddd243a375a356c13b1baa164cbc88dc90d22085c6e08215013201ac06588371072) (ReplayFast.packedGroup 6 0xb1428684f10d1614246ea40cb811a5e8c039c0131b82006c08c8dc5041e04746ec80f52482346403488df103201ca046c0131ba2006c07a92411a325e441648dc8810f05ec8b591e880ef45dc16140739bb61484be440138026073c0c897c100e6375400981cf0322062c0c9801b01ea037c9208d1900ee0b046ec85170106206432395ea80ef01dc6e68351248234640398dd50026073c0c8818b010e006c07a978d0ff901de00981cf032201dc2a98dd080ef006c00981cf0322062c0c983e701ea490468c80771b920d749618dc705e2377a03bc013039e5ec40c840738026073c0c8818b010e064c1f3801b01ea037c9208d1900e637649e4811d1b8a07246e6840107fa10141fc8dc91ba2596c1a882110d16466a039cddb0026073c0c8818b010e0f9c00d80f501be490468c852100e6373408c8dc503920b841fe840507f237246e8965b06ba08443458f8080e749042d68013039e062c00d8379011a047a00dc0731baa097c00d85a50aa2377200dd2411a32032c9e680731baa0744bc88dc904be032c6e0821b1ba2073c10a8dc3014201dc10e8ddd253637846ef801b1bb21d849d98dcb06a25fbc27c882111365ecc6e782f51b8d032e00d8dd9019601cc6ea807703a25e446e483512482346400981cf0322062c1f3819309f220648bb915b05860b1c6e580070d16028c9fd926901e6375c6e9836f09fa378227cc01b1bb201cc6ea92411a320744bf781750106374c28683778952140a1b1c8ed0b61097e00d8dd9019601cc6ea81d12f2237241a892411a325fbc12f8dd30086147451d92cd013a18aa12fc0cb00e637540e897911b920d449208d192fde01a4254825f234a02746eb83630d164b3428690ca86c701cc6ea809d1bae167c974425f80e6375412f850304be006c6ec80cb00e637540e897911b925fbc2d3859f1bc2375c3b0809d0a0e1a2c27d979f1ba1097e9208d1903a25e446e4850d06c505d6021851d2f75006e00d80731baa166403b92411a320744bc88dc92fde073c12f86a32766372c355868b0c86374c021837711c6207443c807b02ea456a1bbc4f900e637542cc86ab0d16141424d83771bae37840e7807704be1a8c9d98dcb0dda032c2a746ab86ee375c6f080731baa16640e7807704be1a8c9d98dcb0dda5e446e4827303a20d448c3425f86ee375c04e80731baa1664065807703a25e446e483512fde073c12f94f309f64a7a12fc1d12f2237241a897ef06ee375c04e92411a32032c0398dd50b321aac6ef868b04be376a27dc0cb03a25e446e4835124823464bf780690026073c869895d000e0f9c1f7917d09f63702351cdd10b32073c10f92b489f301ccbe18dd486ef01cc6ea86a32f22073c0398dd500ee46440e8837909f20ddc6e88599019637241a892411a325fbc009868b0d76143429692cd0592064435587c32f325fe487646bb80e6432c6ea44f980e637542cc8077248234640e897911b92073c9d98dcb1bbe14b49b0868b0ad2469c6e991770086206436a851f1bb5032e27c80cb1bb11a8ebe1936089f31a8c6ee81d12f2237241a897ef2482346427c82c91ba201cc6ea80770b12160c6f08dd7014a4a6a065c0731baa032c6f0858f1bae1ab6be190ca81971a8c6ee81d12f2237241a897ef2482346427c82c91ba201cc6ea807701964a6a351c1d12f2237241a897ef2482346427c82c91ba201cc6ea8077039e161c2ca858d1bb237846eb8375232113e600981cf0316004c0e78087032105d61f38013039e064c0ba97cc85831a4427c407380e6376416084f980363782160d2411a320744bc88dc906a25fbc27c407389d60744bc88dc906a2490468c97ef039e5e9c16085170b0a37843fe868b1bbe1a8c6e580a306de03cc0398dc10d5a1aec04e896b1bae1b8c78c46bb80d2237c8d28a3b2402206443c8007010605e416146ad84361ab46e846a3af2237249208d1903a20d442c297ef0a2e1ff434597a71bc213ac16082730d463744b4083630dd2221418946ad843a37743cc86a98eda1daa351d7911b9209cc04d85852482346428b81d106a25fbc0348013039e1a8c46f91a5103221e404182c303260fbc0c58dc08d47490468c851703a25e446e483512fde004c0e7821b1b821a8c16191771032020c0c9818a8d47086c6e083e72f2915466e79457043a37020e8c1d11b9914ce28b97ba89fb1474931849f2f761c8c40c88c30a9d13ee0c9818888ff0d548d2439386de1ae21b5c585041e067428a85ed06d60044bbc436b833a145410785ed1e9d0c462c2850f24ad0b066ea8dc90582371c1c98de12f4e5faa160c35100de0b042c08013039e5e746f085a30b52375c6ee809d09465ed4188883711be46948b088192342377c27b944907ce464c1b543118026073c10e8dc124825ebc68c89c911b2236c8b088230106464c0c9831087270de474297bc81cf5f7c2d28dcd0a1612a46e980430962375c6ed85210b4a0b0403f92630ec2377c6f0837301cd0d8e1a897ef0026073c40e88790106499c0c993cd06230f9c0c442c99b82086c8ff40e7904623cc40c88c30b064af46e9804324c6127c522854f0ebe039c6f0425f8a32147c6ea8dd30b324af209ec65d0d0d006e6e78ddf2fce377c0e88dcd1b9e006c6e297ef0ede01b41a882ff05ea34646e3826d1bb6069c8f48819103e)))) (q (q (ReplayFast.packedGroup 6 0x3f52490c69128d621fc46d89211b0a0bf4812504781f653927a9c61f2191368e1b786ff260d366e0ce91d89b3303ec8ca80a89b2f1e747a947fd8ffa366c28c85150a2236623fec7fd1b2e147c28d8da29b2f411c2908d968ffb1ff48245271a94a402a933c16902ae170a931d2e1292949760159314a4af1c84af452478ff2427a920c3790c2548d62149474a463427c1eb5111a2661e74888522d89c65382910c17912d5487e1d3825b0931487638f84472a9a57f290bc6d30a89483e2a292690a852126113884885af0b5c1445207aada4a442ee44e18dba1382900c41928ba112a8ffc65b266147a639588aea3930b543e19033078a109c22591c7a8ba5c5a82dc50f20b5136626c91c18dba4eba8b9c72b0f6623d20b9c17702e645ca3f8c6010fe1469e2e8889729511b0627186c0a0b7193434947fd8ffa416a68bc6cf217d345638e839b2abd20be3fb882e86e30dc484284489a27344c68a87351a2d344e392872b1a25466e2ce97fea327084c108895aa30f1934a6a861912e51836392860d288545fe384870322fb0dbc3ad48f591ea1d8a8bdc72b07e945e604d91c0a2eb0464133516d8e564ee430c86949b8305e46e0516b86460a228aec4290f8245728b1c6db2849457636d87dea2b73c5c743819b1acd0dc61b882d8a29b08ac2394b8b8c5a2e2a873d467121d413e39595cc827b1c3c09e4fe1922625ca7c0c049098a525c0554f4f8522244444f97290ce93c66325878f28261c12742c547262939ee88f843d1f9139963579288800b16140024e5f841e0922724c8970cda4414010816e9bc312d42814ddf8e4a59ba6eec5910bd213dc6edd7270c09031e469881b09ee031c03e4dd98b1a4f126ebc5330b0a527a6eac20500b2080a6e9c09d2835374606b80e104c9373e91696810891373638993729b970ef4b54967a9b934c5c15a86ac9b8f0ad4ab74dc5825e07926e1c12f044207926e0c1470352599c88c4db3896a141a40bc6bf0e42205a6aac711296934de3f98fe09a531c4c18e8348927b5484677416782ce24f268cc71905525462664c5d12b711386b6c91c9262e1384b164acb8e8a1a3a538c7492525291627285e0947f1c442de857e9403450c02f918a883f0ef420f816107c1279e120944e92d71f3c0d4881312a1259e02f805503892566b358764927b0acc0bd492f84fe5c5a44bc035004605ba442c7e3092901d603a8884906720e407441979d32396c0cb8d8280eb20cc0fd8075125e1dda419c92f025e01d40f282210eed01d6442812f106611d420782bd00ea079411083c50926125c20987e30fee1f0c16d839b2d76450c44b862d066501d64428169110a103c097807510720b347ad85da925f103c49781fb2fa124be20797d111cf0884b8448d98ab20f5a44bcac515962a0c5638a710522383a442c8390bb9217e26b857e90af5b4442b8e49034a34da42bc19f033234a2419c3c51065212686e864690731e743d284128d3313c434c4833906653ec209840f0f3a0b94249822103ca04bc2ee4833a8ba104c207879d05ca124c0fd85dc905f0e8c24a47fd9b3614746d243f58c9a0fd23c5c11d21711ddea478d548ed70eccb6a46bb8e461d8a359c3c50b3d1ab638e86868d571c8442746a3820a4552321c4bd0a8e5b7a315d12b08b2254c8a688c10e42561423c45b38e265c541a287212859167e99392d31c3a5882241c713063a1c221ffc3ff090611ca2a9d43909a2154601c866b064613ea27ec16d2b9605ea27dc55f256113e6a56803889031c4438f83d688ff1f8c200c57707f315f4187c11101810b8605d84e50af90b2638f94da858f1e8c3cd841085831c74155935284bf161c10f88de84530dd49f241d1825e28fa0e7c10508fd047e0f8915c81cf048c1f7887c81a30da43bb83ae8197041c95d408d8ea61d6c2d18708804f027c013407381fe5bba013c0bb2d55006e2ac86b0802733246e7801306a2373417d8dde8027004c00d80f52482346403980e7004e4f242c38589019637746f08dc90592373cb968dd0804f01cc92080d10036047c0138dd7011a1ab46ea40278b1a009a068c0e700e603440098dc1003603d406e92411a32073c08e8119125e37646e28de10b0e032c0cd8ddd1b92373cbe794d11ba1039e03983e701ce372406880131b82006c07a92411a324f348b640e7811a37540658dd9242e377a065c08d1baa490468c85870b1237746f086b301cd02362c88027804e3772039c0cb1b9202340098dc10036490468c80730336373c6e283fb278105ee1df83e280e705ec0e88819237e004c6e082151b8602340658dc92f4601cc6e684451b965e6c137830e82f702340658dc92f46006c07a92411a3201a472f40cb8026490468c93cd011a004c6e0801b01ea032c23a817b103e08a44358dc5041e093a0bdc01b01ea490468c807b03a2000c0bd42298902373a065c0cb1b9a02340098dc10036490468c97a302f6085410e820f1b8637746e293c903a22064411917711e608a46ea97a71bc249c41f3915b22e908a600d80131b82083c6e293c9043a377404682290b661d844ac917a8453006c0098dc1041e37149e49241045234620e8c01b002637041078dc5279203d49208d190452020a0bdc0cb1b9a004c6e0801b01ea037c9208d1900d2237c8d2917d1cca206443c80070106) (q (ReplayFast.packedGroup 6 0x138606c84e0ad570364b55425781b2095a7adc0d91eb54a8606c92a0aa5f0364a9743c381b20f0aab7c0d92add567606c959caa270364a8948a381b2228aa49c0d9292557f606c95fcac130364b04523381b248ca761c0d91d8550ee06c943aa417036490553e381b24f8a9d9c0d927654bee06c92faa5eb036497a527381b249ca94dc0d9253548a606c9228a14b036485240f381b203ca01cc0d90071422e06c908a9237248c48d573ba8ba104a9bbc3bf08664ddab96c6af26155ca686586beae4f036405f938529625b7c5248206ae230c341bc9430ae130a2ca3457038e3e4dcab79c891121241fc33a830d0c961c121a4c71f017e0d22b78c8112e221d92b77c64d22c95ba626895db89ca15429b7c0d926660784994855f0e1a43e42e0936f14e20c8438340b181b24ccc0f193290abe1c342228e650e0e4a6c2e080b10af53ade18e95db0905154e06c855309ca50e22f3c5e71d6d5b66b6c844526655b66388855f09f61c1c3318798966b4ca43d08b34a66b173c99a56d1828205eab63c9332c812cd62af84fb088a189a580cb0105222cd22a8c0d92666078c2a856b18d5e1e9ab2ac3cd077e05ba357c0d90d5d05460a886eb81b21baa973c9772caa5902059c0b324091aae18686aa896f0c6405f96b1095a12dc97356b181b25aac01c84452d615b0606c809f0072422cb385237840248dc0b740878202021ab5dc0d90e26481418e84830e0e1e8cbba80d2ad7304b40c555efabde062a7cec5131f39184632a8610ad53127426252218c024882b3dd10f0ec5409e3489026acdb0a2cb1053abacda0f8a9b3c16b2cf509460b593ab2621092e9b383d6818b0944062824aad3f1c8cb205699a2ee206436a568b8b0a13dab44c03d270139ce04e80991ce559ee988966d8f4a1782b35c2a72621599e3008241244158ce3d69632ac930e7cb1056338e460fa2adec3832b7940e60a095009d4b40e4752562d897a4daab10c0bf2beb1c7c1a555eb9e3a0fbc73f55e7818a01f2acdc0ff0202477a396c72d1d35561e2f68f8ea6ff1934278867326fe25ca134c5ad04d156163d883e8aae713748ac55719aaa1e84994556d8e0a0f5a751d0391d45557e3d294dd2aa70c8c227554d80c25922aa4c5cf211d548e22387a6aa43554c33d55199a2641129bac16527564dd2a79c24523be04040d6536f8b761704bb646d98db213749b787d8a1231f0484847278e4e16bc3b151498f3a4522342d4150bb2449a13bc66104ee1a12039d029202216448088f35203e3a7c0398d88a9df548c5a2523ba4762eda9dbc0a1276d527ea4f8bf29c3353bc71181091c3153be07d80fd1fa5534682990630a1e41ca6f9c097013a37ca84ec0a1213a53946e251d5824653428d1c5830b6247540565039a07217c42f59036a07340e42f690409d2b01bc2c991a2899301342644e8f9d2a11dc74754e58f4e53762eb85d50071536e25b96a8a9a7089413254d184365d6a76bced722fd533e3e5894912460fa419486f091071eb4391958727ae569c1f4894f110620440848762a7af1eb49eb54c18906168c98554b586f25dbaa56c7130cd60c6c3825205863a4812778c1e30bae04fa1ccc21b07de3bc41cc50fd814643f28f8c09923e152a660f8c4109e230aaa52c0db01de1712a4fc63317d5525e334866b26a5425e84690972a2d523e3739024a91b40b47448f92a9075674b63547981f602aaa33d0d7209101ee01f80ff034201eaa31c09b069e4692a2fd5ff19650c468138f63203640341888f8ea41b4b8c90689c8a8af0c7442754498f4a17442e99493262147de8fb93b89d4317a42f58ea0a84b15ec6fe8576a83702fc38f9534a8270c6c33596b88d63157c35853f79bc21afa9f8d30d0f424cc29f6c66b05114fae07d88d4a7cb18b45fc53d396924f363168ce2a7932d2c3168ce4a78b2ccc9e0c62d19414cb623e91df11761e44a3c51cf8c5a299a8aac2ab073e58cc99685730695348e0ce8d229dc7027c1a14a8388f6473c8e54a5f94be18b45414ed78ea24bba741d3f71d053b2e14d82a9007139b62ca83550426090c8aa4d479dc63b2c76b8e6d124e351a9d7c0bd02dd0d661ae83591ef54ea613696f907312d366438b4d04822b429cfc6d7055658ca9c9c1372fad4d4e0a981630071442eb03910aa46348ac918532d8e2a566a1ccc35d07314c862c897e486d7041c1b54181833a060297fc7ad2f094bce04d9702a5d3089c13352938f424a4a971c58b27d9466e08e919a89b31c7c26c49438b0a250a69bc6e11a6d4b8621e9474a59b1b24bbd40d1823a0342874c1b121d1456632e9158a58703dcab952bd807a5ba293dc1b5290525be2d1896e944306645104a138bd2284a1d5c6e3075500c6018927a9b8707ec6e152af8e1e4aba95dc70d2de50e8604b94ee80e301c41d04f578b423d5a95ac3c92be93b162c48ec4a54b1ebcad4529f81f64e4a949c5d52d3d0f761df83dc8c6b1ed431a528983325a2293dc01d254947661e395e68c431884aa44eafa1963abc2bd47558eaa0c22893c05f224d46560b7806126d5412610a968aa02f06fcbb5492186565a6234fc06b043620da188c69f0622389234fc26d00ce45dc40c80470a66361481296f905fa3f52188c26d00ce21fc46d86910622400434f856f202d1a7e136806710fe23cc25189210d3e) (ReplayFast.packedGroup 6 0x377e237847101e5136e26d80bd2a69372e1de83fd031604b41ef4d25994e48ca5c5c16d17153416254958e998332e42ee85db09a24d4a65cc5d121164d4c65bc4e50bc519963338664996b191c11686288ccb1e843328ca9a6a61772653d7010bb932963c390a90609328e95c81c6993f18c47424c61967a18b489e8cc698bb18b46634c218c5a2b0a60ec5991bc12f962de878697c74b942ee4be1878a1194a7e957697231e8493385dc971f334c3008ad29717056401c4b738c5a33c25b3c465092d2cee89a91d92ac64d4a59bc7c305aa109c576841f1b952c86593862d18f12bb61e496c4956f05a4a974ab388ca1084aba4a83825a10524e1d2b52d0d107e156841e8bcf179c4e197731955281e3d293188bcf472c4a489111956090c1df8a071506179c6604a83940e472c65587ab195e28364a390951292248c6ef965126e1281e5038cb08cf70a2c61e867a940f270c65587ab0486281c5064a0fa11659c2506c7110fca4d2c1df90eb085a0ab4145969727ba056425e86eb0aba11fa503c2432396253c4088cab0f561c449a583bf21d610b4145969727ba49cc25e8e390aba1c84a87857693bb07d419c49c39962472c4a78cab0486270c38f979b195d270e4a78811138632b418e93950e261a3c94b87210e9e1d4494c8765254215741bc8449243a11324e1c94f10222524488872b270652d43b24985aec61d8a358d08b2a9d179e9be940684871ac42f389dd0f62472c4a38953212a22a446089c3130a283c5068c6717ca2cec22c9517254e3494b3e942f08f2165410e82431a0926168e58949113e26145908bcd22320504316913518b926168e589531182251c45490951292227c3d884592a2e4a9c4b69371150611e439085951566084cb9591192c4a07cc4c295ce938732e44e18c6093bb179c35887b113ba31846338b212696472c4a489230c5a317427e8a0708a649e41868ddf18ca0c8cba49746940f472c4a39095115e4ee49b8979893bb1ac42f38459239653ac4a988c113ba2ceca178241156e5e7c64f49dda396254c460845929d618c445787210e561c9454186790706281cab2931513ba157c5c849dd89fa4d2c4ee972d04825e7c55a4a07940e2e2c5764a0793ba18b4652868f194d277659b868f1671270e22c91cb115e254c390872b0e4a230465a8cb70cf21a3c1c18b8e8bcf270c50381e70d621ec42f38b6718ce277c4ee8bcd14162e145f1846108be2dcc632831d26ae0a2c1a44b739416472c4a788110e4a59a4b3d958496cf472c4a390950f621164a8b92a70b2a2d9c5078a0d19522f9431b8d25101e2a0c1aa86a296cf472c4a390952a2e1c8422c895311821ec44b6937116e62ace559979716cd179e0ee87b1239625244918be118ce2f345058b8517c6114c2f3844d0a8e0c3418e930118c92f8e8e58947212a22bc9dc93710e42318c3478c6497c3251c84a89491246227c0ee8031254e18c499391c323a21e9418685472cee4db498082252abe37540a080d922322ffa5b9d1cb128e11644548949113e1ec49ab880f223259f45418293070e06549374ab397c61a3c5ff4167877e059c99781d92e59281e3588c6108b2270c5f083b3140e328c82b85cf0c62256c6b88e4f033a447c5594a078d62270c65c8c6117c2116450387b12f12472c45794eb101e2a0c4a387310e5618dcae788a92c49270e01897948d63309c61089c326221ac45df91cb1416253c60e8b732f4a1c7ca1696f1003e02f42a98c248d63302c8e5894f183a204427e942d16e65904390872b0e4a1ac2a16c9c32f4a22bcba484532e954c466108c2726222efc8e593571416253c1458b7310225884bd2942ca6231eac4e183bf02d64c4414593dd097a51242f057a58e421cac3928c230d1e3092bd1cca10c663262bd0d11f2ec25122bcfc16522695e76bb0979582d65e52bccc7212f311ac661286b118455e6e39296f0af33318c3588c64af2f0e0c33c4c9f995218cc64f57298e9e1d4407952efae524bba125d4df04955e56a2485dcaf270de470d5791a1161772bc7d6f523295e361208976827f04fc5228038983b2c443168c1c856717849d585d30ba20acc1508038af170e3c1ce80f2af1332ec5f0972b184142de06e90b6af0f088c0c74be797ce29fc3008bdc993732ec55986011935490692094b0af0b560488c828b02825642bbfc4bd2ef744c4494577991825642b35c3bf2cd534d669a8f26aee72f7c5058b8cab234e14ac89620aedb0b3ca38560d860e0c0c08a8092a8db5a54a364cc98f4233229fbc7a10f4a4fdaaafc22b2c190e561d3839481b30364aaf468581b21a12a30c0d928c143f606c90fca76f03649db509d81b24272a72c0d929c9537606c94dca92f0364a4b512781b2449aa24c0d928913b2e06c8ecaa6a703649a9548381b2520a933c0d924cd487606c921ca44b03649124e6581b239926e3c0d91b8d372606c8dc88b8703642e14dcb81b2372a538c0d914e1009e06c8026a32303648c8539d81b24e727acc0d91eb1034e06c80d28453036411444f981b213e2baac0d92ea95d2e06c974aac230364b08574781b25d1a98bc0d9262d5d6e06c976cab8b0364ae2439581b20e52a81c0d92a05578606c95e0adaf0364b6b561d81b258721c8c0d90721489e06c92269493036452450c181b24302b69c0d92da5))) (q (ReplayFast.packedGroup 6 0x176c62282692add1bae5fd94430d6f58b4a74462b97fe506462145f39d961394ab74561978e301cbdc8bd4885f0074b2a9002885b2ffca0c8c17153217cc58d4419817a34621eec71f016e4e8a1c9c023017a0184a9a42698e3e02f4030834b0afe0de41344025804a0a9c0bd83bf269650cc0b6956f0b865eb40b5d671171505863168ac9199630e4910824118f90576bba95be82a3472cbcd894e804b00943638e4c804b00940ae86b6804b05ac3668025086605449a5816107522274acf86eb006e0efcb4b842f08ce55ac3a58dc30f0e53742b092f50c450546012843302d61b349a583bf02a243449bc8037006a008c8778393229a03b4078874d05a60794b4e94dd0c8e188a012c16b004a10b41d4889d2b3e089486883bf07ba43bcaa48418883f5efc2ed44198d9a0984089811b08320c221efc0bb00c900960b586cd079e00941ef914d2d2e1d34b6182d302da05642e197a887bf0f7c0b587ab0f92252449189110d9a394420f84bd0c5640d4a7b8c82883f0f5c2ed936b0f3a107a315c16b0d9a0f7c3d583cf004a23940bd84bd09a22e2c167862b187e53dc621462ba12e18ac390877d19492cde04b9046941b1b34a1643df82d61b34a1695fe804b035c0708267004905ae88a86b707be10b49a583bf2d2e43440b5910087bf4d2cbca83df171e31145a78a0d211a3222506cad319a6599c64448e5853a0ab41ed9790883f4d8c472885a87bf0f7c506815d883a43449a5841d226e0a741de87c305aa2bb420f815d166e170c84e956a941b0f7c35bc3bd0f86107416a8411082a08bc6e543dfa22a0f7a2fac28b07b654821efc5f52bfe0efc9a587ab141a10b435b90eb07be176c14e84d1171528363e487c70ff21f946438c3f141a310a643c3d70f92251c84a8c9f141a216c9b5856d262a18c49538c86993f1f244a390951292248c64f8b48a2030a74877910102b22e2cba481e487cb10b49a586b70bb6329c2ee815909a20f929b1d3cd2cb1496e58b862d186d0f061e08b8b148a0f0a1f4c72507d126164c296fe9ca30efc8128ec103664e4492d450182f239444a04393877e4d2c369843302a243442808392a1831c94b2040838106160c94346eb88660f0c86045f5acca17d49a597ae8d6f10b43d285d30ba21baa2fac6b7269651f420e91370bea0564a494393a29a4d8c16983928d6f1b4c26b936b10b65d441df934b0bc6176c0b681590f3a1e842e8908b29260b3c14486b7061a1c84b3c8c3f2cde2494491894b12661f2cb209656acf344543d887cb129225444888923102623942a5967891cb0efc9a594070c9e0a2c0bd943302da170c3d3908b059e0a2447286b6af7f137c2668b8b2f2159e6666967915995ef626b913326a25b342e88b8aaf775ecc3f857ad859e5eb2b28c1430b95327e3168cf919c64dc4b288c9eacf305e45a4862d1906338ca9f9679268d195e56c96471549172e454817912820fdc136835d058a21dc3ff86570b962022bdcc725212d5ede5ff964717ad430686080330dd50ae63f18344854b05ac9b385e105720a9252cca59260a2952bdac5c323855ece0c692ed2f63174c2ee57af885a434414e82ad211644cabb6c1c72eda5f5a0a8c43302a25a5a1f2c3c30dd50586156816107c95eb618c8288aadf55bc84557ab969e18b4674576d839204b40e353af89ae1c7c8999351227a17442e993af2a6955be18c976c8eb316743ac42b382d60acc26f84cd054e55ba6ccc3511b3146a611591a8af531ae435b852726bd49e60ec80389e733ce493c81d51a7603cab83d707210a0d12bd3c0b91a315e960f097a50c4e1e9470e57a583c218a2b0ac7a12c2a4c5aa55d4ab19c914fe38b85bd09ae22e42bf93fb0a7d3bc61e68ef0af3355445e954478176511abcbc241152545361df90d12f2e45348775797877e43449838448af13017c01c542d8b7a135c45c913d28595dce38c8e79054e0e7c842834b060a0c0c2199464a2ab1c648aa55ed85565882152c2a52115327eaf68c9f0de5294e6268a5314aa0c9c39e572d80ba178ab80c1bb0bb95bc6a328304ad8b10fca32830aacf71eac3f5567788b24dc29b1d27921de08ac9b1510181da11a4880473d88b2425c39e895aa11b07cc9e8473d8e7a42344a988c1212e16549e8867904261a8ab2cc3d7169158e6a49817a9147170c35b442f885e11a4950825d1145589609697beac03037c1d7558580b6017c104555f84ae0822157c2af27e155562e994b2aa9f49542e885daaa1f3324adc84d50bb5470638e91c0a9fb537431154b5878a4e32a59c2b1053e00e2a24c6312aa950b6876853a8cc3197c3308b8a9e132e2c6e345498eee52147218db91d7e152478453dd89ba24aa0c3c18708e2103a8efcb4b04822b3a849c66126a51e5e2e085bb01e518e606f80ef04c917ce12091de89e709048498953118211ec22e845b12a2204c4a3910d1292227c30087ad028e5b54b9c81ad29e652ccb828797008234e451d84f30c7217ca9bed22506094c961cf8e1aa62348cca1251bda7f646f295ac4cd2a5d4a6626b9324a52f0e7c18e9430a4e71194b00526fa5ca103a724ce492c7124be1e2846507ae24ba919c0db2cb124beabb938929f624ba8e8d0ef07ae55228e1c5cf0f4d3a1684596108bbf014c2ef4419819a1e1a0dcc411037210626f0c3190689) (q (ReplayFast.packedGroup 6 0x2a5c58c8c15028e0904b6a81ad265a0ec403c837905460dc418044c18f92252444f84c10cfa0ecc393852309c644c2393cadf0ed62d6a33ec32713762f6c4dc873c89830aac3e48947212a253c485861109825eda308c65527ae1c8cb19830d0d2a0de41a182bd264513a63d587c9129e242c5ff84c1184a2c6c6278c55153230c427896d50f2a25ca260d03928310f0e1f6800f0f8e0aac260941f0f8a184426a84e90cfa20141e185d90f4d1846a19861102da4eaa260d41f0e3a4614b59868909d23c221f6c00f0f561f244a7890b1292227c2f383ed098231345298b5515b2502c5ff44c18f8e003c37383ed087e179c3d587c9129e242c4a48923113e24446e38d3f097e501ca21930509821c9c60c8bcb163a30cc6288a9b2e7213c44f3887d25fd1c9e3d587c912922444a2184c112464c14a0384bf12a623044a88813129e2044485872719962f2454b8b19182a30bc147824121fe279c0a3847d03520d4c0b94dc78f92253c4858949113e24446e3940728860a2c6e48dcb1ba613c497f9011057a141c011960c9ba719c45f84dcb8ce230226e4c7c912922444a218947212a253c408890b199625acbdb4dc797fe50646e38671200a26746e484f1202137265ac814715b919c6aa884bd0ce25dea6e3cb43028e2b021f6c5e7001e1eac3e4894f12160fb46e38c4d989a312462580251859371e15385e70f8e1b9c3d587c9129e242c4a489111a7e510c25e93ab02da0f7404985db2d9217442834d3f989e31546188d198c9a50fa64fcb492a7e320a1f6c2a7286606342f3800f0f8e1b9c3d587c91292244468c90251d82327c3279443097a176c2e385d1127e141c1f696c905ce3eca64fc7c70dce50cc0c68ec10bce1eac3e4903515c6327c0bc8add09e2368483184bd1a73141c25985da9a331eac3e4894f12163464529ca53191a32440128c6e94a75ee45294d1996aa2b646478cd919bf0904b68922099971c8c82d86ba95c734445718b5f19be368412084bd244205049d54c9f928e42544b68cdc990f44f4ba743c18f4a0f0261cc6d722a9179e3e385e682cf4d2c0b3492181ee2482603c10725b90936083824c800b03fc00242a5aec20a925d5c11b25d12e3e04c8df2880f101c9c9417380d605ca095c12b25ed039e03680e696f7160cbc04b0781ae571243ec06d10f929deb65922693eb01a469c49f380de374a4e9c09f2ea9273e28b8dd6900b507c6e3476b8f621daa394c10522d1032e10980ca8aa750142a946598466447232bd4112e8d19461af91f8849b084c1264611a83e37222f9d6072e9513e6b03961c804b1ee4308400f801e009453b4455a5da06342e985e087ef4bb4a3642979292248c488864f28860a36a038269897a052614585ae801f00943e3843f0be6003a0a1cc4b14162dfa007d70d02921f3c4a988c1129e204413484550ca2050432c800f189a304c4e988052b2202fc154829b040e076427c400f84d205243e3824308aa194432c87cf128e1a2c3d895510286003c4f68aa50b9631ba007c68b001e0a341d989531182251c4549095129e20444a4888d052e0fdc2e5865715b5172e02588a907664cf4b2843f7a68a295214bcabd142e336c39390ff2c8225dc394823d032a434c1fb400f94ea003c5cc4143aaa21ec432c87cf064e050c552800f18dd050eaa8828b02821f3cbbc8952801f012c4a388a907664cf44a48923028605e42e583f7001e0e94a358e0b052d19660a087cf12a623044a4889f1222251c3279443280e282c4b584bd05160f4489888090f5e57ecac88b748ca311543e3824302921f3c4a88813129e20444a4889f04d25064b8283d50f2a1e443288c4d18262a5439394f30cb220168608b7a8cb3273c60987cf1292248c19394590cb25bfc22e88428ca31f3c4a4889f07aa1e5489f828b12462444a2184bd07ae16be1a48bab2dbd11560a48455004a158222ac26907ae1f3c4a489110292510c25e973f04d10526b8687c7048600945ff87cf12a623044a388a9129e20444a4889f04d21a2c5838651191e33645278c4b15b2343c3d783b32aa205e487f814912820fdc22a845704ea0b1486988770b5e21c484382968ca3009413487c704862c1c0a08bff0f9e254c460894912221a2c9ab829305160a3c1e884bf0ca256441eb46518f9e251c45495fb206a2aa460b89f513e650041fb8143100a0d7469f44bf897e19443394b0797fe1f3c4a4889f122244fca0c83d50516312c62a879507ae19cc25e8f6b2c4109a6012826914ef1b4c3e3843f20492656bcb8b1493232f4c315d58d160d09a601287c7087e1a2c13490250d9a1b1c12187cf12922444315874b132230fc217c7cf12a623044a788111292248c4888a0b280e510c982828f17022dc45378ae9132a2dd414984bf0e4e43fc4f38241028e10ba4c8c7cf12a623044a4889f128e1ec4a0c958112d626440a381f315b62a944bb8a749323012c45483b3267a29a459f89912ca125ae3e78949113e2444327977f288522765de8bcb16ca29ecbc68afc8e971f3c4a4889f0e96282c7198b548e9729dc57b46eb987a510a315c6eb17fd17ce3669024885f4cb44b5835302e509a613485dd0bc61e942e985d1200617ca134c0250f8e10fc81286cd0f9e252444f89110582050431586eb227e50641ea828b0f2230fc2179443097a) (ReplayFast.packedGroup 6 0x29fc3f88bdc8a0322a464e8ab502f25e74b3e8bfe885b5d042f343ed8396003c3d587c9129224441f6842d2f3a148c1cf961f0a02195433e887318dd14063d587c9128e28f42808bd68a471f1c00787ab0f92072c1f6842d2f3a10fc4a3910d129e242c53a83b312fe148c2e38727004a13c42e48aab18fe05e42fc86310c46075c9ea90cb03163a5a393c72718e925fe00787ab0f92253c48581cb07da10b4bce8a75128e28f4280caa714a631c2216c7ab0f92251c88688a9155240d46398c9509e214042fb85f90f261f9cad443ed8396003c3d587c9129224441f6966b085a0e7cb0f85cb0caa21844bf89918e6a4a924bfcbed10e759b4a0348619292227c4a39119228a56922e5d61f15de587c19387ab0b951cf61fb87f08b9728f43af87c90d4e172c4db873c8d4f2fbc4b58cd6885b1f1c3d587c91292253c48589471152072c1f6966b087e0c9c44f842d0d4e2d2c1d99581267a0a2c308897f0e791a9e21687c7001e072c1f6966b087e19543d587c9129e242c3e3872710c213c495281790d2e1a9cba086e690c319545f8896b15c6138c66d4727a7ae5c44b1946a79d3e3a2497686a70a0d10b600787ab0f9225240e5966b12a6230444f842d2f0a2a22216c42d001e28f43d587c9128e072c1f6966b212a172cbdb8c088b97252444f89472b02172c88c442d801e1eac3e48949039659ac4a988c1113e5e145f74417868a0d2c842932287db072c3d587c912a623044a4889f2cd60a56bc28bfe83a706340c7813703a5072e00787ab0f92253c4858949113e1f1c14a83ed087e105c393842d0396302c5de8a8d16e230546068147141600941ec8c1318320a2c402c4e309e71b5cb7b41cb801e0fb414a84170f561f244a7890b0f8e10fc39381cb177e306c54789c1184626fc27941cb801e0fb414a84170f561f244a7890b0f8e10fc39381cb100a1b5c81248058f8e10fc4028a9514de282c53d48058f561f244a4895311822544409894f1216227c12089e708fa0de41a98bc52e72051cb6a83d929e606b40d48795051601e410d8301057a10bc34b84f109de27148dd442f96fa282c62441cb801e1eac3e4894f12160a541f687c7087e105c3938949085a254c460889f113a201432a842f09c644c449f83b1076a072c54880251535072e33787ab0f92254c4608949113e218412089e7028e11f422983d910e607e40e5844a885f1eac3e4894f121610bc626442d8f8e10fc3d587c912a2204c4a7890b1292227c5ff8c4f1532305c6188c25028e5b5412084f107b210b40d687950d2e0a2c1bc80792e611c9e3d58ae915fa2c4c58c8b1b16221c9c50584f10caa2c5c34b86930e2a1b5c74491850a0d105e1f68adf082e26445e94a75979e2f5c0128bda882f2b7c00787ab0f920a541f6841714ea1f1c21f894f1216098c8128f310dae477c1208abb156200945694b4b951600945404b1d83e625da56fc417052a0fb400787ab14ea2b7c5a58b1d17992d2e3b5896b15492c765ea8bcf17ae193c5ec95a895bf1eac3e48949052a0fb420b8a750f8e10fc488826315be327c7984aef951225ac56b4a7597fe1d2c4c8d551283213061459038882f0fb414a800f0f561f244a3841709822bfc575955128320ecca11828b0282540459344c1801e1eac3e48947052a0fb43e3843f082e29d44a78991204a1b5c59984c1169d2b8e4a4889f128e44c4ad24991801e1eac3e489470f8e0fb421f841704c63cc464f896b132129d651e8b0b168229ac529d5510b96506220bc41716710fb615783ec8cc34cc427686612a0121f666e8add19be325220bd10d11522cac5368b59168613c422c850087db003c1f68b15188230fc3168da12c5a30d21f6ca530f561f244a483ed19062444a2184bd26d65d421f6ca5304c60f3c14a800f0f561f244a988c11292244453a83ed15be327c7a48f3108fa11ec17482ff05ea3c746ad8f13057e0fbc020829910e639fc4378dff031a063c9c8887d237e215400f812101b63b4c20b8f2295bf510c37584bd028218b49b58cc72cce2b0a1f6c26323be3d2479882e907da2a5e0c681b32f6129d63d58b4b16921f244a48911288612f43e48947212a252449185db0f4a4e32529c7c704c60a5400787ab0f92254c4608b4d1e923cc437382f505f60ba417f875f1e263c9c78e8d5b020246cc791887d1cfe40d423d83ef188521f60c6818f006603b4192480596fa2a5cbc68c508e4f2c745898025163119f639a95a889d329d4b4f8ada898320444858723004a590457743c3848211f41e18bb112ee343a1e1c3c31b42569c25e828b27562b8c0a0838324422e6a1e1cd1107062ed214ac00f0f8e0f0c38c839f052a0aac36b834b2ee65b1214ac7ab0f92252448887c7052a10fc1318f31169a327c4c8864f288612f49b584c1132a5d42260d5df12510a561e1839f001e1eac3e4894912460f3c1538e79061a421414a84e909823102274c3c3054e50cc0c6800f0f561f244a489231cf20c341cf83cf210a0a541f684c18caa589a1f6c263190a477caf5944e852b1c641a594650ebe0c9c1318b4d1e263c9c78e8d5b06a20a5408094e687871f1c1e1843f07da0aac00787ab0f9225444098947221a253c48584e9098219f432a8611184e30645e58b1d18662a6c27895a913ce5b543f394be8cfb1f1c21f82ab1792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13742a542698c9e4f6c13490a2882f5d041fbc00f0c021ec43e58949113e2444b078ccd22320504375416182c229f41d987b12e820fdc5524161801e180c30087c7087e1ec420b949d05560b04bae81610f961ab44a784dd121610b463144178f62105c1d98bce882f31bc1fbc7cb1292193c9ed9675127d0fb61208b4e87774324015436582d2055c98b4329a9623d6c16442b3a482588214bc4bd02824d3214acc3f16f2282c5e24245854e592211ec353221d06b65e995831711058621f839f0e3205840d64239828244642b041ad873e1c6420b41778e42490a0a4c36505b1050e7348dbb03423d22007c1430472052462181490286091400784d726d6496a007c24502ee08f40a48143001e1eac3e489491222501c4a988c1129e20444918c41035a2de44ca969f08fa0ca49808547117231120d6c3270f561f244a48911288612f4a03804f051614344a988c112a2204c491894f132a4eac38f847d08f605041bc8353247e41a41868723260222642a381ad11722a6a0bbc23d0292050c286800f0f561f244a988c112a2204c4a7890b1292227c1228295178e2c5c4e88a95185a312412089e7028e53cc1f6847d035a0f640d48353008205dc51d4295848a1f1c21f823d0292050c28687ab0f92254c46089491222501ca21804f097a176c2f190250ba605bc9d786e300a6016444e8d851c4a282cacd94ff00fd09160a48c3f07ae1eac14b87c8847f193c358423d829230420e5c62d181d058637197068293050c00781cb047a08fc007814302c20f5c3d596b50566135c3e4814917aa0a5464641498f9225244918911029108fe11e816102860f5c63989f715521f1c1598500847b05841eb823d02c2050c00787ab2d6a0acc26b8245047d0a5632a8ae2848b1f244a489231222091432a8ae30e4e2fea122c7c91292248c488894707ee0526a03864f029108fe26b87c91292248c48886a70caa2b8c3938bec847b05841eb816102861eac3e489531182252444f96b505660a520e5c6dd039505860a1816104731b7400781cb89ba553cb7b82f3204905860a187ab0396058411e823f047244f459042398f9225244889443097a501c0278923260a253c48583ed077614344a888130bc65ecc9b581411106091411c862d154109165318b2d02f2091211fcb230c5a44f4635423d847e003c0a181cb02c21eac2e5823d0f92253c40887c72f6615042fa843f204a5eec37184e88beb18b42fa913d158917d6bd981792f760904760922105ea5b422a0caf514d25a7c0bc8b57048b1b8c760423d8f561f244a7890b07da0eec2868951102620444a48923113e2444a039443260a0a2c02784bd0ce208f4539969f0a822b4a11ec23d048a05049a394e88b971f244a78811172e5a7c66985418dc614fa1e1cb030c5a2fa20b0c23f0286003c3a58bff0a82058464783c315b105860e585cb02c22caa2e5c00f028608fc2a0874b17fe072c1e18a6d02c3368425e85e326d605040b043c3af661eac3e48953118205e4bdd8ec10dc60bec1e18b5f1d260e0c57b454196862b04a958c7287732fb459f940b157908fe00781430a820ee211cc179244206ac11c823f1475150615384d7275605b42e590d0848b5b4411ec179244206ac11e824514750fb632a873709ea1a4a1ddc6550e7215021dcd3af0285072e0a1800f0f561f244a4889f1222072c1dc8b290c5a44f463d43b987da33dc3e489491222501c3279443009e12f451e850d0f9225242ed85e326d6171c0a0893f07760ee42fa8a6b0c5a2b1a2fac7c912a2204c4a3910d02f248842fb81ab048a12744fa45cb8bb60a9c9a585cb05d210be217908a8b97176caa7908b05ce10be18c947087db31c45a0952b157d072e5ac8c951a16295c66e8add281609045ff922110fa050414e82ad2d2e422c2fa414387da307c1f681cb001e1eac3e4894f12161f1c2e5843f085e050c33e8611181a009427887151831184600787ab0f92253c48581cb07da1f1c2e5843f085e050c33e861110222184278871507da10bc0a18655001e1eac3e4894f12161f1c40881cb0b9610fc33e861110c213c434b92a50e721fc44a4889f04ea0b0c8b08737004a2e044ed84e30e7921865ba969f2c3e30ca3f8cbc1004a13c45e587158e2a1b5c8c285072021184632a87ab0556587c3088991186519f633e83d68e7b4a9427887c9128e44344a4889f226244e42fb94550fce0e04407467d8caa1f1c21f87ab0f92252448887f10cfa1cf23f8c4bd133a510cb6d8c2c8e7b248c4888c2d0e4f0524a0346b184d2510a0a1c42f07da172c0e5800f0f561f244a78811182e2ffc0a186b116fe1c74b0f8c548e3b1cacb2046b193b21c720a1c9d90f561f244a7890b1292227c4888143279e312c39397a7073e5884145829b07b21ac433b47279a7e312a217c3ed0b96072c00787ab0f9225244918911189e2f2460a842f0e4e2df439e961f18a11cf63e4894f10224302393c9d50e3b138c356c71d05561ab4b7296190cbe2ada217cc4f189210bc39394070c9e09a2393cc492886313a2fcd12f2831172ebce81ca8a475604260911887ef28f456b8a5318090fb61f683d703950fb60e587c707da0fdc62d8a9f2f3a140621f873c885b179c63382ab0c210fde1f681cb001e1eac3e489470f8e1404216979d0b9610fc32a886107ee) (ReplayFast.packedGroup 6 0x388a2f3c5e71571200e80695091b091fc67c485171f19023604687048f931c1438380a50d5d1d9e7a48dbb03363b023a5cd631eea145c7b8432d9e9a381c1968f7a8e7b1cf46b685151ad51cf628c85211f451ce66b78fa50a2e3eba393cff91d3a0fbc7c844bba7c212ea38ac7150e4d1cde689875320f50cee19d95f08e4f35b46b4850f1ad51c5638a851d0a2e3e6a38acf9d1f451bae07f824e8dbb4cdca7146b7a03e362428e90048d631c9447a45f5a4e217d4a638d828d5b2b542ff8cd48d4f408480a86ed1f7d19f633e8d830a2a360233ec5192a0919ee13696f92e3d19c66c4901f0a2e4042330c7a30975172e2e590008c231ed4ad1460399a618cc67445f5a942143c6bf4579814a15e22e5cd850a264032274c4ed09c658521fbd5ab0f95016ea8084ed09c61c6cb52953500b6518415180c101be04442b390fa87c3195439a95b50bd21a4a1e0c9111246510cb25890284d31eac39294ce84734e6c2e1961080331c6400c4127ac4250c4a5882c904f2028c03184ab2d5500661cf82d50d9a5bc41a5400f801e0064621400f8472003c1fb82390032003c09384e304d24dac15acb150c5a30d2093c23900321f3c00784e3024e0f5c14a828b178a2c5489f862d02824d1c61a429589da5404998815302c64c5a093c4ed09c6252444f82a3024e4d4c0a0865f26620a2c1ec8bc4847308e400c800f052a0064007823902ca549c61f89cd0c9e3fac1e0828b08660f8214ac16526a2420211cc23900320a5211cc019001e08e41348c3f178a2c5431682b5186909a6b31908084730c9c3e789491222227c4918269187e2f143278feb28864c141478293097a271c58a91310c5a5ce46158c35227a307c25f88010472238c971854d0b1a23da134c7ab04d230fa15bc28b26ad049e15b96e48033049c00783f700322ffc3d887cb1292227cac0828b076645040a09501024f006400784e9024e172c5aa862d2f3e33ba2e5c4e9001e1ec43e589491222059433d817a824f049c274c01909d242245ff44e989d24ddc00744e980321ec43e5894711522ffc1d9914102825cac14585dd0bc613943d2900309d10ade15b9460851b193c14693da8a031c64051809f2ebe0d1a11cd30512064c041ad96348033006488a800e824f5e840074019803212840074019801e049c3d887cb1292227c0c982390032135c9b5935102824464a7442398f62057c2f184bd27b6135c2b041278a021ec409387cb1292227c2e58603047217d2301c5cb0a02049cbdc800f2d4e1ec43e58947212a336cb488cf08beb44d4bdc8b7316ad172e00785010f62049c3e58949113e193ca7b85cb097a178c9b5815f2f7217369f28b0c8787057c80183c326a5172e88c9145125114062808127001e064c2a080190b962fec3d887cb1292227c88c908d1691172e0c9801912d653a43d887cb128e42543b3925c80331ec42b093db00321ada2b0cccd0bfa32aa2a0c6e32859140600783d72d6a5e9c88f85d3035a422a26cc4ed054632e49864127801e049c250c71b09da138c986961919710fde0b2933a82c34fec29e412782c2049c00781650bc65e7c3d883f682c3049c0b044178c9e19ccb3a880882c31ec40b08141226a178c1fbc4bd27b62c820b0c7b10f96252444f816122324f6c57f84bd0c5a4dac5e843c387960c64152c44f2eea37120d6c037073e3b2c38c8de0824f1ec400781ad2106049ca7a41ad801e06b40af84e32a020a941459798835b1ec43e489491246227c4888c830c9e510ca0384bd05164d9c2d781ac824f24ac25e891128864f74641400f801e049c1e18a990c0230c21e1c7b1024e0f0c55487cb128e42540078ac11c4e2ad489e969115910f0e00786030c02049c3d887c718e63274bd987cb1292254c44f88c1078612845a143c3af3a10fc5ff9119028206642f188570a6e3a7a093c3c3024e2a4a1e1c00f024e180461542b5a26a4dac0a084bd2881049e007812707860ad41fb82af082d0fde3d887cb1292227c26e85db267204cc2e883f709da136220bc417085b5cac14593f08787003c09382b50f620f0a1fbd351227a050488c8a5e856b003cbce842c824f003c093860107ee0ad226cd0a50cc10fdeaff84dd07ae4dac1dccc5d16790ad600783f72f3a18040078c612bfd058688c8bd4824f049c15a83b902c21ec400783c38a964f6c25e936b1842299a1dcc00f0c061804093816107720f0c15ac2b50cc10f0e3d887cb12a623041e18b3309430904a1743c38f621f2c4a988c1199a193c851828b0e3e5ef418c97128773003c3008c6c824f058400783c3077100663d887cb1292227c88c972b0096251c45483b3267a248c327930527b60a3c093893f2e7218b425088030032173446785fd09890ee61dc93af082f29fc2fe8a8087731ec43e5894912220ecc8a081410bc612f4a2184e3113e1f1c1dc85fd275e326a1e1c00f0c0618040b087b10f8e1f2c4a4889f078613645f3940b16610f0e3d887cb1292227c1dc93db097a178c9b5814122320f0a0b0d79d02c2105c280412780961f2c4a489230c9e4c149ed828f127e049c250926d276914063d887cb12a623044a390951292227cbc28269150e587cb3b8a8a84d31f2c4a4892304d113a684587a5085e0c6415e951f089110b6b0787b10f96252444f8911223205042f195ff0dd6)) (q (ReplayFast.packedGroup 6 0xe5c0ae8287006e00cc01082cb0f8a470a165c00f13ee03bc2b3838e858b421416542af86e21a941d5937c83bf0bcc921901702f504fe075870d02da0f945078433077e170c9a582af07b60a7415682ed0f0e518484585690e061c1c33486af064204fc0ef8796855f0abc075416d941e10d41f2843301d6091437182fb05ea0abc1f187790b9e05ec0b6800f077e4d2c38b87c50d5a1e9c16282870892114c52680c1284a38142a38d032b8e2eea20fd361271e4c521f1c3e5141e10d407582f514da0abe386817b269650cc0b687c90d5e0c8c381855d171509465568a6f165d091607582af048a0abc12883d6855f0abc075825114190b4e38b85bd10bd0abe07586cd077e4d2c5078433055e0b4c153839f0e320d2c0bd946500b20c14ab780cc85a70f941df825105a603ac36682af0e9a05745078433260e05ec0a095670e42003c21a86ad0eea0c1438b807928ca405c2bd854707c6322c56a856d2a2e311a1f1cc9f187e109464942af87ca094400780eb0d9a283c9a58435055e0a9c1cf87191cf20d2c3c383150ad61e5cbd2935c875703b41929774855f0f941df825105a64d2c50788e5141e10cc21a82af01d61b3435c83e504a2003c1df934b02f650cc0b6838f262a4dac70e85a5244a32921c7c6ad04c6170c4fb863f2d5a036c7d8906d20f23d1c7bb8ebf01260d7c04e858f12ae36e2157c0eb0d9a5a72128c0eb2696283cb51874515960c8c15783ab07c605ec1c78a0f01d61d14157825107c71b341768be4871f05b443880c1147d0abe50780eb0d9a1d1495d969d2d460c8c16e817b269650cc0b683e31eb6176a121c319071d03ae15783e5141e10d4219824301d627d4451838f06320a9c0bd934b083d0e3e15383bf07ca05741c7923e92075d8c3b248a3801e344c4518ae5192e3164212824107ae2d8a451c00f1a26228cbce8a75147629e454e8903170529e622c896d23ee258c12088112c8229e253acae118a65da45ae4a3b96c22c7c57d964721ea5a7a481c24125cd228e00788a32f3a2cba451c62d227a3202401c6310e4255c227ec3bf07ca0a9c18e8e1b071e05720acc3e5141e10cc1df85c3269605640bd93471de21334a4941598b9e13f41df934b141e10d40ac880285970b2c0ae4851877e4d2c0ac816d13ee1abcbba83230e6f422c39b45c3ad2a4db4117844a81d703ac15383bf0b8605ec9a5841f0485170e33397ac81d7283c07583db147515b64af896112462144481856d035503ae4fa83d701d50c7e98a89f681d7090c4fa86d307ca0efc169934b02f605640b680eb0b86470c18f88a285a70b4c13f815c94774d4412149f5941e10d41f289d890e313345c548038d5e1cde3e287a68d4b03c454095ae8adb315c0bc8ce0863f5b3c4fb42c587c605aa121ca0f086610d41f282c50ada0bccbce83bf02f6014c80b809301b64db4aa489c7149a037c3fc86e7245659c40078d13063e29d4282907520d61454121456d941e10d41f287f92462283c21a83e50ff210cc16286e7077e1a940bd82a72456003c87796950ad91a961df86e70ff227d452f922b0adb098c3a98d131e9636fc763819b15a90c7e0078736858b0f94507843508660b1417987f9077e05ec029809301b64db4918812f01b607943f2923326d615b498a42c5af3a0b1418f45e7a6962e2cb1c431f877e4d2c507843507ca1fe43f288e5213e48ac0bd943302da170c2f385d909a215b45c582cf05120c7c1828a3b075e27dc91986228bcf283c9a588e502f60efca1983e515320b3c40142c5941e10d41f2843305f60bd4174979d0d161fe41e7826326960efc0bd89f50fca50cc915816d001e170c3568803097a176426885750ae23b0c34d8b8b0d4a0a24162830d0bce330c6628cbb1a6a3edc3b0860c9007176c9b5879d13ee03bcb6793f6858b1d2c47a873904da0b1443b88711006011c8eb48039006348254fc05701252a6e1119206883f05b420f46f78cd61bda54cc16d2bc12a567e485dc9523578ca4a4a8fad424c42546c57f1517550c2be46f78d5e1bdc05187c89513409479a819d1d3d2a1e0ee85d50aca18a2540c0f12a5929fe38693588cc31e9433049c781ba037c3ad46f78ea61abc37e86f701c6271a53ec369075d29eea688a7b20a214548264a7b8a36144482f4a758dce54620a4c30b02920c1a537c2411915107e845841e94db003c9ae4a63aeca29c43e44a5fa456003a507d6972696283c8684243848631a422c8c28941f0a741568a0f1715295e078960094a71b848ce4a3b81da036c1d749f783ca4db24fad69524a6112a4ecc7f92455142e285853c938b19a44e249d5843a3be24dbc63f136d27369378492938f19a43e490cf0eb527162ae92b0938308042be49bfad0a18924dbd6ad20452656357808c93231c44046497f8aba4a2a4b5ce991fea0fbc7c648039006390249fc6151b5d1b7636e96c8913b22746a0478d8e1a1e32467c8cf127e147c28d8db6927f3674290905091ef3ae49e18d3c91eb35e47f385171fc5233e82990730a3a36ea162d46b058a0d447f6489d9d7a147475643e38f4a17445c583e2913355dc2328883a8ba103a43ec7110af9200e29085171c6d19f633e88028fe31fc46b34873a91e1ab6356945e90c332fc65e46adabfe1ab235ecf8f033e3a1a2e5c6bd0b952026bed8a3b01ee) (q (ReplayFast.packedGroup 6 0xc9c5ed89bb13724a9c33c95171cda50ba2e6c7b10f96254c4608947212a17343168775254e19e4a8b863107061c84ab88b688eeb2f442af85cf262a2b8c318866329aa2f5a2e6cbdb254e545c31887212ae217323a0caff161a19e4a8b896d07061c84585868f15cd072e134874114161dd40e5800f239625244a9889f1182260c4d6935703e60a2cbc9847c935b0f541ec83b1130b0a2c56f49838c6e09a4007862d16ee2bdc2af85cf0c46198c3188afa8397003c5b889bd0162072a3bac2691416003c5878ae913060c748e59357138a254c14588c10d451d0631b8269001e1eac57e87cb128e42543168aef0cc62b8239fc98115f225b456b4637930a09a4588863704d2003c3a084530f561cfc40783791c360a2cb9582b48e830c744e296e3261211343ba8a988e7f003c60897712e5518de3af800f0f561f2c4a38953212a2b2c460863717a51a8e6948adf017a57f231bc32717e626b44d88bc517fa545c9538679285e1d0439f86370d452c4613489850746003a401d51710064a9a53bc31d02b92616134800f14ee29bc4c2800e9607576c9b74a77941653a44c2d4050b9e4dbc9998ae309ca078c35748a3864613e22d9c5cf2dd243e21d1d405016109a607591cb129216cc134894f0e3e5e6c44f83a3188a5eac60093a122690e8e38f83a320d21c8475587792dd516ce07582690e3e16cc8e58949113e2ffc62191192e560504145952710b64d1c2e7839b07ba139453b88a30689105e461920884d303ac23a95a104d22c4458191cb12922444a03864f129e204449189852396252448889470f562dbc1d984169607472c4a48911280e193c4a7881112462e045818b64962309a42d98ba884d316ccad091cb129224443d58a0b17fe193ca0393db04d212f49b585cc96071c94b2796ff051e42843b149858e4a2614b2747ed8e421a3a058c55f09063adc3d080b08f0b0c7498494c1272a4a822d9c0eb0fda16cca748a0b2e560a2c3c28a6f973a18b457945b38fda56848e5894f102211d45378327188a53a49ab828b160616cc9e44b03a396251c84a894f1022242c32695c127721caca6a89732b9a087c03789cb047929be5bc8a0b29d11fb68e58947212a1eac2af8b03262a18c43f68a6f26552c0e581866315c92c0e2af95a10e22472c4a39095129224443d585c30f42192c334866b265218c43f684530ce612f443e85e100b2195a57dd1cb128e42545708a0b170253545be4af795de282c5728b7695df2f0c572c5cf15c7355499487212a292b865e58bc3179253542e7972e8ea30c74347875102b92b261e58ac895bf4c2489d8e1a95bb198cb084ad7ae560ecc8af967d0cf2116495390f30e620874ae7971895a31cac952476b8c021daa564c66b22d506b601781ac9543199c5504ac7a7965d0216bc66705ad2b162e896708db3452436c4ac18f4a427255fc7a523a104ae035812a956f5024aaf44db8046136a55ac0eb24c92ab602c96c081cf012c0734aab820e4782554c49f16f52a861e597ac896f028c25b4a9d80b248da058c0b12db22cd254cc0a12439274e08789d294f35e3c89a45b3863a16ca53ace1d0c8d29c6389831d26165dd4b94808c94df114c39096e2947f5034a534a3b86aa3ad2507c79b15da4c5a4fbcf5b29f927d61e2920092af03f48d148e58f4e424c2ee48a3888a17ca441d491195d21c6166916a90a3109c81243658f420d942f0482f884220ba3e6c5dd194e5492153c3c508ca4e2413f82a68f130c6474242d7878e0b5a3a6c6472d4216a43c447498c7e408c806901b1b0a145cbd1473784623b5237ec30d27ad1ae6191952e8d4b157c2414653a3b64aaa2f3cbeb0bfa2f7a2e1c55f1aaa45fc4e3859d284915b613696f900cd15263fc87e48a7f062c9ad87768a6712bc21244fdaa2615fa21ac66325dd10ce2ac80f2884b4334968441d8f421c0a02dd34100b50f8e668860115a10f6e18e82a48757155c98a439789e22ae21c7c4e70d0d0c7e33483d6859748e490742c581ae024a157c0410a650ab6325931a854f220c225429d94e21c120b5c63f0a9103ae9a580eb055a0a74845816b0bb903ae07590d0850f463c3298e0e848b5ca49d842438b5245fa0efc76302f716b41e0416182c215da075c41d01d505b61208af282b309045a8413fad2631da075c13f2cd604fc12182a702f64d2c5c58245077e03ac507843502da056445c416d827e090c153817b26962e2c26883e5141e10d427e800f01d61c6412297730ef259349ae413faf3a04fa0acc7c528a504fe12283e5027e05641df8dcf01de1a942d185a900660c7a0acc13f077e03ac5078433086a0f943a4815d0dfa05640b686ad03bd05b61f28a0f086a03ac09f8749077e057438686ff0646091484287e50eea1db43b9816d0aee509415684d1149a195c9ae415987ca0efc0ae8323048a4d2c507843502b205ec156873683bf0f94075870d048a1eac3e68947212a2524446813f077e1d240ae86ff0646421418687210fca1dd43b6877302da15dc2bd942505160ab426880a7149a195cba883372a2e2de20b6c305176e15ea09fc0eb027e05b4122853e82b309141f28a0f086a0564428413f941e10d41f2813f08660efc2e181df07b60a74a9385e71de229b20efca0f086a0f9409f80eb03be05b412283bf269610cc15782c5060a) (ReplayFast.packedGroup 6 0xea48c68b670fc620e407781e100ea45fa41cc3a9072a37142b18b3081d32dc4210846515d61e7407448338f3a270a27ec169061507ee2328421092607eca6c8be3081d133674d8d8507ce215c72e8e3502464fd20fdc421092613f45b884cd08422dd441c82d1110a124c5bd883316fa07ecabb4b7da1ba47ec907483388422dd44194b7b85be1774a34820121ba4bea266c4210926133427ec2212aed1336210849316ea20e416685dd23060b444428b7b02ae05a401c84cd09f92dee16890dd25f6098408d885e96eb10842498223031604e497280e896e700cc00f82ba96e344b43568421156649cca47427380da09ca2efc0931b5a177a1abc7af2a8909ce139835722f12dbe3d093e921152d96110917496c71ecc8b64b61a7f6141c259862296bf4fec729899d0aed2d7638d865d0b85246e48d86f0969f1ed45a74b5b8f2e15ea5a7d5b50c32568a5a5c6c70cb6543a5a1cac527e2555498648e58b9e4dac65384d52b3a2392577c24116792bae1e2973b089529c626984e72b3919a63e18aee8c872edc0b0460d8c1a190c7cb439d95d6590205cc6650b9e570a059c3c526124cbc23780b914e20e7405940b98cd207643578ecb017234a25a0d5ef220a062a57bc7c3091a0b545628b19211600e457b85dc967707f41a34b358d5a41da598c24326292c361e38b0c965f05a4aa685e09093173c39b8a79194e48cc42480930eed0a161e382cd219a0a149f64b2d8c9a3aeca248f9696571f044e1c7a10f4a270a39bd45d0e6e2bea39fc5cf0e7d2c8e8738d1c963f4c64a974b1b958a54bc27281690bc5137e36982d50f86007c04484df2d0e0c1c3d295c895ef0f240968af69633007c65387a52d0d056e12c815a962f0f14984475d8f860b543ae4b13a1963abc2be4b11a35e347253ec9c714f906b60d68038961b0a6ca094b0b9d9610ba57fd3291aaa13ec9999233045a43f257ec6d32ecd2bee2e789be87bf13941ef4af98e224ca42af824295ef0b54acb4aefab2e04b4b434aeb8e425bca285c0df0b7e142a438c3c510e12ba62e78b3a8ebb1b343ae45a39fc224d214ec70d053908a63e487090b4608a2573c77d0af52b8605e946095af0c6401441df8e4a077a2aec0f106ea140c35f44bb89a238e42ae84ba8cc3422c01c96b109a238e42ae93e10cc11e064e284d10aba0cfc2be467788ca40ca2aac0a31dc5123601983c7059a5a1a185d2b52bc1095e0af8ab684a71e04185424b8cee092c2e085bd00e6003c38881cb0f8e00c412b87e50ee61ab488f87a104a5095e03980eb0cee092c3e38257087e1de481242578cee092c12b87732539095e0e58073001e19dc12580310b8216ec12b85690aaa094a12bc7110e061c1c69d8257029e056c3574253891a094c2194a5f8e22575c54c86b48497072c039800f15321c44aeb867704965afc52f4a998e2213442ae8576849701cc007867703961c44aeb824b00621db471c952f0d7219ac9d84a5f806257f435c815c940f02eca2849d3a5523fea4d6c2bb04f249aa4cac1d9089d090e12187029147157401c467780e61f1c3fc8a5e891b056c0a789b088d336243298e2880e703ac03944678b7e451a1c8c279060105ee39293710d6205ec4af43178cc626b20a7c1d9029e080a13dc7110ab216742bb4073ab42072c233871f017e472c4a4891100e6095412d827b097a135c26884e527fe0e4491592c92862588418b828b01e619dca1b85590c96167438143919222510c0e584670e3e02fc1c88207259250c4b10827924f10e460a0899484f7072c039825b04aa119c38f96df29625b342cb9191072250c418b954680e7072c23391cb1292244405f974d27fa4e1423482050282055cb4a88a3097a135c26885d9288600e484f89950d5e0c6ca569431272a0d2495885a3233642c4246809304f639f434d850300e5265638f80bf17fe5c24a6648a38396119c9c2815708d24ff4b6f973f0aba00e418d89d288cf56840e584670cde0f5c24092311312123cb0388a30f4219a498c86b4914712044c496072592096c12c8255086626b4451896f0aba112450384f888cf072c23493fd08ce0f5c56286b488d305a4b46446783964ff4229846707ae11a433189ad220611149d889918e4222ba233c1cb27fa1f1c3e283d70902568423389912d1a080c22281d9132926460ab81690d5e2644191844113ab422cb584215842a27547374215842a086474e49d3873650c24ded4650af926e608b9146936338e49d88323007126b6b94843282b7056cb4648a38e224ac419196d7210a15dc8cf88a29307156495048a386020c0c6d68982804f1e8c801866b0cd2009cb55909b1145260e2be85770a725192451c66b0cd21e8c3888449004e1c042be44338e224ec43818d3b08651ad645196aa83135a5435a81888eeb078c0b1830f0aa51cfe99493330b66078c85c81110aa518deabd8bfe839703ac0e545cda0761a447cc4269aa4e173c5228550839709a40078637039617343d882690f96282c4a988c1001e5caca4c828b02821d0439f862d03e650bc89a8b868e830c7470d8d29138a027c05e95fd09f22a044e9473f94161ec43e589531182251c45490950e7e2baa2e6c7b10f96254c4608947212a1d043d887cb12a623044a390950e22173418e89830c5a1dd433c845906f23c64b878e1a9307)))) (q (q (ReplayFast.packedGroup 6 0x63447b41b3832614340d9807b133a141c7298035031a22720d9c1931d665e1c0d994211e82398c0d08da8892316f445c84d7237910ce5e98c0107062daa1d3c0212d6d0e561ca83a71ab214546ad43a78a2e14647a143959e7a355c2908f3e85df1cf439c42dba042362c28b901284e30b6c17e82e305de3d9c7c9827120590b6e6c586911b120b946b3425d8c1618fa0c3c3d7004f1c4412e8187078a400c559927301d64e24190846500ea0964013870309be297a12ec42108ca0b6c4428493030e10841e29003156649cc9c483212e460e54381825d25ea15ec0868422872b137c4e3842285b70b6c1d38187078a400c9c483212e460e5470e922908471c44a124395884255dc232902905ca103c1ca94fa85b70b6c248922a872b061c2108ab324e609742e142db8c620e9c0c38421156649cc9c483212e46119424b87e304ba1c0c26f942484bb1e843cd862317c1061e2109273271255dc232847512de2c7c73e82db04ba1244211843304ba0e5421083c5200655dc232818688670b9481687e71ff5108e1f38ff920563d94799821106c2118c458887914323e44172902884bb55dc1e29003084203ac9c4832108ca09721cac3c5200603ac23283952aee07541e29003271249cc4b78701074e10ca16dcb1f27120c8cb91957705b607647ac842309220bc4ac292af0e6d108e16d83c5200603ac2328395884601d216dd577078a400c21080eb27120c8423282db04bb124c03a825d0ab24eda16dc421078a400cabb846505b6061e44c840f030e53ec2b18394963f4e2437d87e49633096c0794b1182d2422a4bfc23327651e1632e93308ea3139c09e9628890719749f480b1063a4c2c241897f09f257f4b99932f0f0a5dd43a8908f15b92bf61a4831916350fce3db83f32896449257bc0bf1a512bae32e973c95c73d3cb634ae188a62c5a541c4292ae9270e1869386936f0a2cb95474b8e96358429085151abd25f6b5a8dd0858b00741624939863a5572473c6910b2651ca44bc06f013a162c8d2485586a22862424d1df19091e363c6959887db0fb46444839907221543e1884890e71eacaa54857845e5ae2424c83910aa1c5c42487a110ae5b3493385e090af20e442a88490f42447c26b84bd10722154424864b172225f4a5c48498d9a212426b84d12b712156039800e90931b3416a85db0f4a173c66488b92cbe486241cc75d04951d260ce819f1ab91cfe46792c70db91cde13c80eb05751a9626884e52a5d198658894d48b871c4435285c28ca34cbc3d184828a7f4fe448b44fd8d424f8207dc0fb28c513362c189548813460446885f10b225ddc1c443df808601f49bd80ff1e350e5e9ef89c729161d6a18fcd2f1c8e0c7c94481a31a650c7e7238d231a4d0b465498459154508567508ea483f7233c60e86dc82d708245b2820682b352f422541219666090462f407b8a12141c06f93ba80772bdc03295ff0f8e00ec7c781591066409403a812100f5056681283e728ca0bf417b8e251faa3d8c1a881fa824321cc4198f8f0bb62674359900d0c7e1d24811876f204e52aa03dc7c710e61d7caff8f8f00da40941318f31232601ec44b8507201a0484a32976b05fa0bdc712901b1c323f54b4d80970b0a34b2090d5ff0f8e098c7988c9f10e6225c28395ff04c63cc43d583e70bb6329c25e825102de53dc3cd812d025e2d34571961302d60484ad9407b9e62409472e807b28ca0bf417b8e251faa5a6c02281f11b3101ee72e8f3107ce361403d88192302215449c8e9b28ba491477b4065807601940ac83c50cd10566a3a815880cb00ec03a821505a21ab403289b710661aca168c03b0f8212343e08b191636094644b816f2b3a2a0a10ac21502b31ab40ac421596561772074d7a301d10486aff8719204a532c3a4403b80761f1c16a8873059a2c6caff902505be3d8c1728fd505d6361416a82d100ea0f9c1318f312326085444b850704a21cdc8ca88491d36048404342518c7e1d243b7879708e2586a10acf311faa361472e84cd28ba102477b948723b901963568065112e141c8064159a26a26da01dc03b229e01d435689b705aa0b34356841f201a2c6c032c6ad04c63cc41288cd502b20e5c8ef403b80760b5443994c305aa21cc3e082cd05ca0b7cb1080652bea0164845816f1c360f22032c2df05d60b3410a8ae100c9085616684e52f2100ee16a887329860b7c17582cd042a422c01d816907bd00ee03a82cd211600ec2e7863f0ba60b5437387c105d60f9c2728cb700b23f742bf8aeb2b5a5294545853f0812111407a94851b0e3a748f68ef8842b0b5437395c3059a085418f8b1e842b0b5437387c12b860b7c17282eb059a01d413191a70cda1cfc38885dd2b5a1c0410a887d00b2100210ac63f07ce13943308121025a04bc3bb8215290a361c7eb8f65010e3a7226fc59d0eb50f261e4910880eb2d0c03a430b873657b2032c06528c107eeb7c8a18811346d41ec407596e201d4210808905c607ea044c08908422262044cb7100ea119416680890616108424988e72aed0ea60449791059a0c1e41985dc80eb2dc421080750f860b5457e86d3091a0e6c18384df057501d65b88075084207ee419913281d3361c7998f912056403c07f865080eb03a40fd82cd16e21084abb846515d651743cd84fd08420e6c15384652aee) (q (ReplayFast.packedGroup 6 0x3ec7c680f501b620ec05585b11caa160c30d41cf8e9a3952004c0af104203ec7c680f501b6042c0898e071e2e073c7c3800903ce07c40f58e551db21d346e28f8b0c16160c20b8ea88013042c70380fb1f1a073c7c380091f1204547bf8821261e20b447996fb1f2a3e4c29884fc839f00245c18f88801303ec7c6858502263c5c0858e071f1e02bc41080db180e23b447591a111c2209c41d8e55039e002427b85ed1d0e06c4b5c41cf8216381c0898f171076395407a80db0156073c0f381eb0c16371476c41cf81ea036c41d80ab25c61a120e4c10d1e2e043c7bf810b1ace03ec7c68f890b0a01bc41080f501be037402182af25d601f434588191046207446188f303921d7c3b08f950f321d5c7c286e9042206dcbea8f7b0dfe3e2a0e4c0fb1f1a043478b810f1efe1614037882101ea47cc7c58e7d1db202641068729039e518c7c28f9503923dea157c10b02eb043c18440af9f2225a47c481751c0e02bc78b80cb82262dd2057c09700de03ec7c68587104203d406582af01f63e342c383631ace04547bf8353069e3e147bd8b7f11d6238441380af1f16128c6ec8772815f03d406e86ff23723d349838327088a2e44057436381f63e342c3882101ea0d8c19fc03d104220745c542af9f2a0abc7bf81151ace046478b806f104203ec7c680db067e16dc4a688ed103a4b0c0c9859322b516de1578f7f02323c5c08a8d6701f63e342c3882101ea1cbc1b1882101b6468440e932125863a1c0c9859383422dba19fcf17012e03ec7c68587104203d4065c0cb24110abe04b806f01f63e342c3882101ea0d543b096fb155623ac4748f17104e097c8f881131f0a3b646b3803d0b2505d64b48f8900de3e4441080fb1f1a043c0868f7f1e2e05d47c5809d055e3e541aa876115550abe0858d6701f63e347c88821067e0abc7c3433f8b0e4eb2157cf8b013a043478b8213021e3dfc0858d6700de03ec7c68821055e3dec1a7880b16e22aaa157c05d1f16043c0858d6701f63e342db82af067e497c39b42af9ace0abc7a645b781f63e342c3882101ea206441188d111e647d42db8b718d161d7c4e3417582ea208c479882101f63e342c38b7c82eb042c6b380fb02ea3e324b4c0fb1f1a3e442c3896916f63e2c5b88e070216359c5bf88ed103a05d62b7817496e33e4407d8f8d0b0e2dc441688f316fd2dc67c8896916f63e2c25880d716e2359c08a81131efe3c5c1aa834f1f2a3dec37f90ed237220ec7a68e552dea09e4bc44b9b903a4af25c8c1eb1db12dee07d8f8d0b0e20845bf88ed11d620744708b7b1efe043c08c81151c0e3c5c6b3803d1717465c7c74b7b904203ec7c6835306aa0d3c7c28f7b16f6381c5c58f87257a2e0c6b34b8b9d5218543b94b8381be12a4295850296f7042c6b38f931f2a03ec7c6821702eb05d47c3496981f63e347c8858712d2381c085810d16fe359c78b80fb1f1a208407a84a716f52dfe41080fb1f1a2df607a85b096f701a447688e9103a032c001807c92d303ec7c68f910b0e20844b48f1702265a246b34b759ace2dc601e80fb1f1a161c410938092d33e44109809701f63e342c3882101ea42cc41080691ace023c4ff482181f63e3406f850d1f1e146c28a8f8706ee3e22342ce550c371d347c541c98dfe110430d869b28b503ee08881171c0e359c34292ab03923e5408b8d6701f61be47c74773888a3b6237cc51f0a323e1c7c982171f1103ee40d8827022e359c0888e07007a046c78b811d1efe03d407d8211041a3e142c98ed881f7206c413868503923e5408b8d670222381c08e8f7f0df203ea3a6c1e703d63b6409789688df34e948dc832706563d346d18f7a81f73e2c07d88211f1103ee7c7881911a220740e48f95022e359c03481111c0e025c08d8f17023a3dfc06d858b1392564c39480fb0bd21a2c7c28f7b1f22516c3cc86f90ee61d32410c1c91f2a045c08e83090ede1a844e34685822e359c08d8f17094f069c7c741c99f1e07247c3811d1efe0d5408b8d6700d20444703803d012e046c78b80f50a3e465c40c84a71f22165410988de894f03d408b81111c0e046c78b81c91f0e359c01e851f232e206c41384a725663b62253c81b104e206408e8f7f022e359c03481111c0e00f404b811b1e2e03d425387291f0a164e056832b0b1f11147bd44a78b1e3e2c30f90e2839304747bf8355022e359c03481111c0e00f404b811b1e2e03d42938f890b263e3c28c91971032206c410872911be209c44d8f85041a083c76c8e8703923d348e6832f094d072608b811b0d0a0724a2e4685826a045c08d80db01ae3c94203840d273a12bc13e868496df5ae472a4a839e2e359c8ad81a124a23952306c64f017e5d4c2d6860c8d87114c54142778d8609da5b3c7bb08b21cacaf24b658ea640b2598c1db0bae4cca595d33507ad29c63e093d889cf08c4b5042778e361f0486386c50cb6139c53887a729ca09dc94943ed87da2b4a58fc2ab27e12be612f920894ef0bec172831089074f2c24142a38546240e5b7930c91ef173c5628ca70be522c63578af8913b0c8c1eb48998f2e3aaa1a3c315068d1cf638f9513288e0ca239cd51305911ac69b8896310224fbcb3f89030d61059e53b930906ea059a2e1c7b50e4a54e21b9c75306e642140464215842a3a8a24bc50d00f626742838e53006a) (ReplayFast.packedGroup 6 0x234c46291670ffe1324147814c80ab001c0c99465000a3c5c1118201013e0ea40c74049800e001478b8193007a519429580eb153a178a01ec007000a3c5c0048e550402064c000804904460982003c03d000e012635e8d66800f001c7c381930002015c962403d8326001478b8223031e20cc5f1400980e2359a003ce0701fa064c00080070a1a143c28e8f891ace3e4c17b809305fa3d340118f7f065e46e4748882b1f2a226c1aa97c6800f381c25e85ad001200f42bc8d670092001478b8007270100f60048d671efe381c5cd882911c623b448f91b92df60c9c1958f4d1f2a3dec13c8da306de0c947c586e92fa90026703803d004601547a68f930092002417e8f7f237220a441688cb11e65bec7ca8e912d523e2201ece07032600040498f93001314c47c78df51f11001e2c485871f2a5b4c7c840058392001472a81a31f1d00160c984a71ace0004029809309ae04b40c988572dda0632000c0d701b600243cf80071e2e0abc703810b1ace00140f38001032606845418e55077a01641284001855e381c0858d67021e3dfc0008f91000e3c5c07d8f8d104203d4056803d1ef502b603482130b0e518c40e91ea807b0abc703810b1ace01a40878f7f00023e440038f17042603ec7c6858700121e8c3cf87a501ea548c2208ed91f0a026423b916e800b0abc0028e06800f00047c880df01b6037497d81191c0e3dfc0038e55015e216401e813b1db208640f78125039900f6057882901b6037406f92fb1c0e044c6b3803d01ea02b2057c0071caa036c06e80df25f6381c0898d67104220749618071834a3e3a003c00700023e446e18ed90432002406d80dd01be4bec70380970226359c01e81191efe03ec7c680011f22161c410880906a60d3c7c284411ef5001e00080090f4a182c31280fb1f1a00047c885870012036c2218f85088e0f1410f8f7b000e381c085810f021a359c7bf8f1725e611dc43586eb03262a0a003c00908863e142238f7b00023e4410f80fb1f1a161c07a80071efe046408a8f171ace01a419f81b6800f002403881e7088e3dec04d84431f0a0d640008f91043e03d40578d6702263c5c003847703e2093c72a819300a65952057c0fb1f1a00047c88587104200f4bed407180e23c5c0028e070002032c7c8407181f63e340008f910b0e002407a821300e23e142038e87015e18f445b886d049206747c740af80023e442f58f8e80e300047c880fb1f1a001c12684771efe04546b3899f1f1d001e0008f9101f63e342c3882101ea57e2002c0fb1f1a00047c8800901ea042c087810d1ace3dfc78b8069000a101c7c2849308ee0d4c126886513d2097a002c10d1e2e042c07a8e8722b6397c434881d01b10006871936b1f1e00146b3810b1c0e04547bf8009015e3c5c0ba882101f63e3407a80db00e207ac0e78ed91f1604ec2c18957088e000400388431ef501c609b80051ace00240578f1702ea03ec7c6948110da23cc1b580710952301c7c4436b81f63e3409b80af1e2e00240ba948110ce209c0028d670216381c07a80aa82eb08441078f85080e3a1a038c10b1c0e00243cf87a501ae011c0228f4d1caa04c40384137815e3c5c00487a30f3e036c0c9819d2bde3a1a002c0af1e2e03ec7c680df01b601e41b581371d0e083c7c780051f1212a4281852901b2207c411886b11e649241ef8f8b039e05d470341cf83e2073a1efc0fb1f1a160c5bf40058bda001209bc00901b604dc1e2819086d702bc00487a30f3e036c0c995ef22b502be00487a30f3e036c0898d6706d602bc7c380d701be03749f18f7f01b64bec70381131ace2084961881b104e00243cf87a501ae4e948dc83271e9a018c55a84d52bf902be06b80df01ba4f8c7bf80db25f6381c0898d6700121e7c3d2882101f63e3407a80af1db20f7c8cc93a503de0c9c1978e551e9a04c402f9127156a126c33794a287bf036c0898d6700121e8c3cf836b832657bc35e40af81b6037406f92fb1c0e035c9f18f7f0226359c004882102764e9405786bc827700243d1879f0f4a0cac09d41c99f1e0674743413baa463dea06ccd67104247aa057c193078a5a52004c1c91f0e3e3c0048d67055e381c0868f17034e03ec7c6810f1efe01a4057882101ea036c06b83df1f12161406c8f9506aa1d84b7d836b2efa23a47438003007e010439488df1e4a39547a68f85041a04b42068ed9095e449c30e81d081b30abc7038f8f0012359c0868f17034e20848f580fb1f1a0f7c7c48585055e381c0e48f8700ba3e3c0048d67021a3c5c0d3810f1efe02bc07a881f104621ac4798efb1f261d7c06c813b1f09036606f80d721c64964b70869b0c3a03621efc1c91f0e037c254850306c714a47c941c99f1e00246b382af1c0e043478b81a701f63e340878f7f015e208425e81c907be208c47996fb099a3e547c584b121964afc3508544855f00246b38f8f01b60d8c20b8f8701ae037c05780dd055e3c5c9f18f7f0012359c7c7882101f63e3496193a51032208c193832f0656230c4798f4d1ef6479c9838f950dd21bfcbea8f8a882f035c06f80af01ba0abc78b93e31efe00246b38821082e4e94193832f06563d347bd80630e6e1a047c944fd8b063e2a20bc0091ace3e3c06d836383261af40d28b6e855f00246b3803d1f1e02bc41091971036208c41388f31042))) (q (ReplayFast.packedGroup 6 0x80617e8f9283df06dc70380eb1f223e3408381eb039a3e240378001013e4a6c7ca811f1f1602747bf96fb06aa1d84a4d88f11962226c3c3838d07160bdc36b823b1e9a2c04969863e839b000404f929b1f2a08cc08f8f8b0b4a073407993b3069a0d9c7bd8f7f2df61d844788aa911fa3e1c3a184a90a564a3a0f5cf8f0a1a146c28a8f87039f4b6c7c441cd823e000477e8233276650aa0e4c9450e5222520dbc0071caa07c400a41af996a18fa0d0c60b0acd06662878585071217c442688db252906360038c3c8317232c4768c06823f047c70380072afd05d60008223036a024c00f818a823f001c08f817482fb288486b8a1282eb001c72a81f70029047e2b485e281fb5c9403e40f79e9a0cbc7bf8f93000e3954022800505fa359c07b9282802b00540c640cf85e23e4a00ac01505ee3e4a00acf93031a3d340038e5502fa049476c80a102463a1c00a8f8d01fa0114002800105fa36b47bf81b5065e473478b882b251a047c44d80cf04263e141c58f91253605d20c6cd67000e39547c680fd008a0014941417d9f1a03f40038e55008a00148fe41758ec23e5200acf8d1f0e00540a6c51b1f1d00567c68f87000a001c72a930f105220fc07e93b5002a3e0209dc83b1c0d04de082922281f717a47c740f5a50e01f206cc0071caa00141188227045a3a1c78b8ed903d2397a057c1e7247502b69bd91ef09990156002850d0a56359c0818054810715bc27e85b080ab15bc0418f8a800f050400280071f1a3e3c02a80af1f12036474380f501f6359c08180ad09522ac40b2815f038e2f7c59982370266181447d88c92302207c82492c32dce441c0fc41338bd64a147c840ad81f6359c0038f8d00aa02bc7c48f87000a4dec41188f3099a02b207dc0071f1a3e3c02a80af1f12036474380f500d6436478b8107041e280c7c98ac505fa3a447bf8f952df616241aa880681eb01ac28d85211f0e3e4c6b382f705fa085c86c8f4d1efe3e5478b81090b120d543b0820f166e381c2b78d2b013a3e2a06cc0551f1e001c7c6800101b2146c2908f871f26359c2ec81b10bbd036602a80af1f1203d40028ab102be432c06c40f5a5b64dac87040d99f163e4498a8ca129f63a2a057cf8f000e3e3428a8055000232642f485ed015e3e44743816302a6057c1189291140a2ccc9e085cf078a08e465686470b4216a47ca8735195e02c421140559f1e001c7c6805509ae3e1c07a8f890a7a03642f680af03623a1a07ac0050a62359c9bd882311e613347c593fb0d423e542c4895481b3135c7c380550a1a3e3c0038f8d000a03d47c485311ace4dec06c881e81eb135c7c3850d1f1e001c7c680051bb6250a06cc8c90c09015602a8007253102be2f485ed1f2258947434055a27a0152056d0cb1f150156002863f0159001e0038f89008f2b149cc8f92800f2b147c78005000e3e1c9b58511093a377402a8f910b7219041058233045a08c42078ed91d0e04a42f6817d108a213446288ff0986092c30340079f1e00142b48f8b0946001c0238d670a3237742738f90808f06c4854403d8a3202ba003c5691f16162c2b9883d1c0e001c0378f8f00023a1c2f6803d1f26011c28c8dad1acd011e78b8e87041e03e400281c705ee0bf47a68f7f008e46e41978829104a436c4238729069e41247c287731ef500f62f684a3000a37744e4920d1f22235c305859b0c8a435411690491db1001e003946f0079032e28c85ed015f5c9496140ada90a3e4201ecf8f000a3e1c9b590ad1b864b947c88ed91d0e17aca338a12800f001c0af87e3000a00047c78ac5007a3e1cb6685db26d61e743d087a500aa14342dc80ad0a5e14b4b2d8d672f52010c05781af24963c5ca6c91971036207c46288c90996072c30440af9ace010c7c780051d0e365c0e390ad1b863e4476c85eb2092211442688c511fe032c26540ad9f1e2b1401e8f87000e4dac02a85b90a1a176c0af80051f1212740568e871b2e17b40578f910812231c47d84c30197072c30340afa15a505a056c0051bba437c7c84055a5023e242888c990bda17a47438f91046242aa01ecf8f000e15cc26b85691f1600f40d88055214e1de47c940559d0e381c7c787e31f1217b47c982f705fa3d341a58f7f065e2e5a01ece07000a00046b380af1f121464251858b2586206446888c309ee4b8c2f4860b0159001e00080071e2e3e3c01e90a909ae15a46b38f8b00aa3e24057c59907e1015600280010a32128c6ee8f9121721fcca2f403d9f0e176c9b5879d0f4a04cc419818d1d0e00f405780551acd02be2868f8f0086465c40c881b230223142628015125a17ac056c63f1f2100f67c780052ed630747c485cb155d001e00392e51d0e00147c7913d215a3e442f58aba800f001400385691f1600f42ec86231f22370c76c8615158500f65d587f72499001ebb587e3000e5314a7c40078b2e270486e4005800a3c5c0038d671f1e1af40d292e51ca9001e0038f8d032600f472a976b00ab14e47c9404982de04cc2ed403d800e3e340c990a91a3d00269a89464800f00240248f8900de001c0028f1703260004130826304160884113822508ea3b647c88f85013200f45db92ad064e08f47bf4009800e001478b82011caa002400380051e2e080472a80551d0e06647c7407180de00046d682f71f0e3d3424e804d1286) (q (ReplayFast.packedGroup 6 0x3a1c08f8f8b1f1202a44e48055108a238497180af1f22185476c80091e2e088410e80071caa048c08f8f8b0b1602740028f8f02fa14547c38f8d1f260bf42b980831efe4fac70340af9f12047c7c584a30b163a1c05484ff00aa2114470854f0caa1ba4971860b109622d4413868b1392002478b8001044e034487e8f7b01a602bc06c8f8501ee3b64add81e481ef11d4390811f1f16185c92787bb07d6484a06cc5a92d01034e0f380d901a63b6206cc1e700123c5c0038e55014207f4b698e071efe0114a3c40d3800a4792068cf89023e3e2c251858b1d0e02a427f8055108a23842a787351f2902be0048f1724fa034c7c64055823e3e2c7c48e870946162c00580071caa048c037809d000a0e24824971b1f223b647c28f9305ee3d3402580550a9e238c400826f0b1d015600080a12536047c02a40a9800e3954091811f1f16128c2c580050002234c46b88e121aa153c1c490492e363e4476c8f8501424a6c02ac4452855002e7438f89023e3e2c0038e55000a359c01f80550152002c4e440a99ace3e24034c5191f1d015674395871f1101360048f17044e047c7c5858b000a4dec081881910464bac46188f32faa3aa48f987230c1647147ca400b91ae236c86a88232bce5a3a004c00b00aa3e1c0268f8d001201a40378d671f123e4c17e82171efe3e543b08a430d9a2672004c00900163e34083811f1f161634109809d000e395400280a903e645c2054c00b036e381c02a8f87009a00247c68107023e3e2c2c68213000a02bc74380d1015234147ca835506b63dfc7bd80d91c121d7c0f385b52c060922054c00b1f1a3e2405480d38a2a3e3a054c11f1f16128c8d0800b1f1a02a4b4540d1801606dc70380551f0e017404f80091f1a041c1098631023e3e2c0038e55000a000443488ed0492093c85e81e703d20dfc0608ed91efe0cf41a0813529f627dca388622815f002c0048f8d020e084c0038e55000a02bc7bf80d30ebe03647ca80d1108e21a46bb40d1800e395409180551f0e0134004800501a103661a6800b036e381c02a8f8700020d841ad8f851ef60cf42ba8487075d034e0038e55001600247c68107023e3e2c2c685b511da211c5108f8e815f001c72a812300aa3e1c026800900163e34083811f1f161634109809d000a28ec7ca80af0b6a23b442380d1871234147c440af800e395409180551f0e00240058f8d020e084c002837f1f26093c10b88691f12211c1c44055801606dc70380091f1a047c7c5858d042600140568d67029a12f408385b111de21ac0578248809b00240058f8d020e047c7c5858d000e395428680551f0e013424f8de480ab03447c4800b036e381c02a8f8c81a3143408f8f8b094600240058f8d020e16342d888ed01524684b4540cfaa921782054c0fb0011002e005818a81070284000834d01e616747ca836106b6163c7c2400b8016002410980050106092407c80ce8107219c4138573000e04ec72a400b800e39540f880ce8013047c7c58f910012162c2c18f891f1a06344d78f8680133e44005800903d63e32004c0831f2a3e3c00586f91ace002428680a91f0a08447c88237023e3e2c04e8007000206347c390a9038608c496d90fd1f123dec1ac806f106e3e4c44d82f705fa3d347908f7e8017020c7ca80a91f0a08447c78f91023e3e2c04e80071caa00040058d67007e03fc8cb81cf103e0d6443580d921f9002e0418f9501523e14004800b01a20d4c035c2011efd002e7c8806b001601bc7438f89041607bc7c340099f2208dc003810701f204147c68e071efe027c069823103860022068cf9101063e542d480a91f0a084408f8f8b013a001c72a8001106220dc46f8827113621940688e07013e014407b81e703d2030476c8327045a03cc1b4923d1efd03de108811f1f16027446f8865234a232c002813729023dfc7c6919b0a6a07347c340d18422001c72a800503e206dc9788137048e0c9c7bf847501a1020e0548f8504223e3c7c8811f1f1602740038e55000a1c841b0818d1f0e020c703804501f207c40db80f7039e26bc7c4806f09463a5497e827110ca04dc7bf41cf80d208ea07bc18d1f0e3e3c7c8850d01ee359c28c81ce81ef020c70381b7000e39540f880f9031a3e1c0548f8506c208447c8811f1f1602744d78f8900de20c47c9882705ee03dc9784083831a3e1c7c8808303d60862041c0a91f0a0d841088f8f023e3e2c04e80071caa020c6b38069007e03fc11dd153232d020e0c68f8701523e141b08f9104163e240378083043315cc7c64083823e3e2c04e8107010651ea105c52b25b507be08f8f8b093e001c72a804d000a131446388cd118621042a6814b0c16079c0f494fb1db1073608f8f8b093e001c72a804d098902a6054818b800e178a054cf91031602a46b38f93046600042cd93b31ef6047c17b82fd1e9a3dfc0e68f950ede0dd43ac94030f310736137811f1f16001c72a86ed23a6033e2b98e068153062c7c780a90a32149c7c440a981fe001c72a803f1f2208cc000818b0b364ecc7bd8f8f232e206c41385731c0e07c40548921065a033c7bf418b9f1e047c7c580071caa00147c681b7020e381c0c58d67007e02b429091971f0e208c041c8f30105062e0db8e071f1e3e340838f91000e39540f581cd1f1207bc7c3818b12f107be7c9853703de) (ReplayFast.packedGroup 6 0x51fc6aa949e831f062c5e9817d009a300c5b587210e8a30042199641126224ec84a88c12a2e2f14361847883170134b418c0282fb05f46008bff009a300c0db8bc5035e06dc5e2818b17f605f46008b6b17fe01346018bfd0e461eec3a983d729d244f42e78bdf165a070c5e986b10fea10e43f28453110a2fac20f818f05fa13c49bf851d1b55070e22c8430836f0134601817d085206dc6008bff17fa1c8c0c58b650dca1d4c601842917be2fec5f580fd169e01c49bf851b2c2d06de02681b3a46a300a0d7d683086622245e9418f97d62ff43918bdf09e22d3c835863116c2527a0bec3d7031d05de3e58949129e22344088175a0fe1aacb20404d82ea2ff43d6804d180205f43e59507209e25244a78433124620440bb95c117f616b4271863113660d9499882b1053e51848458157264e52cc5f98a990c1e18da0bec17d17f601340ba94e916ba062a0bec17517fa0134600872b209e05f4219404d809a063a0bbc18700e501360ba8bfd0f5a26cc3e58947221a05dc5ef85e707ae01345f9953b17d505de5fe87ad0f96252449188b902ee151c31b417797d61b8c5fe87ad0f96251c84a89b3009a12442de8bf30c7e527cae88177205106361258bfa82eb5c345fd824b02ea06340d6d70d17f620e40c7c0a929d105d616a87c316d65c345fd87c70cc61d74600817517a610cc3d591cb2b9a58ac4a987210fce114c4608fcf0d7e55d41e28977096a1b4c17d8237250a179cb1b418d98022ffc55984332c9d062e27183d726d653a20becb6b0c9a1eb43e38c0102ea569ca678bfe82eb034c601414d88ea1d7c0a68c030ff2573484f8432829b2fac3da94e908ea1d7c89e8bdf029a05d43778547262a18c491987e92172257c4b190fb10222fec1e087650e3e10ca0bac7b5124a24544898963004a1fac3618bfc829b26cc327865517f609dc5fe413b82760a441c18339029a07dc1ec414d913e22ec0fa897682770a444478891075a22fc58e83d882730e6c91f83190aaa330209ac39b0aaa55dc9c4846508420c64442849328d204340fe822119820982099c2b3052e5642092cd1d122224cc48790950e564ee48bd94d512da4b0203dc1930bfe05e40d9901100f6267472986b6823f051c5a840ff81520eea07ec72b1a3203eeb1f876281f31fcc91840f78e3e054207ad4390b9e4d1c01f933281b30c349c440d3804e01ca065d03d1d4e3654718903b0196410a068d2a11bbe003a063c65512361a4a057c7b32bc902a607580d1078a501406385cf26de4d1c054871724ba02bc01080592ad6187c2be40d181d64a7406393470fee1fcc057805902c6014cae5927f087e1dfc12940afa80a031c2e7936f01522cac38b80af0801031e054940509a2173c58184e52bfa2cac38b80eb24ba02bc70e8a8e815f00aca02855f0aae156c7a992d72bfa112a056d2a1089102a60579405015a02a406880bf017a031c82581ae81a30e7c38b9405015e02b405e80c70152034491f962303c6134476540d1815e501405680bd018e078cbd2871706320c5401c879709a25932063c6290f4a3dbca6e40af8e2e1f941cf80af0ab6029438b8ecb06960ae405e8319007102be054855b0aae00cc00f92d70cad02a6a0e80a92aca507431185d5015a02f40d640adaf4a1c5c2bd8ae7068e1e5a054c0b101d600aa041c7250e3e1832040c21f08c501f6976965303a501c69dc8619004901aeb8584e309da0d92034c02717fd01763e380558ff248c2026c5cf16622b9498c86ae808f54d40609541080100fe02c812f03fe05ba01ec453138500763d683f70d29005601780a3003a029415d87130e11002e01b802305750026294899c800f0004744902c800b0014005818d06c63e1a002c00b000a140c2598009000e1782002c0091f0e00046b3800b023e3e2c0028599015a3e32004c0011ace002c25485270a063e342c08f8f0a420152000cf931f1e002c0c5852b0952002478b800100ae024c0da8e870266001c72a8123023e3e2c00a8f8d0b060274002821705ee0bf47ca8f4d1efe0d54084876111aa4f1c10e821b1ef63e447c285a528750056023800b80123c5c003800b002a00f40da9274807b3e246b38069000e395401f804d023e3e2c7c480050101005600a80091e2e002c28681750fe100567c68015020604240358d66802b002478b800b000a001c72a811f1f1601347c489c911b6208cb058d67036a00f40f380151c0e07f476c81251f1a02740388f92807b01340058f8900123c5c08f8f8b000e3954002803d1f1a42ec6b387f1007e040c07e403d809a002478b800b023e3e2c7c484a3000e395400290bb1ace00fc7c7803d0a32381c0638573118a25e47c3404d80123c5c7c480071f1e17a47c8804d1f1a44d4856404d9f123e3c00580091e2e013485d8d670a32047c7c5858b00ab001c72a8005007e040c07a404d80aa359c0f38f891f1e14642f48f9100fa002478b800b04463e2404196a11c0e3e3402e804d1f0d01f67c48f8f0bd23e4402a8d671f123e3c28c80a9001604e40038e55007e079c0048f170446047c7c58f89094601bc04e80050106381c04f81fd2d423b647c681250206013403e8f87103212b43fd826b007102a600385dc8107002478b800b04465a8400a405580123c5c0058223000e06d4183818e80173e2474395870016))))) (q (q (q (ReplayFast.packedGroup 6 0x1c467c41c78fea1252074c7f5284e26743ee879d0fc244b4548976d292a071c24980ef294a4e44858862505ca19f407442498fea3f2a123c7f50fba1e742ed9703097a091c11e87f50fc2509c89686db188233dc5d383b30522535a123c0eb02a108f60a087f51529070e69e8db90be236920bec7c30869011e562805b09c61c6c0b1936b008d05960758c0081131eacb1693da80ff070c03f87c7280a44d49b58141097a44f43568883032605940be9499210251042b093f111ca0a2c3d480888387070c89a898726d605040af81af097a57fc1f184dd2882152a0e1c1c3158a135ca0d83d6838701fc3e386ad1106057c2f187ab097a4f6c27184a480ff01fc1dc85fd278a4cac42d87350e4a4f2450697aa80ff08f442d94ef07721eac31685fd0f96288c50f97a3129e251c0e1890b212a180c03f942d0d964f2211ec23d158e02fc38f8ac5048e1294a9a887319a108f61eb823c848f18042fe94852cc65e8a11ec85b29de0ee431685fd1446287cbd181c309ae180c38b942d05a616f43658642847703ac0d7416d94e605b45c4423180c62ad2116d40717fd088e6808cfe805b00cc0168cc0843b55242ee421983b22714357871109f246a438240658f8e5224a6184290db6019210bc0eb087d082e3d890c28317062c9dc40498092178a100c28b266107f614581348387472c392964f129e22bc99583531022070c3b141f1a6862caa09bc211026d02b680180ac83df1b145a540b9a80a02e20f5c027054d07a638f878083cb19ac43841d3aeca0a720e6c4ed1685040614d8aa080371d3c00d40af81461ae204fd2a30f1101fe3d983e080ef1c3453140518cc61bda027d34b1e71010e013892e80831ec422c880e802f32ac2718001995607341e7871b03a6197c00086d72c3e13ccb1780ff273e005c8d5857c802f11fc38d83f926a900066558c1f039a074c32d871b22ba32c4430875300ee1a24057800105d60ba46c590071ed20404027807f10362314263849d093e404c9b09018800332ac32d801700820bfc0008f6910aa5be4715809f28ca014450740419aca367c6b98855009e21dc46284c7093a127c6d593611b61005e08080171f3e3d44027807f10362314263849d093e3eac9b08fac802f0d440208f6d0086005c36a404180825a6442a40af9956196c32581e50842109c17d82ff1fbe3d746bd804f0eca24cc49a893b1246252c48988c1239628446348cc31a0602bc55c86ef12e6117422d90ff2c8907963cd8fdb05ca0b1c33b8453115e02be63480af1a0501de32d81cd0ea621848ae82ab0cfe01dc81682ed1fdd01de3a98861196240b421082f305ba07948e590551b7e3ed44a480430daa0d4444f881904ea01da0f2cc6907062e4a0e9ccab0e3655a434386830d8e0bc417a82df05ee21843a980051b163f6c80380430daa0d4400bc819103645dc46282c3002e131a0e7d08b07b2050499f41cdae862d0a0e1c1090b0e2be20dbc141226a4f4a0d9cc4108b232120d7c151035b300c01e80f718021fdc0268c3917f649cc039417d82a2300c01e80f718021fdc0268a851872480c5fd9273039503de0be80f717fe00f4601818d00e62fec32e973d0099063607b8bff007a5c8c026417d81ee2ffc0268dcd007903de01e804d01ee5c0c60140f782fa2fec07b804c82fb01341608bfd02fa00f40268d1522c60c349eb8c0282fb00f4026817d17f6063460182c11a2a1bf45fe418d809a06bc0bec03d00e6300c0a8c03d0fea427c026414d9bbe2c5a01ec03d17fa01340a68bd302a22f1422c87b7009a1c7c03d8c0102fa05ec5ff417d809a26cc0be80b129d105f601e8bfd00f630040a88bc517a601344d9817d06362c6a0bed71528621c841bc89372a2d05460be8bff00f63004026871f007a2ff41608bfb02a206ca0bec03d17fa05f40d9803d17fa01343f688ae829b0b045fd407b80f6300c01e81ad17f901ee01e911317f900f65e9807b1806472c4a39095007a2f14a8b8721009a003ca2b818c807b01ec60191cb12a623044a4892317a600f45ff817d115e1c8402683c528ae2fec4c295a6807b195439a86f1007a22ba03dc07b18021cac5e9814d178a25b44af896112c624444898811036e2f7c36c8bfb0c9a34743b18973097a16b4275953c836f01340c581afa45a2fea0a6c04d136605341518bfa829b522403d8c010e562f4c0268bdf03164ee40be8bff010605320c5c64d0e56257c4b089631222244c4088d1d12e6143c3b1407ba29e01ea0becae1009901ee88886e117be2fac2788bc50d1601ec0d740fd8f761cac0e1404d82fa2f7c0c78c0101fa2f4c219818b17fa01345b38bc4809b0134a448c0282fb03f45e9818f1802062c5fe804d18062dac0be87b30e5610c40e1964108a62f1449a83c514e2244c15e869917d505f607e8bd3031e30040c58bfd08662dac3d9872b08622d9cb2092e708a62f14498862b212a27f4a4f94d481fb013460181b717be05f48b180fc82fb013460181cd0db62f7c07ec18b17fa2fac2788bfb031e30040be89b301fa461c2d685b3293d07365e2818b17fa2f7c0268c0317d613c403d843b150906de0268fc7180506be69b8a84831f01346018a7f02f9062e0be804d1806063c0c587bf0fe64b3438686c92af1062e0c58bd3031e05f4331804d18061b447e78bc50866) (q (ReplayFast.packedGroup 6 0x291a034c9e900d2013c0398a3703c625240fc875f012a03ac09c848317fd04e609c81e3129207e44a4889f054207f44eb42a18ebe0254241420189061d4a0fec2012b0104e60f180eb128e42543d1865b147a4ee4229844b274e0aac09c803f2a0107e6491809d01361bca0f1c9491246027404d86f3009e01cc4a4889f111a025c04d81e313ae293c4d280eb17fe4464260833683c7268402780731292223404b809b066e0a2c3c28a3680d3013c4a4892313d2078c98281f9141603ac03441f993d2252448881e312464c140fc82a1009e009c5ff81fd26ad0a8604a8099013a025c500841b077a450c8c582a105164e0c33a8a3d0c961f0c3d382c71de638840ff8ac0858f1f0ca0a94db007107e602780d31349078e4a481e303f2009c52042a3855604d20fcc923009e026c9eb83a524ae28f20f1c027149e0746027809d01364c0c8e541bd80fe1f3a027c1e3060e06f44ba80eb03a2265c4d4809b012e013c0a394bb039a27b20dec1e3009e0c1c0de862d13c506f618381e3037a34dc4fc92e1147a4dac25e913d0942277c4f6937f13c1078e0f181d11341078e0de8097013607e40f181bd03f234dc52341f9854625ec07581af009e09040de8099012e051c0fc8863075a502c523914f13950a8e027809701360cd444888bf2f1a25ea0f1c335112624ec21e94750e3a28f20e8c1d1009e18b4511404f809e262a0e8c2c703a101ee075807a83a3173c15181d1079a078c70e89be83a30a8c0de909f26d20c1c04a809d01362b1452381d104ee17cc30f84452dc219647e683150e5628f2151c1bd26d25594311855b148e025415187a90f6628f418ac1d12bfa5ed2151c6232aca29042ad81bd26d2027404d93f308a617cc0e8c0bd0e3e321cae584e5160e2a320dec09d013606f452e81d1143a1ed415189a7062a296c9f9845311ed0c5615189a703a20b1e04a80b08547074418389fb037a297404a809d012e026c1c183351116224c483893b0de6296c30985b283a3013c18d8992837b06f40548a30837b013c3168992809f292c183804f037a27a45118099013a272c8728a14809f013c1eb82a306460f143e0809503a254bc01a89d483a30b1c0e8972c858f07441518d3b009e0f5c04e80970412081c2148e210df62924aeb41d1837a0b1c2148099013a025c7798e2103aa0742163c04f07ae0a8c19180950e022c44ae142a3837a10a41e2809d01363ef47ab8fc3144618cc50a41bd809e0f5c04a82c682d73c3477086911e01030e3488df080bf025407983e70132026c1d08ee525f6042c08783fd07f6351a027c32b017e4da419c805f2cc2013a02fd3690672120404c80970136036c07781d51bd60c742b384ab190e0a72027c0bf06564da419c84810132025c04d804f1bd637dc8d88207063a0c544b783931bf212dc02f84730fce37ba02fc099012e570c6f69511037a4f7a027c0bf03ce030c00680970136013c22294311c2a4ef41968e0d22ea399c6fd8de31b36384a027cad703b202fc195936906722b1c240805f01ba03c469d804f069250c47ac8f1106d20a74b7184da80bf076405f832b26d20ce424080950e7a017ca588329140e018402b83492c4234a44b7816b21da10f404b92e10cfa2184715405f812a076439e9369067248c424085690b2e46444dc972705465884a18920500be111ca0d95110c42514cae187bf0fa21f4c3aa43398902025404e8097013615ec7088b8f2d760c540ea84450eb21ce47178e3f215e1f9c71e432d812e026c2158e0c865702fc0ee8325840a3b541138afa863718b4518430780e2292a176c31d0e263adc32891a90e0d059e1df816685cb34ec3cb42c78b9e2a1c0ee859f165e57f215dca0b04750acebb590a90bc10abe0308550854f028c05280e301ca5d6214ec0bf05390a8e08e871f15150a7654594b0852f478c1a54277807257f47b74275814a228a00ad743002909263b38749049109c67e88ff308ee3cb2130cad707ad094e2f180572f21014e2f180530091094682587cc849f4a84225424d983e17fc54942499a82069c7404247947e560a038c43900e108f648c899d119d03a636e87790ff901c63fa87e10dc203ac074807101ed03a6075824d049201c4123823d284e44b45e58a8502f203a427885ff092e3acc9768e60849b01c49ba8150849301c40758bf080e301c412440e99f8e32c2038c7f50fc21b8407480710fea1f8436d8cfa81d312f4038823d225a03a48db970329e22e02074c3b3048e193425e823d21ee0f52038c247047a092425e80e900e214fc68e407180e209241e787f50fc2093431886e50db632acaea87f5284e1f84372899d0fba1e7431185690cfa36b490f8a78849b093412394d512be227c07480710fea1f8436d8abd281648c459f424d848e53544b0891311f203a439582490ebe1fd43f087dd0f52509c37286db133a32ac34c84f1057a25cc3c985fb296e404c3cc900e838f05e455840e9849212f412387f50fc2509c89686e50db630fc3268d1d121e2414a54897280e31fd43f087dd0f3a1b9403882fd093243642ee40718fea1f8436d86e5049201c4a13899d048e1cac3af80e906f212f496485710eca24cc33e89111a3a32aa038c7f5225a09243f086db0dca091c39584bd0fba1ea40e384532eda1fac4c4895f122234746558ccd0e22) (ReplayFast.packedGroup 6 0x1c7c19a833f170a0a44388871718ca32c43929423280e0ec43c8890d06590cfe0ef833f26d232c219fc71f171a2b8c09d871f0e4a1c441eb8b3886731c6c655433580e2077e0ef833507ce005c11d4335866a077c6558cb3001e0f9460f87b10f96252444f83392c3e32c421680f686732f7c9d0805a83bf32cc19a91cb129e20444a4833919620cfc38f81df195d0cfe15d8b8c867332cc15d8b8d19660cd48e5894919321ebc657892312220a3405493c4866f1c9419643359966073419a89d901a632aa157c5cf04d2469c15780f4866b07346598335196603ac6558bdf26ae0a2c9928b8c85cb112c2248a5f03aa0b9219ac2bb19550cc64b681c8865b24944b0873a85e30bc453b42b185620e3a051c0a3014a4ac20ecc3cb2aa5028605081d90d5e1c3c343821909a60c8c22296aa819b0f1406689f4823f047c0d74313a0de41dc30a8f0a85bb085466785cd208909ee1d98d7084eb16ec2d5426581523d5c01541f9a16e18e49db826502b211c422541f7855e01fa0e4d517254e165422c83b31182229c40a847908f656048798105042609ea0dec42b15d904de0848587037903563d9872b0c9a2424485938310aa1a5200ec72b0c9a0f9c8e5801d2a0e413cad388af129e2154485881110f225ccae08585021207e2055c21106a604dc43580d4814f5164647408185aa562c8e3404593460aec51c40018516004c447893502ea00041868331066e0df41c280a70516004c4b087ab0f96252444f83d307b21e541da81f7008a0202053c02705620a7c1458013126a1d8c39095e924ee09d40538013126a1eac3e58949113e0f640a081f72b8254dc5944081804e1eac3e5894f1216029c38783e70b5a1d840558829104a21e4161869525be57a44f8967b04be4caa000c28b0026223c49a8a0b07ce213c94587210eca1d8c1be83850b5a00043d587cb1292227c1e983d9076a020419b81f7008a02ac4148879058607243408fc505ba3df2040c28b0026223c49a8175109e1c843b2837d0101072632e870f22b21a0c00b8e9105ee0b7c38a40018e1e5d0c1f380350962543425584e105ea0bdc2fa800081031ba4145801312c20f9c3d587cb1292227c1e983b50626221c459967b01024caa009c3ad1296004a001c00303910cae00197828653000c473431b800645c218ac0032b9d05ce0018172861f000c34f430780061ca2073c00301cd097e001825e85af000c317412b800604aa163c003221d0ae60018ec48543000c1bd427b800652ba10bc00328a907f6001918883f3000c9a441e380061ffa06ac00301a9074600191a4837b000c41b419b800625720ccc5a925ad05ae272908a82731d4c26f859d0ad23b5a092ccc1213e0c6414d82b881932a0496b40c38fe61b7a060c291281e560204ecac3048231da04dcbf91746282c67840998ea213a499840978232482a04ac36d014650ec65140878f82590a034c0030249017e1918b1a809f13bc27a8c988007013c00189492395004ea1e83d28007000c8e5804e8007000c034847501d600f2001c1bd079e04e404b809b0e22000c00984e509c626b439b856f1c2e0bd47064013913e000c14580119a3e0f62006c7110ab209ec3814003827206f404a80030042139409e80110abe2c6c446809701360032008c4e502721c44446809701360b8443e8059268e003600690c5133618b44c0400d944e18b44c74003958a025444f81d1037a253c48581e30006025409c801306465e42001c0950272074400983230072422c1d9800d0192026404e814102ae04bc09683d92666017c8c1830f01822edcad9915101be000c7688e731a963bb40cd8086800704b409781390022000c04c86ff0e0215bc998941503fa1f0c32493fb147a07e40b5819901863c1c73b8f051aa217c44e741998f221e540cc869683f301a404c840308163b3477784771dd10666006809902d639ac76d8d451dbe3b240cd819881871a446a48ecf1ce2249c775405f812a04e41918039025e4d4c0348475009e1f1c04c8097171e37b437f8701042e37e47429415147a100c9fd80c31bd1004e1d987950272025400982a100be0e8409786af00724cc40fc81fc854304e404a8099013a026c77392b1025e1aba02fc139012a15642b7813d03fa07e401c8157025e03048a8845101ba017a0fec2a1009d004e1d98795009e0254a80801303fa15bca3081f90543092c4e841fd813a026c7aa83d11cad004e04b809b1c060f4400941f9809e04e404a8033159219ac16b89b1057a28f4390801c83c7251c84a889f027202541ea81412a0220343d085d3211626c439081e500d2013c125951713a107463d283b107aa0504a938a452bf906f603489531182227c09c8095063a2714351813900d2013c18e871305160f641e9814107624cbc984977508a611ec23c823706f24e1490295490bc215bc4c88706827304e40278a41037a4c1209cca41009e04e40dec925129606f209cc1d1009e01a423a800f027228f43e18099013a078c52a865b2396252448083c5238628b497c8a1a83c7013c09c8a3d03c61e3c3e5894912021b0404c809d0152289c97c8a1683c7027404d86f48273027404d86550de901a602780690f961eac027406993d225244918069027256840278a5501a6296209cc0eb1292227c09c931d1376148c4ed4139a4e6))) (q (ReplayFast.packedGroup 6 0x407e804100264d5c63c401399d60004003972b26ae28a461b91cb0026252444788bd113e0f4c1d880b3173e41fc9c595f280830a2c675800101d603f45fa8bd11356569c5fb86630e2201048e5894f01320a6c15481e91d0902664088bf5073a2da2020cceb049630dcb958bf4800303ac07e8ceb000e2b1c0208c7f17a22e1c079828b00025cac6074041800e026467580412396252444f80eb17f21c3c32e82b12e860482020c0f3051633ac02080a10f5605dc675870f0cba0ac4ba18007158e2ddc8e58949113e0f4c3ca81ef172a2e848f48ad108a6005c35a84cf22b103ce04c80068143001c56380eb16d2472c4a4894f111a2044079817480830f9c675870f0cba0ac40038ac701d603f40f38459031628ac5fc8ba30416010445e8961070211eca8b92a7046e084c3908595054249dc435818f051604f4050856f0409063e7469551033a397a0c5cceb008233ac22c91e9000e2b1c075838316d22e844db91fe82cf1a3c5fb4101800e30dc07e8c7902ce25b40e48bf481fb03f4675810114524a8c1254125a396251c84a894f10221eac9b8964f2c6258f4230845f058d04060808b1b000d040607e80eb19d604940808ab3059e01cc61b8bf5029226dc564412581fa33ac0928149063200a49c4845300e624f4457414987ae001a092c037004233ac00380d30d6a33b422991e92b4233c207ec23b19d6001c07e870f0cba0ac4ba191cb1292227c04c812185160a7c0e740fd800e0c2c1eb40f38516026206ac0bf0e2e57f4a97966b04ca2b9c14b409d878a377c224844b0642075407940438b725cda01ac5c7097a459200fccc10066008456283c3063209dcbba821c8033386c18e87412ab65e2a003c0eb29d20064003914f168a30d401a8043013a007c45094851c9d00d600c8d37000d007e02197508033010cba88ceb003e010c00783c519ce03ac8e58949128e42544918911000e073467182bb280e2e74a5a828b19ca09941cf86cd05aa0c0c45c84270031007e67581cd000e338c0e382bb23962e744a489531222230418e83c51596556c22795ad15be3394847828b0c9a5772003c12119c603540218c7701d606bc6748007173a0e0cade8b67051647fc6724007803e00d406a812119c603ac0d78b45008631dc4508ac3087a1b6c51282ab05820804a7096b30fb633940a4837101fa001a090c01f006a0354674804318ee03ac0d78a25168a04fc450931f158629bc970812519ca0de45b340d5803e0ad201ac0350086007c5364035808603ac00f8035187633d406a8c00806b010c075803517a2320460780d5885a048201acc3519d6010c090804115d60e0c5ce401f968a010cba8818f078a33ac3e0825f2f560a74671818f03be2e745128043078a0f9c229846f08e20cd4673932f1272423c00f803515ba33940c580d4866b1c7c66387b502f50a760c7915d19d5097e22594fb0852104a0efc0eb035e010c675975102764574671418f80861f1c07587f9031e097c14e809b03be5d44537813b27a50a7602187c7248d097e0758b05168e282c84f8af0831f010c3e387f9293a2e74021866f2396253c4088c7719d21c7412f4043831e01c49ae91cb1292251c4919095053a0f1401380430fde339a14ec071031e4d748e5829d19d21c7c4a780272712339c18693d72f36097a14eca25031e01c49ae91cb128e4254417845308da11acb3d87211131097e67281ef19c5077e5b482bb17e9063e0c781c701d630d421694e8838f072c671418f80e24d72090c0eb02410546335803306460f2c0ec84fb2ab1048609083e70396003c4f78b2718de2f543b58aa5198219ac19184fb164104de3358033004226c2090c3e7001e072c3d8812101d61f2c4a38953212a0724584862d10062fd2090c3e703961ec43e58953118211648f48b49285e01ec0f9949880f701ec67d40fd8a56267207dccf705762e9a07bc51b002d01a639a80688183342c3928d0c80d31cac6874017802e32b4034923503bd020e214902a80d3077c034968318be01a40ef8c1f01062ccc075815111424b845584083983e077c22c80eb02a20ecc03480831ae218c482b97a28107077c97081c7193101a66568017802e03ac07e80f71961005e0608b8d002e030407e80fb19620cd40ef937307660f9c5638cab1f4e020c14580690e82282207dc33503be32c49b993ff18be11645b391f706f204840928ab080d30ecc7d38069051612f41ee829c802f0cd40ef937301fa32c462f872b002e063c03680d508ba116c07d8fa727060ed4487891105864254499916129aa1d8c09b876481f703ec22d845d00da193439587b305260a3c76e887710fe21e446d81d1070e1d9449989351262244448990951a3a25cca6a849d252a078c2f783b710a503ee326872b0f66097c8c386930b0e03ea12fc5850b223aea06ac64d0e564f9c8fb895922e625844b1810501aa244c43f897311e65c720c7c64d0e561ecc5b1869508b6242c4898963126a53543b187650b0e0e1c2d888e913fe097a060c0c101fa32c4395823b031e0cd40ef9373047603f465880c118160f140ef87c1002e10a41488286831f2b8c00b40fd866a4d640ef40c18182073465580eb066a077cb2e9373179903060e68cab0c9a030407580fd19620c9c0c743398f36452a19ac0eb066a1c7c02643358672) (q (ReplayFast.packedGroup 6 0x16c029c0312a5d011e02191330f3a44a4021843d008644cc26b805300e2007c22a85d1227a000402386cf239e098c1244095ab1230b2023c6e524a9010e89e8047012a135c24084672d9a007c2f095270f42174c04c9461014202fc1eb80430d6a07644d892a123510286b6682092a6a1ad419182288133135c2f087a52a4e1204233892b288e02ecb4685b92a6a081c0ea93b704ce0c84056409589ae011c24096cd227a2c6c02dc16909ae120423396cd003e00dc02d953500861ad419181d92542086202dc0bf03fe07641eb4047a27a007c023871b018a092c9e94047a27a4d7400f824b227a02549e9913d008e03ac02d84d72d9a0e9c8d3953500b200fcafe91c12ad5025600f824b09ae44f48ac93d280eb2d5c1f48b54803f135c05096cd003e035403f80750122109c495936b26a2054c42885db158a026466095350da61e743d087a5059a1e0c0b0921b1d9616e404a828880eb03542a084d701425b3403a94890a91035626b80a12d9a03cc2df85b901aa053407a40d589ae24ac06a40f5803e03cc2dc85bf2ae6135c05096cd01d603d404e80f881e7135c05096cd0aee156407984d701425b3442f85770ab203f405b814c81fb135c87c9573003e03e69e980b3857629ba00fc01f09ae02cc05096cd008603ce233809c8167007c07584d701aa03d405940d589ae0284b668091084e4d44a4b81631982176c5628099059a2c34a6c8d970f06100442f85592496025438240c5a27a4d72059d48926b901d60758074803f135c05096cd291203ac1e280c50fca007c03a80b3017e0b4c3fc40b381d6135c05096cd078a031400f807529121f948d380b30ff1007e26b892b26d6007a062d489227a0f5c9ae40b381fe22e2050d13d014252243f1923126b902863f180a105761c6c89e923127a5028638f87e3227a48c4537409ba396253c40893d70d7658cc13790a0803b2ed45dc801d1761026626b808f0b7e485c28540238042008c336404789b2011a035cb130b3257da020c1cd006b092c01a8c83187e00d40758459007a0ecc035953322564f44a0c9401128e254c0ca804080d700d40758c3f007a064c2b0912b128e254c020d09511525064aa8804b07661ec499e88c127a2425c22c895b2802072433c90f30b2a0d54109868d057e04140e8812b125100d60398c3f00e600d402080012a6644ac4a3910d159a18d4666404180e6005c01a9531008100d603580350083173c00385f9008101ae01a85cf280a2b149b581f7226900d603993d3032600d4003807308ea079c12c815f0ac2080c9c884371656575431f80411d3a3cccaa894190096048c0a5916710ce0312020c073187d00d61cd8073064e001c23a8c3f1466568467d81252e565dbc67c400787ca06ba000c00700e20002009d2e10081001e63b80070475003e3928bfe800f000400780131cf6001a007c00f01321edc1d98013000e01ac01a80a080d700043f9809b001e026422c83b30026001ca3f911b07e60de41458291057a10f45d1830300d61b445d0409b8132004c003809b02be0284a8d8e4e8143000497094aa8137003c04c87b70766004c00380358c9a447c01a892a8133000461a914f19d2004c61a800f0002001c49584bd29124b8400b8ce526fe331a035d6730cc1010621494892c0a00ea009c00f00260a440208ce92b7a30d41e280010f8210a4a3a828719c9010600080f9000d004e23a83cf000e58140008065143e331c0038ac308ea30d409f83b302f225046b888ab102a22b403e863b113e259445e91192a2e11e423d8141057208dc0d185e3063e42a475c400f99c6003c0358006801f1b6c000c0070002587c6718ceb0496003c0098ceb05762e72009c0070002587c671400f800e003c00080eb0a021c6494b83c504ca5b7c17084d101a9003e56380068003001c0208ac7001e01046758001239625244918911000e03ac5ff8013047e2fd2007c007008233ac00091cb1292248c48887ab001e33cc1468cf0801f33ac3d580fd000e0104000800f2396254c460894f1022252444f89111296026404d8cef26ae0a2c099409b99d6472c00380410f56251c84a894f1022593cb18937106f216b42298126813331e463e8725078a0cb2020c0010291004e1168bf4800333ac07580010026026c0098a2f000e02cc009800119e2092c675401399d60264125800701fa33ac04c80a11416004c5c389e50165004e67580990142282c8e58947212a254c003801305260a3c198804116ee266400e8ba1078a03cc4578453020103ce33187c3078a1e9c2e382d52396252448887ab03ce1c8439887331f9e1afc36984eb002e12fc8e4845329d6203c1c380f28203020422540f3a396251c88687ab0fce4c4c10982d7063617f40b985f68083026467580a12396254c460894f1022252444f8911008204cc00340a199d6472c4a3909501d603f45e880a101e62f0c8af896d0e42059a079c0a101d626ac0598006814303f40758bd119d6472c4a988c1129e20443d58b6907061c74b15867917ee114c8e48bc2813300045148ceb000e472c4a38953212a02640598100813333ac8e589531182253c40880fd18f22e7c1c195f312ee58ec38e90870cf2114c22d845d0fce1c843988ced020e30dcaba8fcf0cc6066c3e182d5078a0bec7c186bf1c3a4262020c28b19d6) (ReplayFast.packedGroup 6 0x14e02981cd001e333202ad3d50001014e0218041015e004426880270f8e014cadc86cd00a9014e05780110cce1344272802700a502be0e6800f19ee010c008899d002e13c405780170bfa4182057c0430082004427284d12396253c46e84bd002e17f483e85ad0f8e07344ce84f120c61b9c38b92112b3a149408180790f5e003c055805d12160f9caea85870b9e4f548e1862303ae109401c864b0506155c13592a50d2e48941af83010586109c8b08b41042e25c2055c05d008601043e180ab016202bc054863e816307348e58947212a003c6678cd901623e82057c0af01561de405980af00ba010c020807f0022134477f90230082005c20282ff0386418428b9070816702ac0e6800f016302a4aea40af80ba010c020807f0022134477f8043039a005c00780af20c613c466640af808601043e181cd001e33da055c05d0086010403f87c3039a003c3e3809d8dce1d4c83d806980d2030202ec01109a207340218041001e01743ce879b1dfe158404e8aff01461d7c88f800f039a575431f80430ac20104075803b20ee0ba4057409d8f36010c02087c30f3a1f1c0e680a309a21394a4794830d6901760218041013a1e9400884e50f42028c2e989d5059a173c26880ab0ebe0174057c043039a003c2b080170c7e575483b902320c23ec417a82fb05fe3ddc7f48db906a24a7c28b8e430ae641c2055c09d00860734007856100821e9400884e50f42028c2e989d5059a13442e78711015605f4aea958f102d02ae04e8043039a003c2b085cf0f8e1b9c31f95d520ed02760218041004e0a14b5a8b1a8023004402180410bb6173c2e8800101560274bab80b12bae422c1669471015e0f5a058c1cd001e472c4a390950e221c5c67c8ccd0b8633ea04ec01109025b3402187c70bb6010401387e5013a02ec84582cd0ff21de43be83050606109ca32409d8086176c3f296cd0ba2173c020857d2a6a165c05885c1013902c601387c70ff102ae38f80bf2c4252c41ee839f151500f616a871102f900d62e780008023009c14591cb1292227c07580110079009e01a8027158e061c020957307ad009e01a80eb0086010495184210546009c23293892aee07ac13f8295081e0a7c19d818529f6540c4e69346806b568401a80ab001e009c0098cf88157003c05c91cb004e2acc1e28949128e248c84a8cf9271a03ea04fc1050155011633180a301ba03b41908244803b1cfc00b401981524f4a007c24b001e4a8c00c801d23962524488871f26ae0a2c0588045069648fc05e83192116176c38f834b017a48fc25e84d10ce63474325809f19fd0116058801d04964d5c145800f254600648e589531182252444f891106f22bf402284bd09a213943398d1d0c961e541ea80b3013e2d6409a81f308fa3252059c3c525464e2422784492eea114caa484792c223252022c71f0fca0f1495187c7016602f405b833d089e5dd406295490aee178402282a4816715f4aa3857e8163092c8e589491246193c007801d26ae0a2c4889443097a16bc38f87e5078a4a8c00c87c7016202cc2be80bd018a0c64af040cd8ef21b9a062c3c52712574cbba87970ff102ce38f85470ad656c498040b1801e1c7c2bb857f0a8e02f405b9301008a0c34152844f2eea033a04dd0e900e6109c42885db05d6365a039d1a70e3e5194a9a4019803a0adc12591cb1292244400780d300e64a8c1e280b102a234a400c83db017a53041569460811300e4357908b047212ea039caf7001d017628390cb257501662ac874704e9011638f964d0be6155c068401d81d600f412580eb2b420634600400f808a01cc939804500e62acc02280732396252400e800f124621d406c966e803b003c022801d01a62ee200ec05900ba011400780732396252448884750cde1a2c9c1809b003901de311800080bb003c022807315662e9a02cc0d30089013689a8000801f011403991cb12923d3c026805901d6009c0074059a39625247a78164809b472c4a48f4f02ca011407580732396253c40887650ec604244a48f4f1246244423a802717fe5bf411640458cde016415d805d008a013403b8a6e809b19bc125805d008a03ac02693570516079458d407781d60aba02ec2bb17520f5c15d808914dd016602e81cb00ee0aec06280b30b9e48bc57480a90aa609a402c88b0818b5014537407780ba02cc021805d039619bc3e3940501522ba4213807f291d01760af940904960f5c0f883c50c7e08d402e870d2a4e0b9423787972bae54bc05780330cd6399403b8559016a2ada05cc043008100d602180348107448c4a0402396360c6414d8348802703140098043002e1c7c3f287f927121194186802311ee0002011ccfd199a57641ab40138046020c89680eb00264f4a041c023225a1f0495185cf01721acc64f8263019a1c9404140cd8b9e4e5c06681990756377a041c4291e6d008e3e092a3078a1c943a980830b9e470c1e4802301aa4c5425c94530aae09f42f98b071bbd03563e085cf078a470c38f875300862d7c075801725463874b508a752c4612bc3368281085200ec20a82db03621772041d5d50c7e020a062ccfb2546240c18c96bc815b1ff429e80168143083418a4099841e0834698405b8c5a011e53285c914c229945348a6b07661ef4b77404381d6011c021935102d201c489985d1227a)))) (q (q (ReplayFast.packedGroup 6 0x284077957708ea0f5c03481d90002079c24482592592123c22581890f461c0c3a785a905b2009c74e8fd71ff23be4393812906a62172050c02311b1026e01183d700d2015404d8dd5040a02d40118055049e2b14afe405580621c2c15383d68003015405280d701c2038c072975b000101563f2802307ae01a402a80a10002029c2d4841c80d334ec227844d0f465cd202ac02307ae02240ec8069040a080c6ea96ab2bfa00e42278055010e04b40a7897f0466029c020810b0e0250541ff877680d3008c1eb80690137095458c40898112026c0534069ad6a026401a80a703b22cbc04d952e804701a4011400181320002034d09f0fe601a2011c0430e3e4ffc01140d19b7a24fc6a740cf9e8a3d0405d8d5c819b388c7e9832f1ec103165268a810b8903062cd92d480ef00d403b402b814600aa00bc50f002d02fe28a8016817b144c00b40bb8a2e005a05cc519002d02de28e80168167147c00b40b18a22005a057c521002d02ae2ff8016815313c400b40018c4e0002053c6290001028e2af80008143158c000409d83c2000204dc565000102660ee80008113175400040878bae0002040c485277d01fe3e081bc80a7021c931403d814626c2012c90d066d004e8d68b22802300449a780248023009400780a9007a03ac0d680810022004c020962d0e4a193c3399435121e245c2a38053212a229c98a83d50c621e443f44013804a44d401280eb0102004400780a9007a50140a0815302c6022400c871f00fe1f942f982770ff2114c222938902f61edc0094089804a03ac0408011035a003c1489407122e229cabe40818b9e50141d1933304d216cc3ba82ae80ff1c7c021855b2e8a134498a80b72172593203dc53b14f6005a03ac23d002d01a603a80eb00d101d60549297004901ce1e6899480d301a4054802480d3073438c8501017e02a431f802b2dbe2b9c14b86a480bb415c000400f801e33f2029c00f023d01060078ad4807b003c6844027801e555a012c00f26b900660078bac8027003c62340119a0e003e0098025100a003c00880190025009600781cd051600448e58949036e227c013800f00261d7c1ec807a8027073405c91cb129e20440218027001e004c0088025164e2bd45ab83832c821eac38e80750e4200f45a94025808202e48e5894f12160f140218017004e003c3168001010201cc0298c91191e01fc63680a7004a59a42298c8d0c6201a2029c041010250142e780530172472c4a88813129e242c1e28043002e003c02e8d0f00fe336c3088d0d0f860b548ec956319522b6c0a3824113ce05c40d44073808202e4007862d000202041e28013176601cc5d84081a80a02e41e28043002203ac13482af03ca054c0b1808880e702e48e5862d0002251c84a894f1216010c00b8013001e2e643d780252cd24dc45d7863108a601a60408ed480bb50148e589531182253c4088383210e57cc4bb96410b5a114c12085b301720f14007964f00d2562c56c4053a396253c4088027001e004c00880eb136a2c245ea8b6d18020e0c843862d2c9e16b400085b317fd01068e58953118225244468027001e004c00880eb051601045848bd516da30041c189dd12ed0106020828b2396252444f800107a61e4431680b92396253c4088949111a0f14013800f002600445938af516ae58ac83f871d08a60c345a9808108a1010614580b92396252444f83d9028203ac0098b73078a010c00787c70b9e5014ae58269047201fc04e40138086004c1558041002e003ca988011004e327c1318f3105ea3d22020c0b900260a6c9518cc08027427c05c804105aa5d7400984e509a2567400883dd163e010c00b871f004e03ac007805300ba54c4039809b0bb205bc95b812f2e2e114c96780a1069615cc04c40a1804e003c1bc82fb1aea0924552409985aa5c5c34583050d3a377c3a582ef11ea0e542c080990629026e05c975d0026139402082d5085e1772039c8330cd2177202ec0530172010416a975d00261394268959d00220c9c0c9842719821994acb8301161a476457494fb28ee01fc2ec8e8280a702e402082d50f861a2cbae801309ca1344ace801107ba010c04981b9084e3304332855d2b2e00145868ae92b7253ec95c81b500fe0bf477b85811e623d8c0508fd48083004c27283dd2eba2c7c05c80430e3e1f1c5af80410126109c6608b0d059a01fc428948f0ef21db4188404180861c7c05c8b5f002e0c9c3e38053084e0104066867c80a7010c38f801116be139400b8327004e003c3e3953100a61b9c3bc8c9f04c60e52029c0170022009c075823d204a36ec2b982631c8a194c0a192b70491010605c8043002e064c21386710ae611a2009c3dd2eba2c7c05c8013161a010402180170f8e176c2f18cc10f3a1e9484596dd03f6106437340418172004c586975d00861c7c16a8663158a176c66095b91d0a20cc05e82fb0695004e009975d0e3e176c9b585e3072655ba009c71f0f8e2c7c021801101722d7c00986e700fe005c075936b0bc6026c0744013802202e4021807f002e03ac9b586dd10a201ca008c05d015e02c40e6800f00ba010c0208a39174a004c05f871f0086010400884e509a2567402980ab073e18fcb108297064a076c9ce40b1839a003c02e801109a2139452880b1176254bc14d8afc81630174057c32707ad) (q (ReplayFast.packedGroup 6 0x1c40fc415780e22122064c0710191054e03896ae829f01c44be414d80e20bb2032c0650001052e03881b2829301c40b6414780e20b420a2c07102b1050e0388a7c828301c4540413f80e2057209eca53000104ee0388b4c827301c464f413580e218e2099c071216904b603883ec8257530c000412980e249ea093c0712851049651a8000806301c4018412180e2293208fc07127bd04167d48000820701c49b64101a88a000207fd113000103f685f800081f71f8400040f98fb2000207ac7d7000103ce3ea800081e31f4c00040ed8fa20002074c7c10001039e3df800081c71fcc00040e180e2321206cc07118d9035e03883ae81ab01c413140d380e22a92066c071154d030e3ef800081631f74000409f80e23222048c07114ad01a621e800080cf1ad4130405380e24b62027c001018601c40008d1701221b9488b920f27f603c406f80ef0eaa014c16483ae809701c40d78c891906304464291870f6e1cac1d9864d0bca4852001c00101a6000a006c7e31625000e0009475014a406c06a900b017202c46c1901f1ffe0bf47e9804f05d60bdc2b780051ec24054001800d10aa035c7fa837506da40847df86a70d222472006d00b203602e46c180d5203e0bac17b8f6101623ffc2b79015000603b4251800504da00b417e8fd307ce00347978191020a001474c896b041e0dd41949020801b0014136806f036a06ec74c896b1cb6048c1ba804b03c6408443b8066800701c480d80b91b06035406c83e7000606d4034896a800701c406c83e70b16406c80f80b91b0602c417e8fd3000a0d4406a800d1e5e04140018e9912d617b46a1847304563bd2001c071020a162c136835100de00340d88e2d1cb63fd40258307019a0844001809f13e621bcb90806707ea051414c40d9a036407c05c8d8305fa3f4c002835101aa215443d887921aa036479781050302225c74c82130362407412e804c81b300340da81bb1d32396c2f6817e81af128c1a880cd020a3cbc0da81bb1d32039c72d40cda2c221e42c58897061e084474c81b51e5d013e000901b203e02e46c186e1203e0bf470c8e231fa601bc06a82f71ec20334175800506a209b433d96f91432019c02790210ea61ba406b836f06ea3efc7fa827308ae220206bc07107ce00141a8875b26ca2a0480e8ff512d6087c0da883508ee3cba06ac001203602d405e900b017202c46c1901f1ffe519454f82fd1c46294c17582f7138e3f4c0028f610ada408205ec0a5016b51d4000400d817a035405a800d032d02d605a8f2f017a360c9728e5b034a406a05ac0bd016a360a06ac0d3000102f600080eb017a3cbc0c9901b033a068c74c8e5b2d724bb4070806481a71b9480f40bd80e200040c99429044a089c80e8a5328ea0e5caca40b5834e406a041c0ef01be03c42cd8082804f4b6c01340a5933a34e2050c4290001026e372800081331b6c0004089a152045c545407180e20002043c1af188a091c67d4083a32201da03fd6dd0bc101e6a94800080d30894239406380c601a46c780b3206d01a605880bd1b21018e8188d8d017240ba02fcd7d1fee02e40598ff3133a3fc202dc00100b601c402f8b3d14ce2c944c680eb00ca06bc58a83b308b2020a02fc00100e205b402f800100e203ac0d78aa30276073464f405f80b60004038824113d631b407581af00ca051c60897b302f23a4c7258e9b05f2017a02dc00100e203ac02d816d07060ccc6368aa313d606bc032814718225ecc88c8179114a392c40981ab00f2017e0f681f51a9a00fc6f3405b800201c4131805b1e6210a402f838318da018c5878179152e39fa031c00101d63cc42148071182237040d7405f800201c41318af3000203ac7988429172e06bc6e08b7880b700040388a7307062a8a02cc2710162521a02ac6d1000101463708000808b417483880b91b69010602d8a84804f432c03b400b801600d4866402381da448200dc089014e021c01c401981723cf200acd5b1ab202fc6ab4011a19601ac2bb400fa9860044368800e80231f8c848400fa9861a0416f807f00c61f0400787a10f460144299400f8856530c34082df00fe003c008806301d61f0439b8231135a1f24b9994d88023003c075801529860b7c03f829b1d963d6471c81390af5003e031800f09a24ffcace400fa9860b7c03f842b0f821e9c257921b082a400c1178ecb157d00060008010801b3a6480d819f033a360c86c8f2e801700cc1e590f104f25dd473a4007815e3602000c1cd0086001c91884810ff2000401183d704ba002c5af805909020004013825d0086001c91887f9004601541eb800d004200cc33581d9064600f40ea82192ba6074c35480b504ae2cd2006c0230902015458d400b800e48c424087f9004601541eb805f2d45001e2408001000e009c021825d004601541e783d7001e002c0068b3502b656dc4d686b5016a260a006c02307ae061cad0848100020974013800d00864e440ea805505ea0bdc37383170036011412d80b504ae122c020400f8902000400c8007004e003cad0800d0086075412e802300aa0a441eb8f790dce0c5c00d8045016a095c3568f768033008c00c400181320002006d57700460f5c0ec809b00d2080c6ea80a100460f5c00d80550f8a055c35780392d6212b400640a1804601543d195fd09a20032034c0230fca) (ReplayFast.packedGroup 6 0x334a004c13d013d001e00385ad001e00dc09e80090136013c061879d003e00ac00989d31511004e566801315a500ae00f8009000e16b4027800f016a00ac03e92a902ae3caa015c009000e16b4027809b001e02d45448ace803f001c05a814b003e114c004809b01861e7c00380b5027a1124842802b0a5649a418494c9012100ae00380b5210a026c07d87e30b5a00dc09e80eb2ac2150c047802b291a1d4c1b7814d135a035c181402ba10a25bca46401f8012026c9af80c28013001c0078037016a04f40758009097a2674015801f017e02bc8088d8105fa0bac7e8800500da008413880c9201e084c019814124b2404a019c761010e0ae2010c04b01b1007e00780b5001226740158107000e16b409e900d00de161401e902505fa015c17b82eb1faa3d8c188800504da271c0498193005a007c92c917d1fee521c7e0821122ad007e07785a9028206448118ff71d3617c41cc4009800e02d40049001002e4034284938f0b4e0504b0d4009800e02d407b80bf1ffa14240a08020800f02d4074801f000e002407b80bf1ffa0f146d94009800e02d400f9001002e00ca003c12b016a007c00382eb000a01b4074804115da021417b82fd027a04043f183e70b5a003c004802b020e00ec2c280bf1faa3d8c188835110aa1d4c43c96f9054e1abc0e88e25042615bc12190228077041c03683e71fa23d7c1a8885510f25be470f856f2012160c0e88213041e403c74b825d03620132003c03b007a0024003900c8083007c05a80eb00ca0394162805c807700ec07b80af1afd00ee80080b71b09008605f8ffd0b4e16947dc400f8076003c020809b004204043f1811f026a447c4958067000600f417581291b2d019e3d080e50b3a165c38182e102d60b342e985d116160f5a01ec0bf01763612010c00f1536008401e811f02be04d201ec1c5023d008600781410082026c07290d904a6008409a403b80ce010404d803b007a02bc07b80b5014a003c2c080df1ffa360454f90d905fa0bac0c981b51cb217747e880051b2e3a5c091810906a205040fe821b1fe5019e020809b007600f405780b5014a003c1f3814115363a5c6c082eb296d00f6020809b016a0294007813d000649342cb8083201e183c804403b8082026c05a8033814a4032007c041013604f4a7c803b0326010404d80b5000601740da81bb05fa0bdc175800f1faa397408485091d36000c05a813d0622403492c917d0b0a3fdc39691d51f81003e0018041013602d402e803b0376003c3f1950b0161003e020809b017e02d402e82eb000a00ec0dd81b5032604f4007925922fa019c0198fbb1d2e4b2c72c400f8082026c05f80b500ba0bac00282f705fa00ec0dd81b5010a044c0c9800f014a00cc1ae803c80cf026c05e403d80663a5c8098e591fa20fbc10d85890079003ea1d800f00e60d143e483d680bb01746c280b701764004930900c80bb03dc05780bf1afe49846c0403b8082026c01b80eb01aa00c401d805d00a70484029405d806201160108b1a808304ac07d87e301861e7c02080450f3a02d4225844904424214a649701024d012609580b505ba52340a5404582420504a1d8081028a2cec0ac404181861e6c07d87e3025601140208121028250ecab6800e80830104061879f025600dc05a813d0892112c8429391044201241818091012d01264b38736808b0104061879b0f3a03ec3f1812b016a04f40a183732e020c22020c11f016a054c095813d0266030c3cf87550226014c9db844a807b04241954037813203ec3f18339018500ce7f980bf1fed00be06e80df0016045c08a800101c603fc028878c80573cc405f8f2c804300dc017802100cd000600580eb00020134020800101be036c323805c8003000438f87e3001600cc17f802b016100ce000871f0fc603e4015c0e901d9000606f800b022e00dc085857b0342000417982e71591000606f80370016045c085857b03420004019802b04120542019c021005e00cc35780df01ba03f43ad803c805700ac2ec8021005e00cc06f80370016045c085857b03421abc06e95fd0646044434d808c8083022c1d3402b81be002c08b80370a06042c03d85db0f3a0bfca7680b08017002c388810d00160c8c010802f00661abc02280dd0119002e087802b008a0084075800101b600cc0058071032209840b78049009a0c7c25e804080570484005c02b006e008401795fd0002036c01980e901420b34b4383010382057c005410d80a20432088c033005e008435783230e09043e04c810c8057037c01b810f021a03ac06d80dd005e04443bd87710c8e2d6c09b81a10055044608e80df006e0114282810d01b600bc17d978b0006050c17880af017e3602086c045006e007406f80db00ea047408885690ae2191c03b8297025603b601b8021005e57f406d80dd0066040c09f889d1ce901c60349494802b005405780bb1e7d011606f80370a0601c2014c0450052369c05f8db8805302bc05d90608003046c089803701be140c056807100ea014408c810d02b603d40768029059a123400083008053044c08c8121005242141c8415b806e037c281810102b648c408080dd01aa01a4058879f027d056e03881130232421413c830100d248c406a407181ce0154a8e40199ab200647a1400f80e2534a000c00f0001031603880c482b3))) (q (ReplayFast.packedGroup 5 0x29400c80132f66014402280eb01aa0c7c00282511cea5294a268028800b03ac00c80132f66011406a831f150a178c25e804d00aa029404c8001213e37f40238d1b0ed202e40aa40018086038c3f18019000a519400680890001003600c800528ca0032000c0050032519416280130082038c03d8a9f00ae0484000908b0fc62b142bd8d252c110016025801300325ecc00f80eb0fc62b1400884e5000a0ddc01392851626050400e831f007e582200ed44d028e41046c980af207d0016025801109ca12f407187e327fe2b1400e80050032007c020803b019e547458d80392f22002409c812d026250543da864b0cc619cc012813a8023038c3f180110159012e009801d008200ec07187e3294a01ac9ff951d1636012c2ed87a52a92040a025c0e30fc64ffc56294a52d4201ac02084e50ad200e4bc88077025e001a00ec01300325ecc00f804101c6029403a80c5158a00742b485730492051c065400385ce000a024c1bf0005011617f8002808303d4001403d81e6000a01dc0f1000500de17d800280670be4001402f85ea000a016c2f3000500ae7bb8ebf1fd2410472193a91f61001e18980d10172001a010c2e90005007e00180a10032014c06a814f008900660348002802b005400c40138142000a007cd531e2602cc787400981b22bbc55d4007a0b2419c30a8f02800b1f8c03c40038086001c00180b5027a03ac00281010fc652949ff8e532d420194004800f0152403c66086330025003e007813d19a5004e01780830b89003e002813d0202001c3f193ff01d60194074800919820b341e3841108a645ca004c0b5199e001409e8101000e000c3f193ff01d60194a5296a1198200bc2e2859d010618cc08882232055001600280b501c2001c001813d294a001406c80b51ca6002401b80eb01521cac009800f022e17142ce802120c9004e09e80070056000a007c00501b20024003800f006e02d4a4a8777019a034c054864d0e56168c3b14005827a001400380c5000500160038003003e02d4729800f002609c4a438059001200dc075802d000a0bac7ec402d8bda17a405481af2952052c13d4005999e001434883f5199900aea529206803f001c001800f027a007ca528070803f004c00497b3001e521c0038003016a394c13880b900b200dc3bb801f0bda3a3c699401f999e45ec55e4013800e000c08e813d00260bf417180fb024a1f8c8cd878b0b2e007c09e80070006529405a8e53005a0644024401fa15226f2009c00f000e000c09e94a5292a3c943bb80b5028e017a004c007000604f4a5280c5001202d40529207188a001c001813d294a5a8422c813d042a) (q (ReplayFast.packedGroup 4 0x1400080030012055c3dc80a91ee638ec7f2832f0292060c1a194df02760c340968723018d000e0038043005a51940078509003e00140008f451e823ca478a8e01002e3cec54f800301ba3c7c3c6856d0eb63d2a007c043000e003406f8019153e01fa003c01901d6003c0068001194e177412e800724625492003c043014a010c007800d000a176c03a8569000d003e021800f00ee0034758800500e9003e002800f010601d400282ca801f003c04e8646801f00043f2800d014e008c96b844d0df6427c885400d800a00040824005813600c402a80a500a201140758019000a002c006800f025e549473a8061294a02b2007c0190016035402a80a500a20264009804501d6000484f8011001e15a400a8009025a006c02d400f8002427c04c800d0032002c02a80a500265ecc0178021006e014402280ad0ad60314007401b815609340d78a73159a5974567400f815a52940608063001e18cc01580ab028d003e06a80eb01b200240078459012a2f02008c001213e001400c80eb00160e9c00887a50ba61764556887d2ad5004601e805501d6001400c800b0002329c04c922b1c91003607580050032002c1d38055013200f401a8ca71c925494051801a801700049184005808a178c2ee8005001605aa002c001246217742e9804d00aa) (ReplayFast.packedGroup 1 0x4002800301ce03e2001c00d000e000c02485dc8007010c00380090066000a004c00d0565000e0038043005a519400785090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39187 : (runProg 6 (evenMask 217) (s39187,get4 s39187 0) p39187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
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
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h63 h64 h84 h93 h94 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,(R (R Z7744 u28 28) u108 108),(R u1 Z3 1)⟩,⟨Z689,(R (R Z4486 u48 48) u112 112),Z689,Z689⟩,⟨Z1375,(R (R Z5400 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2252,(R Z6944 u52 52),Z2252,Z2252⟩⟩,⟨⟨(R Z165 u20 20),Z3517,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u65 Z851 65),(R Z4790 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1638,Z5630,Z1638,Z1638⟩,⟨Z2602,(R Z7200 u52 52),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z340 7),Z3735,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1017 84),Z4940,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1794,(R (R Z5844 u48 48) u112 112),Z1794,Z1794⟩,⟨Z2764,Z7380,Z2764,Z2764⟩⟩,⟨⟨Z518,Z4055,Z518,Z518⟩,⟨Z1196,Z5219,Z1196,Z1196⟩,⟨Z1977,(R Z6841 u28 28),Z1977,Z1977⟩,⟨Z2924,Z7581,Z2924,Z2924⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3357,(R Z7762 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z733 71),(R (R Z4622 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1425 84),Z5448,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2339,(R Z6995 u28 28),Z2339,Z2339⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3566,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z895,Z4830,Z895,Z895⟩,⟨(R u1 Z1668 1),(R (R Z5680 u48 48) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2645,Z7258,Z2645,Z2645⟩⟩,⟨⟨Z387,Z3801,Z387,Z387⟩,⟨(R u93 Z1064 93),Z4979,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1836,(R Z6727 u108 108),Z1836,Z1836⟩,⟨Z2825,Z7427,Z2825,Z2825⟩⟩,⟨⟨Z557,(R (R Z4227 u48 48) u112 112),Z557,Z557⟩,⟨Z1222,Z5287,Z1222,Z1222⟩,⟨(R u71 Z2018 71),Z6863,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7612,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R Z7791 u108 108),(R u1 Z38 1)⟩,⟨Z770,(R (R Z4659 u48 48) u112 112),Z770,Z770⟩,⟨(R u93 Z1484 93),(R (R Z5489 u48 48) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7027 u108 108),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z294,Z3619,Z294,Z294⟩,⟨Z935,(R Z4872 u107 107),Z935,Z935⟩,⟨Z1728,Z5702,Z1728,Z1728⟩,⟨Z2693,(R (R Z7288 u52 52) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,⟨Z1114,(R Z5024 u107 107),Z1114,Z1114⟩,⟨(R Z1868 u108 108),(R Z6762 u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2843 63),(R Z7472 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z594 u108 108),Z4323,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 Z1270 121),(R Z5318 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u102 Z2072 102),Z6884,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3048 121),(R (R Z7648 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R Z7827 u108 108),(R u65 Z70 65)⟩,⟨(R Z806 u112 112),Z4736,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u63 Z1572 63),Z5592,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2542 121),(R Z7154 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3663,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1001 84),Z4896,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1754,(R Z5812 u107 107),Z1754,Z1754⟩,⟨(R u84 Z2710 84),Z7329,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z480,Z3883,Z480,Z480⟩,⟨(R u7 Z1149 7),Z5052,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1908,Z6801,Z1908,Z1908⟩,⟨Z2888,(R Z7526 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u93 Z641 93),(R Z4435 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1338 u122 122),Z5357,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6900,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7713,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R Z7748 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4497,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1384,Z5409,Z1384,Z1384⟩,⟨(R (R Z2268 u42 42) u48 48),Z6964,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩⟩,⟨⟨(R u84 Z183 84),Z3524,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z859,Z4794,Z859,Z859⟩,⟨Z1642,(R (R Z5635 u48 48) u112 112),Z1642,Z1642⟩,⟨(R Z2612 u122 122),Z7220,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z3756,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1021 84),Z4946,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1816 u107 107),(R (R Z5850 u48 48) u112 112),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2770 u125 125),(R Z7392 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z540,(R (R Z4094 u48 48) u112 112),Z540,Z540⟩,⟨(R Z1203 u20 20),(R (R Z5240 u48 48) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1987 7),(R (R Z6846 u28 28) u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2928,(R Z7590 u28 28),Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3375,(R (R Z7766 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u71 Z742 71),Z4628,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1429 84),Z5452,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6999 u28 28) u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z268,Z3572,Z268,Z268⟩,⟨(R u84 Z902 84),Z4834,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1689 65),Z5684,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z7265,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z398 1),Z3808,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1077,Z4986,Z1077,Z1077⟩,⟨Z1847,(R Z6738 u28 28),Z1847,Z1847⟩,⟨Z2829,(R Z7442 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R Z569 u28 28),Z4263,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1226 84),(R (R Z5294 u48 48) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2023 71),(R Z6867 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7616 u52 52),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,(R Z7799 u108 108),(R u1 Z42 1)⟩,⟨(R Z780 u48 48),(R (R Z4666 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5494,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7043 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3633,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z943,Z4879,Z943,Z943⟩,⟨(R Z1736 u42 42),(R Z5791 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2697,Z7294,Z2697,Z2697⟩⟩,⟨⟨Z454,Z3859,Z454,Z454⟩,⟨(R Z1127 u94 94),(R (R Z5036 u48 48) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1883,Z6772,Z1883,Z1883⟩,⟨Z2855,(R (R Z7484 u52 52) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4342 u48 48) u112 112),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u121 Z1277 121),Z5322,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6888,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7668,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3471,Z7831,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z810 u112 112),Z4745,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u93 Z1582 93),Z5596,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2550 121),(R (R Z7168 u52 52) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3689,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1005 84),Z4922,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u106 Z1758 106),(R (R Z5820 u48 48) u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2719,(R Z7343 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u106 Z484 106),Z3915,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u71 Z1165 71),Z5200,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1951 102),Z6810,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7530 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z653,(R (R Z4443 u48 48) u112 112),Z653,Z653⟩,⟨Z1352,(R Z5382 u107 107),Z1352,Z1352⟩,⟨Z2194,Z6919,Z2194,Z2194⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7727 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3335,(R (R Z7752 u28 28) u52 52),(R u1 Z14 1)⟩,⟨(R u7 Z713 7),Z4507,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1389,(R (R Z5436 u48 48) u112 112),Z1389,Z1389⟩,⟨(R u46 Z2300 46),Z6976,(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨(R u84 Z187 84),Z3531,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z882,(R Z4804 u107 107),Z882,Z882⟩,⟨Z1652,Z5640,Z1652,Z1652⟩,⟨Z2632,Z7241,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z364 71),Z3776,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1046,Z4954,Z1046,Z1046⟩,⟨Z1820,Z5863,Z1820,Z1820⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7404,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4107,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1210,Z5254,Z1210,Z1210⟩,⟨(R u7 Z1995 7),(R Z6852 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z7594 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R Z7772 u108 108),(R u65 Z30 65)⟩,⟨(R u71 Z749 71),Z4643,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1433,(R Z5477 u107 107),Z1433,Z1433⟩,⟨Z2401,(R Z7007 u52 52),Z2401,Z2401⟩⟩,⟨⟨(R u102 Z286 102),Z3609,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z906 84),(R (R Z4842 u48 48) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1698 65),(R (R Z5690 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z7273,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z421 65),Z3826,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4993 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1854,Z6748,Z1854,Z1854⟩,⟨(R u63 Z2833 63),(R (R Z7449 u28 28) u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z574,(R (R Z4287 u48 48) u112 112),Z574,Z574⟩,⟨Z1235,Z5299,Z1235,Z1235⟩,⟨(R (R Z2052 u38 38) u48 48),Z6873,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3022 57),(R Z7627 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R Z7810 u52 52),(R u65 Z62 65)⟩,⟨(R Z784 u48 48),Z4680,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5500,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2515 57),Z7075,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3642,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z948 84),(R (R Z4885 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R (R Z5798 u48 48) u107 107) u112 112),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u84 Z2701 84),Z7301,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z469,Z3863,Z469,Z469⟩,⟨(R u7 Z1135 7),(R (R Z5040 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1895 u38 38),Z6778,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2864,Z7500,Z2864,Z2864⟩⟩,⟨⟨(R Z625 u29 29),Z4347,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1296,Z5344,Z1296,Z1296⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6892,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3102,(R Z7690 u28 28),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R Z7843 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z819 1),Z4776,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u93 Z1591 93),(R Z5620 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2570,Z7181,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z332 71),Z3694,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1009 84),Z4929,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1773,Z5825,Z1773,Z1773⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7355 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z493,Z3974,Z493,Z493⟩,⟨(R u71 Z1172 71),Z5209,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1962 102),(R Z6816 u52 52),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2911,(R Z7548 u108 108),Z2911,Z2911⟩⟩,⟨⟨Z663,Z4449,Z663,Z663⟩,⟨Z1361,(R Z5387 u107 107),Z1361,Z1361⟩,⟨Z2207,Z6925,Z2207,Z2207⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7733 u28 28),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z7758 u28 28),(R u1 Z18 1)⟩,⟨(R u7 Z720 7),(R Z4602 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1393,Z5440,Z1393,Z1393⟩,⟨(R Z2321 u61 61),(R Z6982 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3547,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z888 u20 20),Z4809,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1658 u94 94),(R (R (R Z5673 u48 48) u107 107) u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2638 u52 52),(R Z7252 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3784,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1054 93),Z4961,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1827,Z6713,Z1827,Z1827⟩,⟨(R u126 Z2813 126),Z7416,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z550,Z4221,Z550,Z550⟩,⟨Z1217,(R Z5279 u107 107),Z1217,Z1217⟩,⟨(R u71 Z2010 71),Z6858,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7603 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,Z7779,(R u65 Z34 65)⟩,⟨Z759,(R (R Z4652 u48 48) u112 112),Z759,Z759⟩,⟨(R u84 Z1438 84),Z5484,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 Z2418 63),Z7019,(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨Z290,Z3614,Z290,Z290⟩,⟨Z910,Z4847,Z910,Z910⟩,⟨(R u65 Z1704 65),Z5695,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,(R Z7283 u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z428 65),Z3830,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4998,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1863,Z6755,Z1863,Z1863⟩,⟨Z2838,Z7454,Z2838,Z2838⟩⟩,⟨⟨Z580,Z4301,Z580,Z580⟩,⟨(R u57 Z1250 57),Z5307,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u102 Z2057 102),(R Z6878 u108 108),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3032 57),(R Z7639 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3445,(R Z7821 u52 52),(R u65 Z66 65)⟩,⟨Z796,Z4711,Z796,Z796⟩,⟨(R u63 Z1560 63),Z5506,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2525 57),(R Z7130 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3649,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z969,Z4890,Z969,Z969⟩,⟨(R u102 Z1750 102),(R Z5803 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2706,(R Z7322 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u106 Z476 106),Z3875,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u7 Z1143 7),Z5047,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1900 102),Z6788,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2875 u127 127),Z7515,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u93 Z631 93),Z4356,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5348,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u106 Z2171 106),Z6896,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7695 u28 28) u52 52),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨Z141,Z3501,(R Z7850 u108 108),Z141⟩,⟨(R u65 Z843 65),Z4782,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5626,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7192 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z3719,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1013 84),Z4934,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1788,(R (R Z5839 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2749,(R Z7359 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z503,(R (R Z4022 u48 48) u112 112),Z503,Z503⟩,⟨Z1182,(R (R Z5215 u48 48) u112 112),Z1182,Z1182⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6835 u108 108),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2916,(R Z7564 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R Z673 u30 30),Z4459,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1370,Z5394,Z1370,Z1370⟩,⟨Z2214,Z6931,Z2214,Z2214⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7738 u28 28),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R Z7745 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z4487 u48 48) u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1376,(R (R Z5401 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2262,Z6947,Z2262,Z2262⟩⟩,⟨⟨(R Z166 u20 20),Z3519,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u65 Z853 65),Z4791,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1639,(R (R Z5632 u48 48) u112 112),Z1639,Z1639⟩,⟨(R Z2607 u122 122),Z7208,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z3739,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1018 84),(R Z4943 u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1813 u107 107),(R (R Z5845 u48 48) u112 112),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2766 u125 125),(R Z7381 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,⟨Z1197,Z5220,Z1197,Z1197⟩,⟨(R u7 Z1981 7),(R Z6843 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2925,Z7585,Z2925,Z2925⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3359,(R (R Z7763 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R u71 Z736 71),(R (R Z4623 u48 48) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1426,Z5449,Z1426,Z1426⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6996 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3568,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z897,(R (R Z4831 u48 48) u112 112),Z897,Z897⟩,⟨(R u1 Z1672 1),Z5681,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R Z7261 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z389 1),Z3803,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1067 93),(R Z4982 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1839 u52 52),Z6731,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2826,(R Z7430 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z559,(R (R Z4228 u48 48) u112 112),Z559,Z559⟩,⟨Z1223,Z5289,Z1223,Z1223⟩,⟨(R u71 Z2019 71),Z6864,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7613,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,(R (R Z7792 u52 52) u108 108),(R u1 Z39 1)⟩,⟨Z772,(R (R Z4661 u48 48) u112 112),Z772,Z772⟩,⟨(R u93 Z1485 93),(R (R Z5490 u48 48) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7031 u108 108),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z3620,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z938 u20 20),(R (R Z4876 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5703,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2694,(R Z7289 u108 108),Z2694,Z2694⟩⟩,⟨⟨Z443,Z3839,Z443,Z443⟩,⟨(R Z1123 u94 94),(R Z5025 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1869 u108 108),Z6764,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2848,(R Z7479 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R Z595 u108 108),Z4324,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u121 Z1271 121),Z5319,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2075,Z6885,Z2075,Z2075⟩,⟨(R u121 Z3059 121),(R Z7649 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,(R (R Z7828 u52 52) u108 108),(R u65 Z71 65)⟩,⟨(R Z807 u112 112),Z4738,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R Z1574 u29 29),Z5593,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2544 121),(R Z7156 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3665,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1002 84),Z4898,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5817 u48 48) u112 112),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u84 Z2711 84),Z7332,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u106 Z481 106),Z3884,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u71 Z1158 71),Z5054,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1911,(R Z6802 u108 108),Z1911,Z1911⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7527 u28 28) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4439,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5358,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6905,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3201 126),(R Z7714 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R Z7749 u28 28),(R u1 Z9 1)⟩,⟨Z705,Z4498,Z705,Z705⟩,⟨Z1385,Z5431,Z1385,Z1385⟩,⟨Z2295,Z6965,Z2295,Z2295⟩⟩,⟨⟨(R u84 Z184 84),Z3527,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z864,Z4796,Z864,Z864⟩,⟨Z1649,(R (R Z5636 u48 48) u112 112),Z1649,Z1649⟩,⟨Z2613,(R Z7223 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z361 71),Z3757,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1022 84),Z4947,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1817 u107 107),Z5853,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2771 u125 125),(R (R Z7393 u52 52) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4095 u48 48) u112 112),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1205 u20 20),Z5250,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1990 7),(R Z6847 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2929,(R Z7591 u28 28),Z2929,Z2929⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3378,(R Z7767 u28 28),(R u65 Z27 65)⟩,⟨(R u71 Z745 71),Z4637,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1430,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1430,Z1430⟩,⟨(R Z2347 u125 125),(R Z7000 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z269 u38 38),Z3574,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z903 84),Z4835,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1692 65),(R (R Z5687 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R Z7268 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z402 1),Z3809,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1079,Z4987,Z1079,Z1079⟩,⟨Z1848,Z6741,Z1848,Z1848⟩,⟨(R u63 Z2830 63),(R Z7444 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z570 u28 28),Z4284,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1227 84),(R (R Z5295 u48 48) u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2024,Z6868,Z2024,Z2024⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7617,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,Z7800,(R u1 Z43 1)⟩,⟨(R Z781 u48 48),(R (R Z4667 u48 48) u112 112),(R Z781 u48 48),(R Z781 u48 48)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5495,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2507,(R Z7049 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z309 7),Z3635,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z944 84),Z4880,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5792 u107 107),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2698,Z7295,Z2698,Z2698⟩⟩,⟨⟨(R Z462 u42 42),Z3860,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1128 u94 94),(R (R Z5037 u48 48) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1888,Z6773,Z1888,Z1888⟩,⟨Z2857,(R Z7488 u52 52),Z2857,Z2857⟩⟩,⟨⟨Z599,(R (R Z4343 u48 48) u112 112),Z599,Z599⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5324,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2097 57),Z6889,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7671 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3472,(R Z7832 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z811,Z4746,Z811,Z811⟩,⟨Z1584,(R Z5617 u107 107),Z1584,Z1584⟩,⟨(R u121 Z2551 121),Z7175,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3690,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1006 84),Z4924,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1765,(R (R Z5821 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2731,Z7346,Z2731,Z2731⟩⟩,⟨⟨(R u106 Z485 106),Z3927,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u71 Z1167 71),(R (R Z5201 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1954 102),Z6811,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2905,Z7532,Z2905,Z2905⟩⟩,⟨⟨Z654,(R (R Z4444 u48 48) u112 112),Z654,Z654⟩,⟨Z1353,(R (R (R Z5383 u48 48) u107 107) u112 112),Z1353,Z1353⟩,⟨Z2196,Z6920,Z2196,Z2196⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7728 u52 52) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R Z7753 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z714 7),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1390,Z5437,Z1390,Z1390⟩,⟨Z2306,(R Z6978 u108 108),Z2306,Z2306⟩⟩,⟨⟨Z189,Z3534,Z189,Z189⟩,⟨Z884,(R (R Z4806 u48 48) u112 112),Z884,Z884⟩,⟨(R Z1653 u94 94),Z5641,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2634 u52 52),(R Z7244 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z365 71),Z3778,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1049 u29 29),(R Z4957 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1822,Z5864,Z1822,Z1822⟩,⟨(R u126 Z2807 126),(R Z7407 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z546,Z4115,Z546,Z546⟩,⟨Z1212,Z5256,Z1212,Z1212⟩,⟨(R u7 Z1996 7),Z6853,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,Z7776,(R u65 Z31 65)⟩,⟨(R u71 Z751 71),(R (R Z4649 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1434 84),(R Z5478 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u63 Z2413 63),Z7016,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z287,Z3610,Z287,Z287⟩,⟨Z907,Z4843,Z907,Z907⟩,⟨(R u65 Z1700 65),(R (R Z5691 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z7274 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z422 65),Z3827,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1099 u54 54),(R (R Z4995 u48 48) u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1856,Z6749,Z1856,Z1856⟩,⟨(R u63 Z2834 63),(R Z7450 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z575,(R (R Z4288 u48 48) u112 112),Z575,Z575⟩,⟨(R u57 Z1239 57),Z5300,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2053 u38 38),(R Z6874 u108 108),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7628 u52 52) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R (R Z7813 u52 52) u108 108),(R u65 Z63 65)⟩,⟨Z785,Z4681,Z785,Z785⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R Z7078 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z316 7),Z3644,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z950 84),(R (R Z4886 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1744 102),(R (R (R Z5799 u48 48) u107 107) u112 112),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u84 Z2702 84),(R Z7303 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u106 Z470 106),Z3864,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u7 Z1137 7),Z5042,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1897,Z6779,Z1897,Z1897⟩,⟨(R Z2872 u127 127),Z7505,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z626,Z4348,Z626,Z626⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5345 u48 48) u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6893,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3104,(R Z7692 u28 28),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R (R Z7844 u52 52) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),(R (R Z4777 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1604 u127 127),(R Z5621 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7182,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),Z3696,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1010 84),(R (R Z4930 u48 48) u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1779,Z5832,Z1779,Z1779⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7356 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z497,Z3990,Z497,Z497⟩,⟨(R u71 Z1174 71),Z5210,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1963 102),Z6817,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2912,(R Z7550 u52 52),Z2912,Z2912⟩⟩,⟨⟨(R u46 Z665 46),Z4453,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1363 u28 28),(R (R Z5390 u48 48) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2210,Z6926,Z2210,Z2210⟩,⟨(R u126 Z3301 126),(R Z7734 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R (R Z7759 u28 28) u108 108),(R u65 Z19 65)⟩,⟨(R u7 Z722 7),(R Z4611 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1421,(R Z5445 u107 107),Z1421,Z1421⟩,⟨Z2332,Z6985,Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3550,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z891 84),Z4810,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1659,(R Z5674 u107 107),Z1659,Z1659⟩,⟨Z2640,(R (R Z7253 u28 28) u108 108),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z369 71),Z3786,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1056,Z4962,Z1056,Z1056⟩,⟨Z1829,Z6715,Z1829,Z1829⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7418,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z551,Z4223,Z551,Z551⟩,⟨(R u84 Z1219 84),(R Z5281 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2012 71),(R Z6859 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z7605,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨Z35,Z3412,(R Z7780 u52 52),Z35⟩,⟨Z761,(R (R Z4654 u48 48) u112 112),Z761,Z761⟩,⟨Z1439,Z5485,Z1439,Z1439⟩,⟨(R u63 Z2420 63),(R Z7020 u52 52),(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3615,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z915,(R (R (R Z4869 u48 48) u107 107) u112 112),Z915,Z915⟩,⟨Z1706,Z5696,Z1706,Z1706⟩,⟨Z2663,Z7284,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z430 65),Z3832,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1103,Z4999,Z1103,Z1103⟩,⟨(R Z1865 u108 108),Z6757,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u63 Z2839 63),(R Z7466 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z583,Z4303,Z583,Z583⟩,⟨(R u57 Z1251 57),Z5308,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u102 Z2059 102),(R (R Z6879 u52 52) u108 108),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3033 57),(R Z7645 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3446,(R Z7823 u108 108),(R u65 Z67 65)⟩,⟨Z798,Z4715,Z798,Z798⟩,⟨(R u63 Z1562 63),(R Z5589 u107 107),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2535 121),(R Z7132 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3651,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z997 84),Z4891,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 Z1751 102),(R Z5804 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u84 Z2707 84),Z7324,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z477,Z3880,Z477,Z477⟩,⟨(R u7 Z1145 7),Z5048,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1902 102),(R Z6789 u108 108),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2876 u127 127),(R Z7518 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z632,Z4359,Z632,Z632⟩,⟨Z1328,Z5349,Z1328,Z1328⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z6897 u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R Z3119 u122 122),(R Z7696 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3503,(R (R Z7851 u52 52) u108 108),(R Z162 u20 20)⟩,⟨(R u65 Z845 65),Z4784,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5627,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7193,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3725,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1014 84),Z4935,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1789,(R (R Z5840 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2755,Z7370,Z2755,Z2755⟩⟩,⟨⟨Z514,(R (R Z4023 u48 48) u112 112),Z514,Z514⟩,⟨Z1184,Z5216,Z1184,Z1184⟩,⟨(R (R u102 Z1974 102) u110 110),Z6838,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2917,(R Z7568 u28 28),Z2917,Z2917⟩⟩,⟨⟨Z679,Z4463,Z679,Z679⟩,⟨Z1372,(R (R Z5397 u48 48) u112 112),Z1372,Z1372⟩,⟨Z2215,Z6934,Z2215,Z2215⟩,⟨Z3317,(R (R Z7739 u28 28) u52 52),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R (R Z7746 u28 28) u52 52),(R u1 Z5 1)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z4488 u48 48) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1377,Z5403,Z1377,Z1377⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6955 u108 108),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩⟩,⟨⟨(R u84 Z181 84),Z3521,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z854 65),(R (R Z4792 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,(R (R Z5633 u48 48) u112 112),Z1640,Z1640⟩,⟨(R Z2608 u122 122),(R Z7211 u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z3746,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1019 84),Z4944,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1814,(R (R Z5847 u48 48) u112 112),Z1814,Z1814⟩,⟨(R Z2767 u125 125),Z7382,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,⟨Z1198,Z5235,Z1198,Z1198⟩,⟨(R u7 Z1984 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2926,(R Z7588 u28 28),Z2926,Z2926⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3372,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u65 Z24 65)⟩,⟨(R u71 Z739 71),(R (R Z4624 u48 48) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1427,Z5450,Z1427,Z1427⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6997 u28 28) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3569,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z899,Z4832,Z899,Z899⟩,⟨(R u1 Z1677 1),Z5682,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2647,Z7262,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z392 1),Z3805,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1072,(R (R Z4984 u48 48) u112 112),Z1072,Z1072⟩,⟨(R Z1842 u52 52),Z6732,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u63 Z2827 63),Z7437,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z561,Z4239,Z561,Z561⟩,⟨Z1224,(R (R Z5292 u48 48) u112 112),Z1224,Z1224⟩,⟨(R u71 Z2021 71),(R Z6865 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z7614 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,(R Z7796 u52 52),(R u1 Z40 1)⟩,⟨Z775,(R (R Z4662 u48 48) u112 112),Z775,Z775⟩,⟨(R u93 Z1487 93),(R (R Z5491 u48 48) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z7032 u52 52) u108 108),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3627,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z940 u20 20),Z4877,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5705,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2695,Z7291,Z2695,Z2695⟩⟩,⟨⟨Z446,Z3854,Z446,Z446⟩,⟨(R Z1124 u94 94),(R (R Z5029 u48 48) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1870 u108 108),Z6766,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2852,(R Z7481 u52 52),Z2852,Z2852⟩⟩,⟨⟨(R Z596 u108 108),(R Z4335 u107 107),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5320 u48 48) u112 112),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2081 u112 112),Z6886,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7650 u28 28) u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3469,(R Z7829 u108 108),Z87⟩,⟨(R Z808 u112 112),(R Z4742 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u93 Z1580 93),Z5594,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2547 121),(R Z7163 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3666,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1003 84),Z4901,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5818 u48 48) u112 112),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u84 Z2712 84),(R Z7333 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u106 Z482 106),Z3886,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u71 Z1161 71),Z5193,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1914,Z6805,Z1914,Z1914⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7528 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z647,Z4440,Z647,Z647⟩,⟨(R (R Z1340 u94 94) u122 122),Z5360,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2190,Z6910,Z2190,Z2190⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R Z7716 u52 52),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3331,(R (R Z7750 u28 28) u108 108),(R u1 Z12 1)⟩,⟨(R u7 Z707 7),Z4501,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1386,(R Z5434 u107 107),Z1386,Z1386⟩,⟨(R u46 Z2296 46),(R Z6972 u28 28),(R u46 Z2296 46),(R u46 Z2296 46)⟩⟩,⟨⟨Z185,Z3528,Z185,Z185⟩,⟨Z869,Z4800,Z869,Z869⟩,⟨Z1650,Z5638,Z1650,Z1650⟩,⟨Z2626,Z7224,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1023,Z4949,Z1023,Z1023⟩,⟨Z1818,Z5854,Z1818,Z1818⟩,⟨(R u126 Z2800 126),Z7396,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4096 u48 48) u112 112),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1207 u20 20),(R (R Z5251 u48 48) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1992 7),Z6848,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2930,(R Z7592 u28 28),Z2930,Z2930⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,(R (R Z7768 u28 28) u52 52),(R u65 Z28 65)⟩,⟨(R u71 Z746 71),Z4639,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1431 84),(R Z5475 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7002,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R Z270 u38 38),Z3575,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z904 84),Z4836,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1694 65),(R (R Z5688 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R Z7270 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),Z3823,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1082,Z4988,Z1082,Z1082⟩,⟨Z1850,Z6743,Z1850,Z1850⟩,⟨Z2831,(R Z7446 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4285 u48 48) u112 112),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1228,(R (R Z5296 u48 48) u112 112),Z1228,Z1228⟩,⟨Z2030,(R Z6870 u108 108),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z7622,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,(R Z7801 u52 52),(R u1 Z44 1)⟩,⟨(R Z782 u48 48),(R (R Z4668 u48 48) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5496,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7061,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z312 7),Z3637,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z945 84),(R (R Z4883 u48 48) u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1740 106),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u84 Z2699 84),(R Z7297 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z465 u42 42),Z3861,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1129,(R (R Z5038 u48 48) u112 112),Z1129,Z1129⟩,⟨(R Z1893 u38 38),(R Z6775 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2858,(R Z7491 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4344 u48 48) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5340,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2105 u42 42),Z6890,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7677,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3475,(R Z7837 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z814 1),Z4747,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1585,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1585,Z1585⟩,⟨Z2556,Z7176,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z330 71),Z3691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1007 84),Z4925,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1770,Z5823,Z1770,Z1770⟩,⟨Z2735,Z7347,Z2735,Z2735⟩⟩,⟨⟨(R u106 Z486 106),(R Z3939 u107 107),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u71 Z1169 71),Z5202,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1956 102),Z6813,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2909,Z7545,Z2909,Z2909⟩⟩,⟨⟨(R u46 Z656 46),Z4447,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1355,(R Z5384 u107 107),Z1355,Z1355⟩,⟨Z2198,(R Z6922 u28 28),Z2198,Z2198⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7729 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R Z7754 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z716 7),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1391,Z5438,Z1391,Z1391⟩,⟨Z2310,Z6979,Z2310,Z2310⟩⟩,⟨⟨Z194,Z3545,Z194,Z194⟩,⟨(R Z885 u20 20),Z4807,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1654 u94 94),Z5643,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2635 u52 52),(R Z7248 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z366 71),Z3780,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1051 93),(R (R Z4959 u48 48) u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1823,Z5866,Z1823,Z1823⟩,⟨(R u126 Z2809 126),(R Z7409 u52 52),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z547,Z4193,Z547,Z547⟩,⟨(R u84 Z1213 84),(R Z5277 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1997 7),(R Z6854 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R Z7596 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,Z7777,(R u65 Z32 65)⟩,⟨Z754,(R (R Z4650 u48 48) u112 112),Z754,Z754⟩,⟨(R u84 Z1435 84),(R (R Z5481 u48 48) u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u63 Z2415 63),Z7017,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3611,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z908,Z4845,Z908,Z908⟩,⟨(R u65 Z1701 65),Z5693,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z7275,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z424 65),Z3828,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4996,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1857,Z6753,Z1857,Z1857⟩,⟨(R u63 Z2836 63),(R (R Z7451 u28 28) u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z577,Z4292,Z577,Z577⟩,⟨(R u57 Z1244 57),Z5303,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2054 u38 38) u48 48),Z6875,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7632 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3441,(R Z7817 u52 52),(R u65 Z64 65)⟩,⟨Z787,Z4683,Z787,Z787⟩,⟨Z1558,Z5503,Z1558,Z1558⟩,⟨(R u57 Z2518 57),(R Z7097 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3645,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z952 84),(R (R Z4887 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z1746 106),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2704,Z7313,Z2704,Z2704⟩⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,⟨(R u7 Z1139 7),Z5043,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1898 102),(R Z6783 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2873 u127 127),Z7506,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u93 Z628 93),Z4352,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5346,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6894,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3106,(R (R Z7693 u28 28) u108 108),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3498,(R Z7848 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z825 1),Z4778,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1606,(R Z5622 u107 107),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7184 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z334,Z3703,Z334,Z334⟩,⟨(R u84 Z1011 84),Z4931,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1782,Z5835,Z1782,Z1782⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7357 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z499,Z3999,Z499,Z499⟩,⟨(R u71 Z1175 71),(R Z5213 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z1969 102),Z6822,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2913,(R Z7557 u108 108),Z2913,Z2913⟩⟩,⟨⟨(R u46 Z667 46),Z4455,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1364 u28 28),Z5391,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2212,(R Z6928 u108 108),Z2212,Z2212⟩,⟨(R u126 Z3303 126),(R Z7736 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R Z7760 u28 28),(R u65 Z20 65)⟩,⟨(R u7 Z723 7),(R Z4615 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1422 84),Z5446,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2334,(R Z6988 u108 108),Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3563,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z892 84),Z4811,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1663 1),(R Z5676 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,(R Z7254 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z370 71),Z3787,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1058 93),Z4963,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1831,Z6716,Z1831,Z1831⟩,⟨(R u126 Z2816 126),(R Z7419 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z553,(R (R Z4225 u48 48) u112 112),Z553,Z553⟩,⟨(R u84 Z1220 84),(R (R Z5285 u48 48) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2013 71),(R Z6861 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z7607,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,(R Z7785 u52 52),(R u1 Z36 1)⟩,⟨Z764,(R (R Z4655 u48 48) u112 112),Z764,Z764⟩,⟨(R u84 Z1440 84),Z5486,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2423 u48 48),Z7024,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u102 Z292 102),Z3616,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z917,(R Z4870 u107 107),Z917,Z917⟩,⟨Z1712,Z5698,Z1712,Z1712⟩,⟨Z2664,(R Z7285 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z431 65),Z3833,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1105,(R (R (R Z5022 u48 48) u107 107) u112 112),Z1105,Z1105⟩,⟨(R Z1866 u108 108),(R Z6760 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 Z2840 63),Z7469,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z584,Z4320,Z584,Z584⟩,⟨(R u121 Z1265 121),Z5314,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u102 Z2068 102),(R Z6881 u52 52),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z3034 57),(R Z7646 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3447,Z7824,(R u65 Z68 65)⟩,⟨Z801,Z4723,Z801,Z801⟩,⟨(R u63 Z1563 63),Z5590,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2538 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3656,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z998 84),Z4894,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u106 Z1752 106),(R Z5807 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u84 Z2708 84),Z7325,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨(R u7 Z1146 7),Z5049,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1903 102),(R Z6791 u52 52),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2877 u127 127),Z7521,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u93 Z635 93),Z4421,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5354 u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6898,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7698,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨Z163,Z3505,Z163,Z163⟩,⟨(R u65 Z847 65),Z4786,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5628,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2589,Z7195,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z338 7),Z3729,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1015 84),Z4937,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1790,(R (R Z5841 u48 48) u112 112),Z1790,Z1790⟩,⟨Z2758,Z7377,Z2758,Z2758⟩⟩,⟨⟨Z515,(R (R Z4024 u48 48) u112 112),Z515,Z515⟩,⟨Z1186,Z5217,Z1186,Z1186⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6839 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2920,(R Z7576 u52 52),Z2920,Z2920⟩⟩,⟨⟨Z680,(R Z4478 u107 107),Z680,Z680⟩,⟨Z1373,(R (R Z5398 u48 48) u112 112),Z1373,Z1373⟩,⟨Z2250,Z6939,Z2250,Z2250⟩,⟨Z3318,(R Z7741 u28 28),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,(R Z7747 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z4491,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1379,Z5405,Z1379,Z1379⟩,⟨(R Z2266 u42 42),(R Z6961 u28 28),(R Z2266 u42 42),(R Z2266 u42 42)⟩⟩,⟨⟨Z182,Z3522,Z182,Z182⟩,⟨(R u65 Z856 65),Z4793,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1641,(R (R Z5634 u48 48) u112 112),Z1641,Z1641⟩,⟨(R Z2611 u122 122),(R Z7217 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z3754,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1020 84),(R (R Z4945 u48 48) u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1815 u107 107),(R (R Z5848 u48 48) u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2769 u125 125),Z7391,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z525,(R (R Z4093 u48 48) u112 112),Z525,Z525⟩,⟨Z1202,Z5239,Z1202,Z1202⟩,⟨(R u7 Z1986 7),(R Z6845 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2927,(R Z7589 u28 28),Z2927,Z2927⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3373,(R (R Z7765 u28 28) u108 108),(R u65 Z25 65)⟩,⟨(R u71 Z740 71),Z4627,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1428 84),Z5451,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6998 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z247,Z3570,Z247,Z247⟩,⟨(R u84 Z901 84),Z4833,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1680,Z5683,Z1680,Z1680⟩,⟨Z2649,(R Z7263 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z396 1),Z3806,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1076,Z4985,Z1076,Z1076⟩,⟨Z1845,Z6733,Z1845,Z1845⟩,⟨Z2828,(R Z7440 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z564,Z4247,Z564,Z564⟩,⟨(R u84 Z1225 84),(R (R Z5293 u48 48) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2022 71),Z6866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7615,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3425,Z7798,(R u1 Z41 1)⟩,⟨Z779,(R (R Z4663 u48 48) u112 112),Z779,Z779⟩,⟨(R u93 Z1490 93),(R (R Z5492 u48 48) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7038,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3632,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z942 u20 20),Z4878,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1735 u38 38),(R (R (R Z5789 u48 48) u107 107) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u84 Z2696 84),(R Z7292 u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z452,Z3858,Z452,Z452⟩,⟨(R Z1126 u94 94),Z5030,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1871,Z6767,Z1871,Z1871⟩,⟨Z2854,(R Z7483 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4341 u48 48) u112 112),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 Z1276 121),Z5321,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z6887,Z2083,Z2083⟩,⟨Z3071,Z7667,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z88,Z3470,(R Z7830 u52 52),Z88⟩,⟨(R Z809 u112 112),(R (R Z4744 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u93 Z1581 93),Z5595,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2548 121),(R Z7167 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3670,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1004 84),Z4921,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1757 102),(R (R Z5819 u48 48) u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2713,Z7337,Z2713,Z2713⟩⟩,⟨⟨Z483,Z3895,Z483,Z483⟩,⟨(R u71 Z1163 71),Z5196,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1923,(R Z6808 u28 28),Z1923,Z1923⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7529 u28 28) u52 52),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4442 u48 48) u112 112),Z652,Z652⟩,⟨Z1341,Z5361,Z1341,Z1341⟩,⟨Z2191,(R Z6913 u108 108),Z2191,Z2191⟩,⟨(R u63 Z3231 63),(R Z7723 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3333,(R Z7751 u28 28),(R u1 Z13 1)⟩,⟨(R u7 Z710 7),Z4503,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1388,Z5435,Z1388,Z1388⟩,⟨(R u46 Z2297 46),Z6975,(R u46 Z2297 46),(R u46 Z2297 46)⟩⟩,⟨⟨(R u84 Z186 84),Z3530,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z873,Z4801,Z873,Z873⟩,⟨Z1651,Z5639,Z1651,Z1651⟩,⟨Z2629,(R Z7238 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z363 71),Z3775,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1044 u29 29),Z4953,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1819,Z5857,Z1819,Z1819⟩,⟨(R u126 Z2803 126),Z7403,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z544 u107 107),Z4099,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1209 84),Z5252,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1993 7),Z6849,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),(R (R Z7593 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,Z7769,(R u65 Z29 65)⟩,⟨(R u71 Z748 71),Z4640,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1432,(R Z5476 u107 107),Z1432,Z1432⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z7003,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩⟩,⟨⟨(R Z271 u38 38),Z3579,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z905 84),(R Z4840 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1695 65),(R (R Z5689 u48 48) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z7272,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z418 65),Z3824,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1088,Z4989,Z1088,Z1088⟩,⟨Z1851,(R Z6744 u108 108),Z1851,Z1851⟩,⟨Z2832,(R Z7448 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z573,(R (R Z4286 u48 48) u112 112),Z573,Z573⟩,⟨Z1232,Z5298,Z1232,Z1232⟩,⟨Z2036,(R Z6872 u52 52),Z2036,Z2036⟩,⟨(R u57 Z3021 57),(R Z7623 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R Z7808 u108 108),(R u1 Z45 1)⟩,⟨(R Z783 u48 48),Z4679,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5499,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z7064 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3641,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z947 84),(R (R Z4884 u48 48) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1741,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1741,Z1741⟩,⟨Z2700,Z7300,Z2700,Z2700⟩⟩,⟨⟨Z467,Z3862,Z467,Z467⟩,⟨(R u7 Z1132 7),(R (R Z5039 u48 48) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1894 u38 38),(R Z6777 u52 52),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2863,Z7494,Z2863,Z2863⟩⟩,⟨⟨Z621,Z4345,Z621,Z621⟩,⟨Z1288,(R Z5343 u107 107),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6891 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7688 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R (R Z7838 u52 52) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),Z4769,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u93 Z1590 93),(R Z5619 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2560,(R Z7178 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z331 71),Z3692,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1008 84),(R Z4928 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1771,Z5824,Z1771,Z1771⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7353 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z487,(R (R Z3947 u48 48) u112 112),Z487,Z487⟩,⟨(R u71 Z1171 71),Z5205,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1957 102),(R Z6814 u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2910,Z7547,Z2910,Z2910⟩⟩,⟨⟨Z657,Z4448,Z657,Z657⟩,⟨Z1358,(R Z5385 u107 107),Z1358,Z1358⟩,⟨Z2200,Z6923,Z2200,Z2200⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7732 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R (R Z7755 u28 28) u108 108),(R u1 Z17 1)⟩,⟨(R u7 Z719 7),(R Z4599 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1392,Z5439,Z1392,Z1392⟩,⟨Z2313,(R Z6980 u52 52),Z2313,Z2313⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3546,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z887 u20 20),Z4808,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1655 u94 94),Z5650,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2637 u52 52),(R Z7250 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z367 71),Z3783,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1053,Z4960,Z1053,Z1053⟩,⟨Z1825,Z5869,Z1825,Z1825⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7413 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z548,Z4203,Z548,Z548⟩,⟨(R u84 Z1215 84),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2007 71),Z6856,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z7598,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,(R Z7778 u108 108),(R u65 Z33 65)⟩,⟨Z758,(R (R Z4651 u48 48) u112 112),Z758,Z758⟩,⟨(R u84 Z1437 84),Z5482,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 Z2417 63),(R Z7018 u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3613,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z909,Z4846,Z909,Z909⟩,⟨(R u65 Z1703 65),Z5694,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,(R Z7276 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z427 65),Z3829,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4997,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1860,(R Z6754 u28 28),Z1860,Z1860⟩,⟨Z2837,(R Z7452 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z578,Z4293,Z578,Z578⟩,⟨(R u57 Z1245 57),Z5304,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2055 u48 48),(R Z6876 u52 52),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7636,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3443,(R Z7819 u108 108),(R u65 Z65 65)⟩,⟨Z795,Z4696,Z795,Z795⟩,⟨Z1559,Z5504,Z1559,Z1559⟩,⟨(R u57 Z2524 57),Z7112,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3647,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z958,Z4889,Z958,Z958⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5802 u107 107),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u84 Z2705 84),Z7320,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u106 Z473 106),Z3868,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u7 Z1141 7),Z5044,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1899 102),Z6786,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2874,(R Z7508 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z629,Z4355,Z629,Z629⟩,⟨(R (R Z1312 u28 28) u58 58),Z5347,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2128 121),Z6895,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3115,(R Z7694 u28 28),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R (R Z7849 u52 52) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z840 65),Z4780,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,(R (R Z5625 u48 48) u112 112),Z1614,Z1614⟩,⟨(R (R Z2584 u52 52) u58 58),Z7187,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z3716,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1012 84),Z4933,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1787,(R (R Z5838 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2746,(R (R Z7358 u28 28) u108 108),Z2746,Z2746⟩⟩,⟨⟨Z500,(R Z4014 u107 107),Z500,Z500⟩,⟨Z1177,Z5214,Z1177,Z1177⟩,⟨(R (R u102 Z1971 102) u110 110),Z6832,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2914,(R Z7561 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u46 Z670 46),Z4456,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1365 u28 28),Z5392,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2213,Z6929,Z2213,Z2213⟩,⟨(R u126 Z3305 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R (R Z7761 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R u7 Z725 7),(R (R Z4621 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1423,(R (R Z5447 u48 48) u112 112),Z1423,Z1423⟩,⟨Z2336,(R Z6994 u28 28),Z2336,Z2336⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3564,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z894 84),Z4826,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1666 1),(R Z5677 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2644,(R (R Z7255 u28 28) u52 52),Z2644,Z2644⟩⟩,⟨⟨Z386,Z3789,Z386,Z386⟩,⟨(R u93 Z1060 93),Z4964,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1833,Z6724,Z1833,Z1833⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7421 u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z555,(R (R Z4226 u48 48) u112 112),Z555,Z555⟩,⟨(R u84 Z1221 84),Z5286,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2016 71),Z6862,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z7611,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3415,Z7788,(R u1 Z37 1)⟩,⟨Z769,(R (R Z4658 u48 48) u112 112),Z769,Z769⟩,⟨Z1443,(R (R Z5488 u48 48) u112 112),Z1443,Z1443⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7026,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3617,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z932,(R Z4871 u107 107),Z932,Z932⟩,⟨Z1715,Z5699,Z1715,Z1715⟩,⟨Z2665,(R Z7287 u108 108),Z2665,Z2665⟩⟩,⟨⟨Z436,Z3835,Z436,Z436⟩,⟨Z1108,(R Z5023 u107 107),Z1108,Z1108⟩,⟨Z1867,Z6761,Z1867,Z1867⟩,⟨(R u63 Z2842 63),(R Z7470 u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z586,Z4321,Z586,Z586⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5315,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u102 Z2069 102),(R Z6883 u52 52),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z3046 121),(R Z7647 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3449,(R Z7825 u52 52),(R u65 Z69 65)⟩,⟨Z805,Z4735,Z805,Z805⟩,⟨(R u63 Z1571 63),(R (R Z5591 u48 48) u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2541 121),Z7153,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3661,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1000 84),Z4895,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u106 Z1753 106),(R Z5811 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2709,Z7327,Z2709,Z2709⟩⟩,⟨⟨(R u106 Z479 106),Z3882,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u7 Z1148 7),Z5051,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1905 102),Z6799,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2878,(R Z7524 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u93 Z637 93),Z4423,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5356 u48 48) u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6899 u52 52),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7711,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3506,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z849 65),Z4787,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1637,Z5629,Z1637,Z1637⟩,⟨Z2590,(R Z7198 u108 108),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z339 7),Z3732,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1016 84),Z4939,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1791,(R (R Z5843 u48 48) u112 112),Z1791,Z1791⟩,⟨Z2761,Z7378,Z2761,Z2761⟩⟩,⟨⟨Z517,Z4039,Z517,Z517⟩,⟨Z1191,Z5218,Z1191,Z1191⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6840 u28 28),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2921,(R Z7578 u28 28),Z2921,Z2921⟩⟩,⟨⟨Z683,(R (R Z4485 u48 48) u112 112),Z683,Z683⟩,⟨Z1374,(R (R Z5399 u48 48) u112 112),Z1374,Z1374⟩,⟨Z2251,(R Z6942 u108 108),Z2251,Z2251⟩,⟨Z3319,(R Z7743 u28 28),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39187 ok39187)
