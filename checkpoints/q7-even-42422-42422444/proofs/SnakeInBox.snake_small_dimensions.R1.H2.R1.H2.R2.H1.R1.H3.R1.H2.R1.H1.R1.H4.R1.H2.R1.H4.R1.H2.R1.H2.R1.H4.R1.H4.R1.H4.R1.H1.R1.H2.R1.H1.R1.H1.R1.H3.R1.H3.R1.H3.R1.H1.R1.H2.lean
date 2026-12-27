import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32205 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 87046200935750735069642768) (lf 116558433779736) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 136354475212896) (lf 117111747289283) (lf 117111747289283)) (lf 128108608413863)) (node (node (lf 1138699) (lf 1116976279532273688) (lf 1138699) (lf 1138699)) (node (lf 11208532105) (lf 7527082324569524437036) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 6272640657369000624136) (lf 6375989319) (lf 6375989319)) (lf 16108085454)) (node (node (lf 10134659219) (lf 954863185889493046) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1035926877187293236) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 7969849200743446724620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958525)) (node (node (lf 2214797333) (lf 1117004867103031372) (lf 2214797333) (lf 2214797333)) (node (lf 34638576115739) (lf 1080963973644107830) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832804045) (lf 7969849208440028119066) (lf 14832804045) (lf 14832804045)) (lf 3309873))) (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 1080947480969691160) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 1080980466318524500) (lf 118211393151171) (lf 118211393151171)) (lf 197919610052710)) (node (node (lf 95118293049477) (lf 1008892087766876188) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831894059) (lf 9150404810258172526636) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 8191327221019652587528) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856721)) (node (node (lf 99516071190675) (lf 123154631229498) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388643) (lf 131953475846196) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 8781343814799604269076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 119307817394313) (lf 1080981567373705302) (lf 119307817394313) (lf 119307817394313)) (node (lf 95507501207548606221221916) (lf 1117010363385823290) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332690018337) (lf 7969849213937586257956) (lf 53332690018337) (lf 53332690018337)) (lf 3309887))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 8855247889082935050268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 1117024657037197418) (lf 13758980291) (lf 13758980291)) (lf 58830516477995)) (node (node (lf 81605370723245044590002182) (lf 963864887586111532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 7969660049559096819724) (lf 5839167571) (lf 5839167571)) (lf 1859763)) (node (node (lf 7822122132367603810436) (lf 1035933476740448320) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228309031) (lf 954863182198292534) (lf 4228309031) (lf 4228309031)) (node (lf 12691900403601495457816) (lf 8191327227616722354196) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3227927)) (node (node (lf 15944730714125) (lf 6346382606463792283672) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 9150503900445091135552) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 8560262118987189125158) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375437))) (node (node (node (lf 319495) (lf 83572212318232) (lf 319495) (lf 319495)) (node (lf 99517413499013) (lf 116558702215196) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301381) (lf 5903624711100845686792) (lf 121510062301381) (lf 121510062301381)) (lf 1941677)) (node (node (lf 5436088337) (lf 954862086377865268) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 8855473077860397006892) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 6125039685380314759180) (lf 117112149942421) (lf 117112149942421)) (lf 16712130791)) (node (node (lf 118209782161559) (lf 15436144742) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421721) (lf 126456051843126) (lf 3691421721) (lf 3691421721)) (node (lf 14967087307) (lf 8781505945485701529622) (lf 14967087307) (lf 14967087307)) (lf 3195173)) (node (node (lf 990879889489035404) (lf 7527082313574408159256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4765294659) (lf 131955086458956) (lf 4765294659) (lf 4765294659)) (node (lf 127558517031076) (lf 7969930285327948841008) (lf 127558517031076) (lf 127558517031076)) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 123705863938201) (lf 10201415704) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 16107044970) (lf 117111747289221) (lf 117111747289221)) (lf 135805726941383)) (node (node (lf 614411) (lf 810733704162213916) (lf 614411) (lf 614411)) (node (lf 15637733513) (lf 8486313016404165951532) (lf 15637733513) (lf 15637733513)) (node (lf 14027448519) (lf 8781397851398063046664) (lf 14027448519) (lf 14027448519)) (lf 62129856913489)) (node (node (lf 10403111059) (lf 1035927978913873974) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 7527136372163099492404) (lf 12953460881) (lf 12953460881)) (node (lf 122610110881943) (lf 8781623033578455236620) (lf 122610110881943) (lf 122610110881943)) (lf 1933532)) (node (node (lf 48930482233353) (lf 1008922874092453972) (lf 48930482233353) (lf 48930482233353)) (node (lf 11584834534455803985946) (lf 1116998268757737530) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332690001999) (lf 8560262112390119358490) (lf 53332690001999) (lf 53332690001999)) (lf 3522869))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 6715389547731715719196) (lf 2886000675) (lf 2886000675)) (node (lf 963883583311200390) (lf 8855473100950141190230) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175145191)) (node (node (lf 6346382602072256233604) (lf 1116978478555529244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 1008900880973905964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178595533) (lf 5534689831825006821388) (lf 132505178595533) (lf 132505178595533)) (lf 1085498367919587504)) (node (node (lf 117110136283283) (lf 136348770959418) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187621) (lf 9150503893848021368884) (lf 3557187621) (lf 3557187621)) (node (lf 1777753) (lf 7969714097152671875092) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 972861642219094152) (lf 1035951068926492768) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592315) (lf 1117024657037197370) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315872) (lf 8560262117887677497380) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 1315079680977813508) (lf 100066027552796) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 44535388921925) (lf 855765300913094676) (lf 44535388921925) (lf 44535388921925)) (lf 13355929156955920744490)) (node (node (lf 1695883) (lf 1080958477897957420) (lf 1695883) (lf 1695883)) (node (lf 90673421238059478307602444) (lf 11543593004) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916739) (lf 5903633720499123699724) (lf 14295916739) (lf 14295916739)) (lf 958549)) (node (node (lf 7822230220957885309060) (lf 1116998269764829248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642841255) (lf 105565330604086) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930391) (lf 7674566193072293806102) (lf 136904298930391) (lf 136904298930391)) (lf 3195163)) (node (node (lf 10478020865789331144716) (lf 8855139800492854706200) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35738356162593) (lf 8265105220901695832128) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 7453277332776530870314) (lf 7181492323) (lf 7181492323)) (lf 3178833))) (node (node (node (lf 1368199) (lf 954846692946640920) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 5903633718300100444168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211051)) (node (node (lf 11879456909) (lf 1035926879670681652) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 819754092120686644) (lf 4228243495) (lf 4228243495)) (node (lf 990910679573217428) (lf 7969714092754625363980) (lf 990910679573217428) (lf 990910679573217428)) (lf 16577781943)) (node (node (lf 7896026202252887867526) (lf 16107044871) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120623129) (lf 8265060179407863906358) (lf 8120623129) (lf 8120623129)) (node (lf 122060556353738) (lf 8191327228716233981974) (lf 122060556353738) (lf 122060556353738)) (lf 3227943)) (node (node (lf 6375612447) (lf 7084369463003828371480) (lf 6375612447) (lf 6375612447)) (node (lf 6644359235) (lf 126458065109076) (lf 6644359235) (lf 6644359235)) (node (lf 57731273482311) (lf 8781623061066245931070) (lf 57731273482311) (lf 57731273482311)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 7896125281440327368728) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 8855401037858544992332) (lf 1630279) (lf 1630279)) (lf 9076870068535266394310)) (node (node (lf 1663115) (lf 864776899690758172) (lf 1663115) (lf 1663115)) (node (lf 15637815433) (lf 819749694074175532) (lf 15637815433) (lf 15637815433)) (node (lf 14966972619) (lf 7305766411889671651336) (lf 14966972619) (lf 14966972619)) (lf 62129454063665)) (node (node (lf 14161240211) (lf 1080963975456096310) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564863632) (lf 8855301945472603127860) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609976631447) (lf 6272568606372032331796) (lf 122609976631447) (lf 122609976631447)) (lf 210014640521278)) (node (node (lf 84122774184073) (lf 1080980468130512980) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124077) (lf 15033172026) (lf 4094124077) (lf 4094124077)) (node (lf 12913153249393488019486) (lf 7969786161343779700768) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3277113))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 7895981168451274506268) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 9150666042126304673878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175145191)) (node (node (lf 7527046286980775231620) (lf 94567328596012) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 94569476931722) (lf 1116987273641410604) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353681) (lf 6124985642184786214924) (lf 132506252353681) (lf 132506252353681)) (lf 974931)) (node (node (lf 99516071190661) (lf 12886040640) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 8486466143189543338036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769431) (lf 7969786154746709934100) (lf 66526963769431) (lf 66526963769431)) (lf 3162383)) (node (node (lf 85231410240267290920763402) (lf 1117015862219309152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341807) (lf 123158187999296) (lf 4228341807) (lf 4228341807)) (node (lf 123710025179297) (lf 7969849215037097885734) (lf 123710025179297) (lf 123710025179297)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 702645114081869848) (lf 10000375941) (lf 10000375941)) (node (lf 1351843) (lf 9150404801462079504412) (lf 1351843) (lf 1351843)) (node (lf 59928551710733) (lf 1071961172771455038) (lf 59928551710733) (lf 59928551710733)) (lf 7315742765)) (node (node (lf 1140957193) (lf 98965375107124) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 918828889097732140) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 8781325796003048243212) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 47832447000599) (lf 14362001415) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 8265006136212335362102) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493337) (lf 7969741119849947774998) (lf 123709622493337) (lf 123709622493337)) (lf 3490077)) (node (node (lf 86322065875085) (lf 94568200896536) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806208975238779502624) (lf 9150593972437638709312) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504007363) (lf 7453340383171314171946) (lf 15504007363) (lf 15504007363)) (lf 3375445))) (node (node (node (lf 9739988966106397196292) (lf 1008889885857349639) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 8265105201110486532124) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 7969669054559328321544) (lf 1695823) (lf 1695823)) (lf 7449960527)) (node (node (lf 14026940553) (lf 1116991672963498036) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446957) (lf 7822239241346715402292) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 8781388846397831544844) (lf 1761367) (lf 1761367)) (lf 8121147497)) (node (node (lf 18143619768341) (lf 16644104312) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120705049) (lf 8265096208204882935862) (lf 8120705049) (lf 8120705049)) (node (lf 122059885199514) (lf 6272613645666841002010) (lf 122059885199514) (lf 122059885199514)) (lf 3162411)) (node (node (lf 4228112407) (lf 9150404799263056248856) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 123159664394326) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 8191327255104513048646) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 1008894837687255184) (lf 8855392002071987912728) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12027736546106338197510) (lf 9150666036628746534988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870068535266164902)) (node (node (lf 42334217805837) (lf 954848891969896476) (lf 42334217805837) (lf 42334217805837)) (node (lf 127555161342088) (lf 7822239236948668891180) (lf 127555161342088) (lf 127555161342088)) (node (lf 16040845519) (lf 7453376393276635529224) (lf 16040845519) (lf 16040845519)) (lf 13577312605488242360368)) (node (node (lf 46731190542357) (lf 1105978) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 117659824472116) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 6272586620770541846548) (lf 135804653068439) (lf 135804653068439)) (lf 3318163)) (node (node (lf 119307280507017) (lf 1008923973604081750) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575901) (lf 1035940071326974010) (lf 4362575901) (lf 4362575901)) (node (lf 14967038159) (lf 8191327234213792120864) (lf 14967038159) (lf 14967038159)) (lf 3473723))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 6715425576528734748700) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 9150666047623862812768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2040041)) (node (node (lf 647179) (lf 918828891312324652) (lf 647179) (lf 647179)) (node (lf 33538393350187) (lf 864785693569187884) (lf 33538393350187) (lf 33538393350187)) (node (lf 8855446076609906966672) (lf 7231790286609372577804) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023651)) (node (node (lf 117108525670533) (lf 963875882702389312) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517749035156) (lf 8855473082258443518004) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287332377) (lf 8191246162823429537812) (lf 53332287332377) (lf 53332287332377)) (lf 3293455)) (node (node (lf 85772310036618) (lf 1117019160754192486) (lf 85772310036618) (lf 85772310036618)) (node (lf 12886466742) (lf 136352327729216) (lf 12886466742) (lf 12886466742)) (node (lf 123709890896033) (lf 8191246172719034187814) (lf 123709890896033) (lf 123709890896033)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 810731505138958360) (lf 13221666949) (lf 13221666949)) (node (lf 1417381) (lf 1080949679992553500) (lf 1417381) (lf 1417381)) (node (lf 12249124497688531337228) (lf 5682227753418909384712) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1974509)) (node (node (lf 2214731785) (lf 12080701492) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 8855392013067104190508) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486623812) (lf 7010456379322219577356) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 974935)) (node (node (lf 84023517546408279848181766) (lf 15033171975) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220161174) (lf 112162400469046) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008925627905638552) (lf 7969759134248457289750) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3244321)) (node (node (lf 720662262378037388) (lf 9150359763266782461976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953567392) (lf 117661435084876) (lf 12953567392) (lf 12953567392)) (node (lf 15906709701) (lf 8191327239711350259754) (lf 15906709701) (lf 15906709701)) (lf 3539285))) (node (node (node (lf 9731907717) (lf 1035911486507892760) (lf 9731907717) (lf 9731907717)) (node (lf 15503646887) (lf 1116978477548781596) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 7305604282303086018568) (lf 7449747535) (lf 7449747535)) (lf 132507192058063)) (node (node (lf 7674638256168252833928) (lf 12214919222) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91882494649641645491191824) (lf 8855256909476329340980) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641470535) (lf 7674638245168773726220) (lf 52232641470535) (lf 52232641470535)) (lf 16712122600)) (node (node (lf 48930482233367) (lf 1008918476045942860) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638710399019) (lf 8486466144289054965814) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810589) (lf 8781370839695903424538) (lf 1810589) (lf 1810589)) (lf 3178801)) (node (node (lf 53328528793629) (lf 105563317338136) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235375299) (lf 136353804124246) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 8781623070961850581072) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 117657945423896) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931139) (lf 15435907174) (lf 13758931139) (lf 13758931139)) (lf 131407143526599)) (node (node (lf 106507) (lf 1116976279800709144) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 7822230229749414133804) (lf 15637733541) (lf 15637733541)) (node (lf 7449731143) (lf 7305658325498614562824) (lf 7449731143) (lf 7449731143)) (lf 131957436235982)) (node (node (lf 10403094675) (lf 963870384875814966) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 1080962874132086836) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 8781587004781436207116) (lf 119311441748167) (lf 119311441748167)) (lf 892989)) (node (node (lf 1677893641) (lf 963886877550231636) (lf 1677893641) (lf 1677893641)) (node (lf 34638576050203) (lf 9150666024534118629430) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 7969903251635556663322) (lf 14832803997) (lf 14832803997)) (lf 3326257))) (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 1116976278525526040) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 1117009263874359380) (lf 127007486173379) (lf 127007486173379)) (lf 197920146923622)) (node (node (lf 112710479093893) (lf 1035913685531148316) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831861283) (lf 11543199788) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396644407632502292496) (lf 8560262102494514708488) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132507057660081)) (node (node (lf 117108257235091) (lf 126453166161978) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 136351522422836) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 6272613642368306118676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 720660063086346376) (lf 1080981567642140758) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 1117019159478976570) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 8781541981979301953572) (lf 53332689952801) (lf 53332689952801)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 9150395794262824747036) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 666609718516678668) (lf 13893198019) (lf 13893198019)) (lf 13355938164705535475786)) (node (node (lf 1187979) (lf 1008900883859898412) (lf 1187979) (lf 1187979)) (node (lf 90673421238059478307651620) (lf 117659287601196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839151123) (lf 8191020978444014092300) (lf 5839151123) (lf 5839151123)) (lf 1728691)) (node (node (lf 7822230220957885309074) (lf 105562445267008) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228309015) (lf 1008906378532044854) (lf 4228309015) (lf 4228309015)) (node (lf 123709622509781) (lf 8781623037976501747732) (lf 123709622509781) (lf 123709622509781)) (lf 3277079)) (node (node (lf 18143888187405) (lf 6641530511643681980440) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592317) (lf 8486457142587358347328) (lf 4362592317) (lf 4362592317)) (node (lf 1013431976446263456) (lf 8560289140584953397286) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391821))) (node (node (node (lf 581639) (lf 864774700667502616) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 117658213859356) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323589) (lf 6272559592575707807752) (lf 130306155323589) (lf 130306155323589)) (lf 15906480301)) (node (node (lf 5436219409) (lf 963869285364187188) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 1080958476085968940) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 6272613637970259607564) (lf 119311307415701) (lf 119311307415701)) (lf 16712130775)) (node (node (lf 118209782145171) (lf 15435874315) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623157) (lf 12214681654) (lf 8120623157) (lf 8120623157)) (node (lf 14967087259) (lf 8191246163922941165590) (lf 14967087259) (lf 14967087259)) (lf 3260709)) (node (node (lf 2214846491) (lf 8855247886883911794712) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 136353133035596) (lf 5033730115) (lf 5033730115)) (node (lf 129757540286628) (lf 8560262124484747264048) (lf 129757540286628) (lf 129757540286628)) (lf 3277145)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 131951596797976) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758931077) (lf 16643981418) (lf 13758931077) (lf 13758931077)) (lf 135805726941351)) (node (node (lf 1155211) (lf 819740903148535836) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 810742498040643628) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 7010528434717234380808) (lf 14966989007) (lf 14966989007)) (lf 62129856913457)) (node (node (lf 12013723795) (lf 1035927979182309430) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 7822284277342989189172) (lf 16174817457) (lf 16174817457)) (node (lf 135804250415303) (lf 8781695091172493295628) (lf 135804250415303) (lf 135804250415303)) (lf 7449862207)) (node (node (lf 5972959257) (lf 1035944471856726100) (lf 5972959257) (lf 5972959257)) (node (lf 11584825526706189451290) (lf 13690830906) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338135) (lf 8781623041275036631066) (lf 6510338135) (lf 6510338135)) (lf 3178809))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 7084324429206577840156) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 9150621006130030886998) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712016103)) (node (node (lf 7526974222789667537028) (lf 1116978478823964700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 94569476931722) (lf 1035922479140782124) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353743) (lf 5682263784414951669772) (lf 132506252353743) (lf 132506252353743)) (lf 1085498367919390896)) (node (node (lf 86321931657349) (lf 12885426183) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187605) (lf 8486457135990288580660) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348821) (lf 8781370836397368541204) (lf 53332287348821) (lf 53332287348821)) (lf 3326217)) (node (node (lf 972865490711134344) (lf 123154631311456) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362592311) (lf 112163071557696) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457250336) (lf 8781623046772594769956) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 1315079681447600132) (lf 7896026204447548293148) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 59928820162635) (lf 765696606900404250) (lf 59928820162635) (lf 59928820162635)) (lf 1941613)) (node (node (lf 1695879) (lf 1116987274916986924) (lf 1695879) (lf 1695879)) (node (lf 97318390292645) (lf 131952938975276) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 6051207673089068548108) (lf 14295916691) (lf 14295916691)) (lf 958517)) (node (node (lf 1237015) (lf 1116998270033264704) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 7527136373262611120182) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509721) (lf 7969714098252183502870) (lf 123709622509721) (lf 123709622509721)) (lf 3277083)) (node (node (lf 10478020867438799912972) (lf 9150287705672744402968) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362575921) (lf 8486466149786613104704) (lf 4362575921) (lf 4362575921)) (node (lf 1892579) (lf 7969786166841337839658) (lf 1892579) (lf 1892579)) (lf 3211601))) (node (node (node (lf 1630343) (lf 954846693215076376) (lf 1630343) (lf 1630343)) (node (lf 10846928735012479320070) (lf 136349911810076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707800064226900869260) (lf 7010438362724686807048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584211047)) (node (node (lf 14026940557) (lf 98965375500340) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 7084369478396991160372) (lf 7449468967) (lf 7449468967)) (node (lf 972894631594852500) (lf 6125057699778824273932) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577650871)) (node (node (lf 963870386017198214) (lf 16107233392) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362510361) (lf 918834386655871030) (lf 4362510361) (lf 4362510361)) (node (lf 122060556353690) (lf 8560262110191096102934) (lf 122060556353690) (lf 122060556353690)) (lf 3260711)) (node (node (lf 2080595991) (lf 100065759117336) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 14227947604) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 8781623064364780814404) (lf 61029942616135) (lf 61029942616135)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 123708011454617) (lf 8486421091800106762264) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687883331) (lf 1035940071595622476) (lf 56630687883331) (lf 56630687883331)) (lf 9076870068535266394278)) (node (node (lf 1155085) (lf 10470088732) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 7084369473998944649260) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714443) (lf 7453340364479616499720) (lf 16040714443) (lf 16040714443)) (lf 13577312605488510992464)) (node (node (lf 7748434236364146507923) (lf 1116992772206690358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9150449850652492824628) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 7969669061156398088212) (lf 118211661586583) (lf 118211661586583)) (lf 3187075)) (node (node (lf 119307280507029) (lf 1117009264881107028) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124061) (lf 15435874362) (lf 4094124061) (lf 4094124061)) (node (lf 15101321431) (lf 7453340377673756033056) (lf 15101321431) (lf 15101321431)) (lf 3309881))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 774704904928591900) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 1035951066711900256) (lf 1663051) (lf 1663051)) (lf 16712016103)) (node (node (lf 253969) (lf 864785695783780396) (lf 253969) (lf 253969)) (node (lf 11476942986) (lf 105564659515436) (lf 11476942986) (lf 11476942986)) (node (lf 1080987069898670284) (lf 6272559594774731063308) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 811091)) (node (node (lf 117108257235077) (lf 918839886428602432) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 8855401024664405458996) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 7453340371076686266388) (lf 53332287348761) (lf 53332287348761)) (lf 3211535)) (node (node (lf 10404098780955983101962) (lf 126453166194790) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4228341791) (lf 126456722931776) (lf 4228341791) (lf 4228341791)) (node (lf 123710025113761) (lf 8191210143922015158310) (lf 123710025113761) (lf 123710025113761)) (lf 3260743))) (node (node (node (lf 11074117765) (lf 774702707851493400) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 10469457948) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 1071971068376105040) (lf 44535388872717) (lf 44535388872717)) (lf 7584194637)) (node (node (lf 2214731789) (lf 864790093561856052) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 8855355984270085161004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728707) (lf 5903651734897633214476) (lf 1728707) (lf 1728707)) (lf 8121147479)) (node (node (lf 84022336846697872777953286) (lf 14362402902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 8486367065097252634678) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026649) (lf 8191102048734865047574) (lf 136903762026649) (lf 136903762026649)) (lf 3522845)) (node (node (lf 121506572230797) (lf 7527046284777389129752) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691323553) (lf 1080969471202246720) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 7969849217236121141290) (lf 15504007331) (lf 15504007331)) (lf 3391829))) (node (node (node (lf 1188959098322862084) (lf 1008889888475185176) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 88859811120685952352403462) (lf 8855401011470265925660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 8191029983444245594120) (lf 5436465227) (lf 5436465227)) (lf 7449927759)) (node (node (lf 11879587985) (lf 100064886734902) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 7896026217641687826484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 6494019602851450667020) (lf 52232775721031) (lf 52232775721031)) (lf 8121147481)) (node (node (lf 1677910037) (lf 16644137080) (lf 1677910037) (lf 1677910037)) (node (lf 1405158271735988248) (lf 8486457137089800208438) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1843421) (lf 7010483408616565243930) (lf 1843421) (lf 1843421)) (lf 3195179)) (node (node (lf 6375596055) (lf 864774695634288664) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 126458199326806) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 8560289158177139441734) (lf 56631493189671) (lf 56631493189671)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 1008911880453062808) (lf 9150539907251877609496) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12027736550504384708614) (lf 8855401042256591503444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9076870067985174806694)) (node (node (lf 80999653353768227677749252) (lf 954848892238331932) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127555161325704) (lf 7896026213243641315372) (lf 127555161325704) (lf 127555161325704)) (node (lf 1712209) (lf 8191246156226359771144) (lf 1712209) (lf 1712209)) (lf 13577312604388730732592)) (node (node (lf 46732801155093) (lf 1138746) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 7010456383720266088468) (lf 135804116066455) (lf 135804116066455)) (lf 3350935)) (node (node (lf 88520954912905) (lf 1035945571099918422) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094074925) (lf 112157300195386) (lf 4094074925) (lf 4094074925)) (node (lf 123160269340878) (lf 8560262115688654241824) (lf 123160269340878) (lf 123160269340878)) (lf 3522875))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 810733698726395932) (lf 15235080355) (lf 15235080355)) (node (lf 12175328513094859710474) (lf 1080990361923174502) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16712081641)) (node (node (lf 385055) (lf 954857688062918700) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 8855301941074556616748) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 7305577262904345001996) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023635)) (node (node (lf 117110136348821) (lf 1008911876090232839) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148048020) (lf 9150666023434607001652) (lf 12148048020) (lf 12148048020)) (node (lf 66526426865689) (lf 7674755343157132083220) (lf 66526426865689) (lf 66526426865689)) (lf 3326223)) (node (node (lf 1286173) (lf 131950724382826) (lf 1286173) (lf 1286173)) (node (lf 1573055) (lf 7822338327135587500096) (lf 1573055) (lf 1573055)) (node (lf 123709622460577) (lf 8781559997477323096102) (lf 123709622460577) (lf 123709622460577)) (lf 3195211))) (node (node (node (lf 13221798021) (lf 819738704125280280) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 105563585773596) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082885) (lf 6124949611188743929864) (lf 114912724082885) (lf 114912724082885)) (lf 16175177933)) (node (node (lf 3288473609) (lf 12080734260) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 8855401020266358947884) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623764) (lf 7453178237092054122508) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 974903)) (node (node (lf 84023517546408279781031942) (lf 15033491552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107986125593821334) (lf 116560447045686) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117012018962530456) (lf 8781415873493153955862) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3277089)) (node (node (lf 990879889489084564) (lf 6715425574329711493144) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624206496) (lf 123158993305676) (lf 106115624206496) (lf 106115624206496)) (node (lf 15637979301) (lf 8560262121186212380714) (lf 15637979301) (lf 15637979301)) (lf 3359063))) (node (node (node (lf 10268778629) (lf 83572212711448) (lf 10268778629) (lf 10268778629)) (node (lf 127005875298467) (lf 6715425585324827770924) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 6125039683181291503624) (lf 5302214727) (lf 5302214727)) (lf 131957436235982)) (node (node (lf 1204243) (lf 12214951990) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678096) (lf 12080070708) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65427317907527) (lf 7969786150348663422988) (lf 65427317907527) (lf 65427317907527)) (lf 16712122584)) (node (node (lf 1677910025) (lf 1035940073810214988) (lf 1677910025) (lf 1677910025)) (node (lf 34638710399003) (lf 8855401025763917086774) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305045) (lf 6494019610548032061466) (lf 15101305045) (lf 15101305045)) (lf 3211569)) (node (node (lf 53328528777241) (lf 7896071238244798824472) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 126458870415456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 8781650092559614853200) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309929))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (node (lf 88521223381137) (lf 123155503644696) (lf 88521223381137) (lf 88521223381137)) (node (lf 14295802051) (lf 131956831289446) (lf 14295802051) (lf 14295802051)) (lf 131407143526567)) (node (node (lf 221195) (lf 774704907143184412) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 7896017206044386557996) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 7453232278088559411208) (lf 7449862223) (lf 7449862223)) (lf 16040902862)) (node (node (lf 12013707411) (lf 963870385144250422) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 1116991671687921716) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881991) (lf 8191327223218675843084) (lf 122610110881991) (lf 122610110881991)) (lf 208914994790460)) (node (node (lf 5972893717) (lf 963886877818667092) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 12885426234) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832738461) (lf 7969930273233320935450) (lf 14832738461) (lf 14832738461)) (lf 3391797))) (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 9150666008041444212760) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 9150666041026793046100) (lf 127008023044291) (lf 127008023044291)) (lf 1621361844068098150)) (node (node (lf 112711552835717) (lf 85771235967004) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 918828887084318764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220432) (lf 8781623031379431981064) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132506789224625)) (node (node (lf 99516339626131) (lf 9329000506) (lf 99516339626131) (lf 99516339626131)) (node (lf 819754100241744018) (lf 918833287144243252) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9076798002144061472918) (lf 7010483405318030360596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227913)) (node (node (lf 7969714099905612644488) (lf 1117010364392734806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356244535) (lf 131948912394298) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 8781587017975575740452) (lf 53332287299617) (lf 53332287299617)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 1315079681447600162) (lf 819740897981153308) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 927853687049044106) (lf 765688910319009804) (lf 927853687049044106) (lf 927853687049044106)) (lf 13355938164705535475754)) (node (node (lf 1187975) (lf 1035922481624170540) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 123156845821996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 8559955859918876213260) (lf 14430150867) (lf 14430150867)) (lf 135255098540210)) (node (node (lf 7822230218758660702340) (lf 1080969471201902599) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691307031) (lf 100062672142390) (lf 3691307031) (lf 3691307031)) (node (lf 136903762043093) (lf 8781343815899115896854) (lf 136903762043093) (lf 136903762043093)) (lf 3293463)) (node (node (lf 10478020867438799962132) (lf 702645108646051864) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362592305) (lf 8855392024062220468288) (lf 4362592305) (lf 4362592305)) (node (lf 1013430876934635680) (lf 8781650069469870669862) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3457357))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 123155772080156) (lf 11611185285) (lf 11611185285)) (node (lf 114912724033677) (lf 7969660047360073564168) (lf 114912724033677) (lf 114912724033677)) (lf 1957999)) (node (node (lf 9731940489) (lf 963869285632622644) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 1116987273641803820) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 7010483400919983849484) (lf 121510330671253) (lf 121510330671253)) (lf 16712130743)) (node (node (lf 819738705199775878) (lf 15436177510) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362526745) (lf 131953610063926) (lf 4362526745) (lf 4362526745)) (node (lf 14967005339) (lf 7969930271034297679894) (lf 14967005339) (lf 14967005339)) (lf 3162407)) (node (node (lf 2214846487) (lf 9150395792063801491480) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 117661971955796) (lf 5033746499) (lf 5033746499)) (node (lf 129757942939812) (lf 8781623053369664536624) (lf 129757942939812) (lf 129757942939812)) (lf 3162463)))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 123708011454621) (lf 136349643374616) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295801989) (lf 136355548954736) (lf 14295801989) (lf 14295801989)) (lf 131407143297191)) (node (node (lf 1269899) (lf 819740903416971292) (lf 1269899) (lf 1269899)) (node (lf 15637815461) (lf 8855247897879028072492) (lf 15637815461) (lf 15637815461)) (node (lf 16040730831) (lf 7305676339897124077576) (lf 16040730831) (lf 16040730831)) (lf 62129856716849)) (node (node (lf 14161207443) (lf 100064887128118) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 8265006135112823734324) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 5682272796012252938260) (lf 119311441649815) (lf 119311441649815)) (lf 210014640652382)) (node (node (lf 5972893705) (lf 116557561544788) (lf 5972893705) (lf 5972893705)) (node (lf 4362575931) (lf 14227767354) (lf 4362575931) (lf 4362575931)) (node (lf 53332690001951) (lf 6272631663363885400096) (lf 53332690001951) (lf 53332690001951)) (lf 3211577))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 6644097059) (lf 94568469331996) (lf 6644097059) (lf 6644097059)) (node (lf 1035945575395639430) (lf 1080981565830152278) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1908967)) (node (node (lf 7527046280383705464964) (lf 810742500255236140) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94569476931722) (lf 94565114003500) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353741) (lf 5903624713299868942348) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367650955440)) (node (node (lf 99516339658901) (lf 12886007872) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074901) (lf 8855392017465150701620) (lf 4094074901) (lf 4094074901)) (node (lf 66526426882133) (lf 8781397857995132813332) (lf 66526426882133) (lf 66526426882133)) (lf 3195149)) (node (node (lf 972865490711117960) (lf 1080987065200279648) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362592287) (lf 116561118134336) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401054597152) (lf 7010528451209908797478) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 136348770959367) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 819740901202378780) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 855768599447978010) (lf 44535388921869) (lf 44535388921869)) (lf 7584194667)) (node (node (lf 113259362467974) (lf 819754097288069172) (lf 113259362467974) (lf 113259362467974)) (node (lf 97318390243469) (lf 136350985551916) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761491) (lf 6272568601973985820684) (lf 1761491) (lf 1761491)) (lf 2023543)) (node (node (lf 30238650343447) (lf 14228185172) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 7822284278442500816950) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043033) (lf 8781370837496880168982) (lf 136903762043033) (lf 136903762043033)) (lf 3391773)) (node (node (lf 88521223397525) (lf 6641602569237720039448) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362575905) (lf 963875880487796800) (lf 4362575905) (lf 4362575905)) (node (lf 1859779) (lf 8781442906086034505770) (lf 1859779) (lf 1859779)) (lf 3244369))) (node (node (node (lf 1122313) (lf 963853892201398296) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 8855392004271011168284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 7453160220494521352200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584211023)) (node (node (lf 10805715081) (lf 1080962875944468532) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 100067638165556) (lf 7449600047) (lf 7449600047)) (node (lf 990909030104334484) (lf 6272631652368769122316) (lf 990909030104334484) (lf 990909030104334484)) (lf 1117028512710705334)) (node (node (lf 963870385950048390) (lf 16107044875) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120705077) (lf 8855355989767643299894) (lf 8120705077) (lf 8120705077)) (node (lf 122060556288154) (lf 8781623039076013375510) (lf 122060556288154) (lf 122060556288154)) (lf 3309863)) (node (node (lf 4228112411) (lf 7822239225953552613400) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 131955623329876) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 8781560015069509140550) (lf 61029942616103) (lf 61029942616103)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 918817893981454360) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687948871) (lf 1080976068272013388) (lf 56630687948871) (lf 56630687948871)) (lf 8781695141208057757862)) (node (node (lf 42334217707533) (lf 10470121500) (lf 42334217707533) (lf 42334217707533)) (node (lf 127555161342116) (lf 100067101294636) (lf 127555161342116) (lf 127555161342116)) (node (lf 14966972615) (lf 7969849198544423469064) (lf 14966972615) (lf 14966972615)) (lf 13577312605488510992432)) (node (node (lf 1220629) (lf 1116992772475125814) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 8191029990041315360788) (lf 135804653068487) (lf 135804653068487)) (lf 3195139)) (node (node (lf 88520954929289) (lf 1117009265149542484) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362575925) (lf 16107044922) (lf 4362575925) (lf 4362575925)) (node (lf 15101321423) (lf 7969849211738563002400) (lf 15101321423) (lf 15101321423)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 8855211860285916020764) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 9150621011627589025888) (lf 58829174317131) (lf 58829174317131)) (lf 16712081641)) (node (node (lf 385041) (lf 11543830572) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 7527136367765052981292) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 6493920523659648335884) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 679987)) (node (node (lf 117110136316053) (lf 954868683447631936) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148162724) (lf 8855446060660679245876) (lf 12148162724) (lf 12148162724)) (node (lf 66526426882073) (lf 7969849205141493235732) (lf 66526426882073) (lf 66526426882073)) (lf 3244303)) (node (node (lf 10404224882845061103626) (lf 1080990363735162982) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96111964126363120197550110) (lf 12885770304) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709890961617) (lf 8781505954281794551846) (lf 123709890961617) (lf 123709890961617)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 774702708119928856) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 954848888547131420) (lf 12148056227) (lf 12148056227)) (node (lf 12249124497688531386380) (lf 5460866824533992112136) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7584194605)) (node (node (lf 3288473613) (lf 864790093830291508) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 9150503889449974857772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728659) (lf 6051225687487578062860) (lf 1728659) (lf 1728659)) (lf 8121147447)) (node (node (lf 84023517438318590189256710) (lf 14362001419) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855784546461073558) (lf 8855301946572114755638) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930329) (lf 6494019608349008805910) (lf 136904298930329) (lf 136904298930329)) (lf 3178785)) (node (node (lf 88521223348365) (lf 7822194189957278826520) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624206496) (lf 9150666030031676768320) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906660517) (lf 8781505956480817807402) (lf 15906660517) (lf 15906660517)) (lf 3424597))) (node (node (node (lf 1188963496369373188) (lf 1008889885857349643) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12282290339) (lf 9150620974244193681436) (lf 12282290339) (lf 12282290339)) (node (lf 5436465223) (lf 5903651732698609958920) (lf 5436465223) (lf 5436465223)) (lf 7449927727)) (node (node (lf 14027071633) (lf 864791193073483830) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678124) (lf 8264961099116549947444) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232775720983) (lf 7010528436916257636364) (lf 52232775720983) (lf 52232775720983)) (lf 8121032793)) (node (node (lf 18143619768329) (lf 954875280517398604) (lf 18143619768329) (lf 18143619768329)) (node (lf 1405189058732671000) (lf 8855392018564662329398) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1810645) (lf 7453205266386399789082) (lf 1810645) (lf 1810645)) (lf 3309867)) (node (node (lf 6375858207) (lf 10201022488) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 14362165334) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 8781650087062056714310) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 1335429) (lf 1335429)) (node (lf 1008911880453062800) (lf 963853890255241240) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736550504854511622) (lf 8855446078252865290324) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1908841)) (node (node (lf 81000833945388945089052676) (lf 963856091224653852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 819749697295401004) (lf 1400875) (lf 1400875)) (node (lf 53331750412365) (lf 8781541966586139164680) (lf 53331750412365) (lf 53331750412365)) (lf 132507192074449)) (node (node (lf 46732801187861) (lf 112159514787898) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 126455917625396) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571270) (lf 7453178241490100633620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3482023)) (node (node (lf 119307817394325) (lf 1035945571368353878) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074909) (lf 1035944469373550650) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 7969759141945038684196) (lf 1843297) (lf 1843297)) (lf 3277117))) (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 7084360458003596869660) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 1117019159479009382) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 59930564976683)) (node (node (lf 647199) (lf 954857688331354156) (lf 647199) (lf 647199)) (node (lf 33538124898341) (lf 9150449846254446313516) (lf 33538124898341) (lf 33538124898341)) (node (lf 1080987069898653840) (lf 7453151215494289850380) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2023603)) (node (node (lf 117110136283269) (lf 1008911876090232843) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 864791188308705334) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 7969903248337021779988) (lf 66526963769369) (lf 66526963769369)) (lf 3162391)) (node (node (lf 18143888236565) (lf 136348770959466) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466742) (lf 918839884214009920) (lf 12886466742) (lf 12886466742)) (node (lf 1013431976714764496) (lf 8191291208715307974694) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3244363))) (node (node (node (lf 73735) (lf 819738704393715736) (lf 73735) (lf 73735)) (node (lf 1482917) (lf 7822284264148849655836) (lf 1482917) (lf 1482917)) (node (lf 114912724082829) (lf 7010393326728413020168) (lf 114912724082829) (lf 114912724082829)) (lf 16175177901)) (node (node (lf 5435957257) (lf 918833289358835764) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 9150548925446248644652) (lf 3288719399) (lf 3288719399)) (node (lf 12544308434414017740820) (lf 7969687071156861091852) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7986798647)) (node (node (lf 100615582834835) (lf 15033171979) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220062870) (lf 117659958689846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117015867454570648) (lf 7969849206241004863510) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293473)) (node (node (lf 990879889489084556) (lf 810731499703140376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953452704) (lf 126457528238156) (lf 12953452704) (lf 12953452704)) (node (lf 129757943185604) (lf 8781623050071129653290) (lf 129757943185604) (lf 129757943185604)) (lf 3408215))) (node (node (node (lf 10268844169) (lf 1080947482513244184) (lf 10268844169) (lf 10268844169)) (node (lf 1035927981061849222) (lf 7084360466799689891884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 7674566185375712411656) (lf 6375989323) (lf 6375989323)) (lf 16108085478)) (node (node (lf 1543675923) (lf 918834388870463542) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333661712) (lf 918833285130829876) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232641372183) (lf 8781442889593360089100) (lf 52232641372183) (lf 52232641372183)) (lf 136905708339416)) (node (node (lf 48929945346057) (lf 112159515033676) (lf 48929945346057) (lf 48929945346057)) (node (lf 33539064422427) (lf 8486511180285328752694) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305037) (lf 7969759136447480545306) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 53330676293661) (lf 8486367048604578218008) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 15033253984) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 8781695132953935151192) (lf 131407277777095) (lf 131407277777095)) (lf 3342697))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (node (lf 106113677893785) (lf 126454038577176) (lf 106113677893785) (lf 106113677893785)) (node (lf 14295867589) (lf 136354877866086) (lf 14295867589) (lf 14295867589)) (lf 127008828350631)) (node (node (lf 352267) (lf 810733703893778460) (lf 352267) (lf 352267)) (node (lf 15637815463) (lf 8264952087519248678956) (lf 15637815463) (lf 15637815463)) (node (lf 14027448523) (lf 8191102041038283653128) (lf 14027448523) (lf 14027448523)) (lf 1974385)) (node (node (lf 14161191059) (lf 1008906381418037302) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 105565196386356) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 8560262104693537964044) (lf 135804653084887) (lf 135804653084887)) (lf 1941725)) (node (node (lf 2214797321) (lf 1008922873824018516) (lf 2214797321) (lf 2214797321)) (node (lf 11584834534455804051498) (lf 954868679756480570) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1826911) (lf 8191327230915257237530) (lf 1826911) (lf 1826911)) (lf 3424565))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 3422855203) (lf 6641602571436743295004) (lf 3422855203) (lf 3422855203)) (node (lf 127008023109831) (lf 8855446079352376918102) (lf 127008023109831) (lf 127008023109831)) (lf 197920146980969)) (node (node (lf 112711552966797) (lf 1080949681804935196) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 954857684640153644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771728) (lf 8560289124092278980616) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1085498367919587536)) (node (node (lf 117108525670547) (lf 131950724382778) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 8855355988668131672116) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 7453205263087864905748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 972865490711134356) (lf 1117010364661170262) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356244527) (lf 136347495776314) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315920) (lf 8191327236412815376420) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 1315075282931302404) (lf 7084369465202851627036) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1679437) (lf 855760902866583564) (lf 1679437) (lf 1679437)) (lf 13355938164705535279146)) (node (node (lf 1695889) (lf 94567328989228) (lf 1695889) (lf 1695889)) (node (lf 90673421238057828838834188) (lf 126455380754476) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1745107) (lf 8781316788803793485836) (lf 1745107) (lf 1745107)) (lf 991349)) (node (node (lf 7822230220957683957892) (lf 1080969473014235200) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 1116992771199549494) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 6272613643467817746454) (lf 119311441764505) (lf 119311441764505)) (lf 3162395)) (node (node (lf 10478020867438799962124) (lf 85772107743256) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362592289) (lf 9150539929242110165056) (lf 4362592289) (lf 4362592289)) (node (lf 1859683) (lf 7010555475006696325162) (lf 1859683) (lf 1859683)) (lf 3490125))) (node (node (node (lf 1237127) (lf 10201686040) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 126454307012636) (lf 12148056197) (lf 12148056197)) (node (lf 8707854109071898132676) (lf 5682272789415183171592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856929895)) (node (node (lf 10805715085) (lf 1008905281906409524) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 9150666019036560490540) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573217476) (lf 7453205258689818394636) (lf 990910679573217476) (lf 990910679573217476)) (lf 16577781975)) (node (node (lf 963853893275631750) (lf 1138794) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120705079) (lf 136351656640566) (lf 8120705079) (lf 8120705079)) (node (lf 14966939803) (lf 8191291199919214952470) (lf 14966939803) (lf 14966939803)) (lf 3211559)) (node (node (lf 4228128799) (lf 819738698957897752) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 123159530176596) (lf 5570617411) (lf 5570617411)) (node (lf 1892455) (lf 7969903271426765963326) (lf 1892455) (lf 1892455)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 106113677861009) (lf 7822338305145354944536) (lf 106113677861009) (lf 106113677861009)) (node (lf 954875284410613892) (lf 8855392030659290234956) (lf 954875284410613892) (lf 954875284410613892)) (lf 135805189808295)) (node (node (lf 1400971) (lf 85771235573788) (lf 1400971) (lf 1400971)) (node (lf 15637717129) (lf 9150395803058917769260) (lf 15637717129) (lf 15637717129)) (node (lf 13893198023) (lf 7010555456314998652936) (lf 13893198023) (lf 13893198023)) (lf 62129722695761)) (node (node (lf 12013756563) (lf 1080963975187660854) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 8486367063997741006900) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 5903633724897170210836) (lf 122609976631495) (lf 122609976631495)) (lf 210014640652350)) (node (node (lf 88520954929301) (lf 1080980467862077524) (lf 88520954929301) (lf 88520954929301)) (node (lf 4094124085) (lf 14362001466) (lf 4094124085) (lf 4094124085)) (node (lf 6510338079) (lf 7453250305681208459296) (lf 6510338079) (lf 6510338079)) (lf 3227961))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 7822194192156302082076) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575865442438) (lf 1117010363385987158) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 136905372803303)) (node (node (lf 7527046286980976582794) (lf 819749699509993516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11544125578) (lf 1080958476085575724) (lf 11544125578) (lf 11544125578)) (node (lf 132505178579089) (lf 6051198665889813790732) (lf 132505178579089) (lf 132505178579089)) (lf 1085497268139327664)) (node (node (lf 117108525703317) (lf 12885426187) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557072917) (lf 9150539922645040398388) (lf 3557072917) (lf 3557072917)) (node (lf 48934106603545) (lf 7969759133148945661972) (lf 48934106603545) (lf 48934106603545)) (lf 3244301)) (node (node (lf 1269787) (lf 1117015861950873696) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 117660629778496) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179345) (lf 7969759143044550311974) (lf 123710025179345) (lf 123710025179345)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 702645113813434392) (lf 13221568645) (lf 13221568645)) (node (lf 12148056227) (lf 8855256896282189807644) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 972881980969123902) (lf 42336231399437) (lf 42336231399437)) (lf 7315742797)) (node (node (lf 1187857) (lf 819754097556504628) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 7822338316140471222316) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 8559964867118130970636) (lf 14430134467) (lf 14430134467)) (lf 991351)) (node (node (lf 47830836387863) (lf 14228217940) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 7896071254737473241142) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930389) (lf 8781388851895389683734) (lf 136904298930389) (lf 136904298930389)) (lf 3440925)) (node (node (lf 88521223397517) (lf 774702702684110872) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362477601) (lf 8855401031261475225664) (lf 4362477601) (lf 4362477601)) (node (lf 1859747) (lf 7305766430581369323562) (lf 1859747) (lf 1859747)) (lf 3342673))) (node (node (node (lf 9739988966106397196292) (lf 963853892469833752) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 9150539909450900865052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854107422429315212) (lf 7674521149379438624776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449960551)) (node (node (lf 11879456905) (lf 1116991672695062580) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 7527091336166825705524) (lf 1450033) (lf 1450033)) (node (lf 990910679573102740) (lf 7969732107153134878732) (lf 990910679573102740) (lf 990910679573102740)) (lf 2039929)) (node (node (lf 1253401) (lf 16107266160) (lf 1253401) (lf 1253401)) (node (lf 8120606745) (lf 9150503894947532996662) (lf 8120606745) (lf 8120606745)) (node (lf 120960373571738) (lf 8560289131788860375062) (lf 120960373571738) (lf 120960373571738)) (lf 3326247)) (node (node (lf 6375596059) (lf 8264961083723387158552) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 136353669906516) (lf 14161584323) (lf 14161584323)) (node (lf 65427989127239) (lf 8191291226307494019142) (lf 65427989127239) (lf 65427989127239)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 864779649611399312) (lf 9150503878454858579992) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 12027664488512300269574) (lf 1117004865827848268) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076843046387410583718)) (node (node (lf 42333143932933) (lf 918820095219302428) (lf 42333143932933) (lf 42333143932933)) (node (lf 127554490237064) (lf 7527091331768779194412) (lf 127554490237064) (lf 127554490237064)) (node (lf 16040714439) (lf 8781505937789120135176) (lf 16040714439) (lf 16040714439)) (lf 13577312605488510795824)) (node (node (lf 29139004497941) (lf 105562444922938) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 116560312827956) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 8781325800401094754324) (lf 122609976533143) (lf 122609976533143)) (lf 3252619)) (node (node (lf 119307817394327) (lf 1008923973335646294) (lf 119307817394327) (lf 119307817394327)) (node (lf 4362575917) (lf 16643981370) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162959) (lf 8781505950983259668512) (lf 123710025162959) (lf 123710025162959)) (lf 3391803))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 9150359765465805717532) (lf 11476983971) (lf 11476983971)) (node (lf 12175202411205714526218) (lf 1117015860944126048) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1974505)) (node (node (lf 647185) (lf 11543863340) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 7822284272944942678060) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 7010429357724455305228) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 13651122103079349665842)) (node (node (lf 99516339626117) (lf 963875882433953856) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148162708) (lf 9150593965840568942644) (lf 12148162708) (lf 12148162708)) (node (lf 66526963769429) (lf 7969885233938512265236) (lf 66526963769429) (lf 66526963769429)) (lf 3260687)) (node (node (lf 10537361555) (lf 1117019160485757030) (lf 10537361555) (lf 10537361555)) (node (lf 12886466742) (lf 131954281152576) (lf 12886466742) (lf 12886466742)) (node (lf 123709890961569) (lf 7453376409769309945894) (lf 123709890961569) (lf 123709890961569)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 810731504870522904) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 85769020981276) (lf 12148121765) (lf 12148121765)) (node (lf 12249124496039062568972) (lf 5534653800828964536328) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7315497005)) (node (node (lf 5435957261) (lf 12080021511) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 954857686116761644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 6272586616372495335436) (lf 1744981) (lf 1744981)) (lf 974951)) (node (node (lf 84023517546404981246148614) (lf 14362435670) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220161190) (lf 9150449851752004452406) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454570708) (lf 7010528442413815775254) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211553)) (node (node (lf 121506840682645) (lf 774702705905336344) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953567408) (lf 116561923440716) (lf 12953567408) (lf 12953567408)) (node (lf 15235326117) (lf 8781587021274110623786) (lf 15235326117) (lf 15235326117)) (lf 3490133))) (node (node (node (lf 1188963496839159814) (lf 1035911486239457304) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15503515811) (lf 1080949679992946716) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 7010456377123196321800) (lf 6376005711) (lf 6376005711)) (lf 110620845065368920025317422)) (node (node (lf 14027202705) (lf 864791193341919286) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 8486322028001467220020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 7969759128750899150860) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466164312)) (node (node (lf 2214797335) (lf 963882479772155980) (lf 2214797335) (lf 2214797335)) (node (lf 1405189058732654616) (lf 9150539923744552026166) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 1810637) (lf 7969714100451206758426) (lf 1810637) (lf 1810637)) (lf 3457325)) (node (node (lf 1318945) (lf 1116976278525132824) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 131955757547606) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 8560262142076933308496) (lf 65427854647335) (lf 65427854647335)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 1008911880453030032) (lf 9150620972045170425880) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217821735768159698950) (lf 9150621005030519259220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66528037642343)) (node (node (lf 95118293082253) (lf 963856091493089308) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 8855256905078282829868) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192783) (lf 8191291192222633558024) (lf 62128917192783) (lf 62128917192783)) (lf 132507192074417)) (node (node (lf 86321931657363) (lf 116557292929082) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 12080463924) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 7969687075554907602964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3514795)) (node (node (lf 119307280490633) (lf 117657073172566) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 1080980466318344250) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 7969786163542802956324) (lf 53332690018385) (lf 53332690018385)) (lf 3277119))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 98966515908636) (lf 15235113123) (lf 15235113123)) (node (lf 13893214411) (lf 9150666050922397696102) (lf 13893214411) (lf 13893214411)) (lf 61030076604459)) (node (node (lf 647215) (lf 963864887317676076) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 7674512144379207122956) (lf 1728595) (lf 1728595)) (lf 1859795)) (node (node (lf 6641530511650192507012) (lf 1008911878976176192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228309043) (lf 12214288438) (lf 4228309043) (lf 4228309043)) (node (lf 12691792317210438565912) (lf 8781587009179482718228) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3211543)) (node (node (lf 18143888236557) (lf 1117024658312331376) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564854) (lf 8855355995265201438784) (lf 1564854) (lf 1564854)) (node (lf 1013431976714764448) (lf 8191327237512327004198) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342667))) (node (node (node (lf 188423) (lf 83571943882776) (lf 188423) (lf 188423)) (node (lf 1351813) (lf 9150449837458353291292) (lf 1351813) (lf 1351813)) (node (lf 130305886871749) (lf 5534689829625983565832) (lf 130305886871749) (lf 130305886871749)) (lf 1941709)) (node (node (lf 3288604689) (lf 954862086109429812) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 1035922479409578028) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486509076) (lf 6051252709085342334988) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 7986667575)) (node (node (lf 118207768879251) (lf 15033524320) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362526773) (lf 123157516910646) (lf 4362526773) (lf 4362526773)) (node (lf 1117015867454554264) (lf 8191210135125922136086) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3326241)) (node (node (lf 990878240020267148) (lf 98966247473176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 13691076684) (lf 1597507) (lf 1597507)) (node (lf 129757943185572) (lf 7969849220534656024624) (lf 129757943185572) (lf 129757943185572)) (lf 3424599))) (node (node (node (lf 684626317392527492) (lf 1080947482781679640) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637157) (lf 98967589650476) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 7969714090555602108424) (lf 7449731147) (lf 7449731147)) (lf 131957436235982)) (node (node (lf 1812127763) (lf 954863185621057590) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1008905279020417076) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151174) (lf 7453340366678639755276) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712007896)) (node (node (lf 5972893719) (lf 1080976070084001868) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115755) (lf 9150593966940080570422) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101304989) (lf 7453340374375221149722) (lf 15101304989) (lf 15101304989)) (lf 3260721)) (node (node (lf 87045020344130017658339344) (lf 112160387203096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1459208065340948484) (lf 131956428636256) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 131407277777063) (lf 8781695136252470034526) (lf 131407277777063) (lf 131407277777063)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p32205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11cc77b4f6581ee3ba27b1c0f71ec3122c0664f5f805203327aec05d1d7d3d6e34684a49eb316c42914f578f5a1c8238cc05d01121c6476e4f1180d23c42789cf1304050e061f283809d4f3a9c0604e9985c63a627aac0f71ea51eee41787ba9ea7023c0664f5181e603327a7c34104e53d3602e80c10e6220b43908073000a3a6a764c30b0d5d1ec60608ec902a91cd606087310e6a20b440f87210f6201c400384169e8303043988735105a207c39087b11e82105a33dc5e70cf53d2e1a783be9e93150c2074b99973619bc5cc4f4780d203327a2c82f0f560ffa03bc0771dfa080a7a1c05d1e83001c0394f3f8b3a129a79ec3470ed93cee1a782989e73036c23d87169dbb11cc02e8edc9e6f017420c4f3581821cc441687c909493cce04880cc8e771cec0604f3181821cc4416872100e53cbe02e817502a90e0631f843c86f70e041bd8e189c5f168c717471780ba1c5a78ac1751e293cb639880c09e570304398882d0ef20f3c17d4e9b9d3609b2794c17b0ed9206e41a881b0d6d3c9e18586809e4301747904f258e4a1df2749ce9300ed3c8e02e80769e4300f40374ed382ea036416e876c9d8f0f2417d4ea38b46129a3b6c05d1d661f9c3b6826b001e00147514eb380ba1ca43a28ed29d4f3b1c138479f90121e7a38ac0c11d4e080a00ac01501823acc38a47758fce1dd278ec2311e393c7e033850902cd1ede3d187b68e671ccc0604e2f8182129c71787309d7b023c75e4f1d811e0b2c1584f1b9dfa07fa78cc05d01a2026c038872f8e4a1cba152c08705493c5e4218797906a1e5a78ac05d01b207940ff81531e273b343ac4f118c0210ba776c08b01d20b347764f0f83ee0f62786c705104620d44194f0b87460f6238fc71f0fad209641388248e731ce40604f098fc21fc442447d3906a1f4a783c12d066d3c1624b86809e071b642c58710906320c43824f018d3a1a0241fc841107e39e277fc48d01991c6e072871a8ee320b43b84769903e1da277ec7590e4b207c3924efb82ea07fa77cc05f01823b240ad4ef781c603023cac8410f293b4607a85bb043d1dce3b98ed105ed1cb6417872c9deb3a5417b4e198d6e1c1470c88189de73bbc3884ef18d8e39e4777c7051c3220fa41bc8370e093bb602980a89dd720bc3b94ee989120332763cec70ed13b9e10683dc9dbf018476f4ed98c6e1aa2761c6691db11d9612c82d28e37022c02480a88e331edc060871b0e751c4e3b2876d0e261c6439087b51d853b9639a80c08e2f030439887350e261c5c39087b11d873b0c0394ee3903e1ec2770c76d0fce1ed276fc22904d93b761f284189db70f9427e841e9db32b843378ae29daf05ec75f4e4b8096392a76ac0ff1d891d0602f80db02f6030439887350e261c5c39087411da701bc001815285f30be40604ed1905e1dea767c091090e0332762cec501813b3640f87409d97037c1e78e969d931d04763c81f0e693b1639b8e4702a50be639c82f90f031c643c04ec3800e106239ec82d0e793b0602f803d01b205d475fc06f1d27030474987208e9720243a54ebd846e0aca75dc33d07713a7e74f87649d7307ac0a9407f80ca01fa75bc3cf05e53ad641687648e9320bc3a447ad905a1eb2759c82f0e653ac61e983ba9d5f0cf41df42018e261d541004ead81be3aae0ff8ea981823a9e74987549d4b04040b247438e8620243b54ea382a601bc750c73d1d3f20b439042af811e0aba74ec7190ed9200641a88009d371db406087190e713a66114826a9d2f0bcc74ac0c10ef23a4e41687309d230a341ee4e8f8c721be240ac6950e3b1c7440a4e8d8b0e1702745c6cf0e1e383e70786f69d13126c2334e8784ba0cd2742c6a90d5e3a0e24686849d0316042734e7f847208ec362471f8e3e20aa73ec07d035507ee0fd85a89cf705841ad4e798d9e1c423c2c8350f0939de0968e7586360cda734c7050b5639a44194e738dca1bea735ce6b0b5139c611980349cdf1b8c2a686fa9cdb1b6c3884e6b8fa639a641a87ea9ccf13142a38e658b0604bc2744e63826a0cda730c5770e111d3e3a787d5904e1f52317c62f1cbf1b8437c4e5d841a171272dc7d10fb721043ed4787904e1e1a187c30f019939663868693107e21044074e578b4e12f641288270fd912ce25980c7097939562ee870709cd394e00d8031081d0ab604782310559394628b850f0225393e2be82189c9b01ac21586e70851392e03280ed033601fa724c7b31c8f20243a142358192032c01a4233846608d4362451f8dce147c035848f08553916035848f085138ee03280f51c75390e3538e41893203326a0c57d08d934e635c86bf0a4134566a08d1509ee34e271fc6e10df938f607680651c77068403f47e5905a1f9271cc18f1c6f04040a04e35818a0872719c5b31c63122c25d4e2f905a1f22292c5250d76147a2dcc5b90e1138b612e85e49c571224714c06b07d610aa713c4890975389603280f100fd388e24484289c43133c26886c31c3f0cd470ec26704aa00d270dc5850e1138664208830855708dc1554e178e0a1ddc40b88389c2b15f43844e138d861aec13c835a9c2318347034e0f90423836420883e984f383460e852d184d383629885371835382e26484cb0069382618c83a5071a0e1a703c23704f938165d785311761380e5ae8e018a622d7a37bc6c70ded) (ReplayFast.packedGroup 6 0x414e08a90518d92413e82184dea09b1964357504b81d602b2824c3ed081d411e31a86fea08b1b042f150438fae20ca820c6e30df540fe2ba84c709d140f626087d309b140ee26384eca073098c19c503784c60cea81ac16120671bac29350318dd60d62817c30b0d5140b612e833a87df1afc2ef85dd00b60fbc207502b898a13a2814c31b0671409e20385e2a04b15cc3845023841a0f62810c7511065407e37581610a8e148280ec5cf0069406e3ea84daa0330c2c1ee47ab8f561f2a80bc4a10ca611527eec5cf1fb940563ff8830a027131c2b450118cb21c22807c30507b9403631a86f8a01720c418b879507153c3678686f6a00f0c5c1c540838112020c8034803904a200a804c2ff07ad401e2508454a00b07dc1ed50038fd63c3c2d45001891612c40664fff80c21ed47718e9d1dca002c136472d8aee15ba2fdc5fb0fea1ada04dc1ff0e5a026a7fec055015533e606e80d101b633e27fdc3e51ff310647fbcf5700e53fd607a8f609fe7017c27e88271c92056a7f8c0db00e50ed616f83c90e721e841da4fef8afe07826bfc03f083234ce7ab807099ff35fc69981c119fd3fb602480aa9fd704246934fe98b3213342b44fe7821206e27f2c0c70d013f8e1a181529fc30c4434f82969fbf043c0dc4fdd8b9a00d27edc4cd0ae6164c2b44fd982ca05b428481ac9faf040c0e681b88ee71bd43124609856e08943b946038c0618243624fd58b061c221fac3f707ea1b127e9c7b7082d3f4674f826c9f9f3cb42074fcd891210aa7e5c58303b93f2626284e69f8f088c7908e9f04d53f1624b842a9f373e6c1374ea586360cd2397c5851d49027601c845300e21cbc04e4fc38e561f3c2534fc1868a3a627c3c2e30452021c0308ee50ed23e1a7dfc06701991a8e35187089f7b034401c80709f7716043844fb98e461d8412341b1870607b40d84fb78cb6386a7dac1410292041419a4fb381de01fa7d8c65b0e113ebe080816c9f5b016c2074fab80ce3bfa7d4c5e708551d5e0b3803108511cb639687569f4f006c03f4fa59f1e0e1a7d1c26d002610627d0c4990d053e7e1f584289f3b0cf41384f9b9dc210727ccc74304e13bf677e8f2286e70dcc74c4f97868a3ae26a0c65f1a813e5628b84289f27122425a4f918d421c227c7c79510613e361f5850508513e2e1f5840e9f1313f40ad4f879d7609aa7c2c72500e53e0e24b8e289f0304040b243738ed61e441b94f7f892e03323b9c2db0ee60a9a7bec7690f993dee1a28e990e863ae27bcc73d1d713d961e083b69e731c947914f3781d611940564f2f830601c239bc04d0e6d3cb61f883ef0d893c660388ea11d713b6e777870c9da720cc763c7ef0b4d3b0607a84b49d4f013403f4ea382ea3ae21aec2b51ee50d561aa86bd06b93a6e77084189c9f1bd41ba407780ba01da420c0611d3520f60308ea69077012c03f483981123ce238cc47b0e311c4e0318712906b0794760451f8a3e1482417c4771d4520b616f8ec6870302241c0482788fa3b6a40fc0831e3120762c28e4e82e307940b8481780d63d92406c1e51e5d202e0f28ed2901311d479b407380ba01ca03ac05d00e901c602e8070836302140d8426b80c209aa153c087054d06ce04281b2836b02140da441b80c6106a20cc0630831026e041809a8873022421c441780c6105a20fc063083d1076031841c84df0184137427380c209ca136c06104d909c6030827082b7017c0ad415580be05520abc05f02ad056602f815882a7017c0a94437811210da21dc08908750276041809c86631b2c19844df8d92137a26ec6c909b9136e36484da8553021c154443d811210f226cc6c909b11f7e41387de8ff320d440e47c3906a1f0a3a6c8350e991fc640f87f88f1f207c3c747b9905a3cb23d4c82d0f711e9e3d487a68f371ea43cd47898f521e223a9c7a90ea51fbe3f887ee8fc31fc43f047d78fe21f5a3e3c7f10f8d1d463f88750900b205c40247f5902e1fd23e2c8170f891e76420879c8fff21043ff47a38f4620323fec7a30ff91f3e3d187ce8fcf1f9c40547fb8fce1fea3c9c7e70f250e8640483a08fc720243f1479190121e423adc8090eb51eae41787aa8ec320bc3b04705907a1c12419c83b0e0920764198704903320e438246b7903a1ada3cec8190d6d0e863ce83a080df036402e806e9eef0e0c0f682e507693a660308e989d7303fc02f8eb89e2312247884e2380d6388a713c0f11c4d38ce07a8e328163022c05840ad811602b2708c0691c211116048844484fb01a413e42b3811e0aca155c08f05550ac604782b0885701ac215416580ce05920b5c06702d505b6033816c8157022c05540a9811602a2057c08b015d05a6033816882cf019c0b341b9811a06e2216c06b085910be035842e885301ac2144e4587e639127bac04f1c79381e0348e069e370124072807e9d4b197c384406f9e3601ba0c7c067031e3a9203bc5a500ed1dde40b87769a4f019c0ca816499cf339c0df81bd1979339e67381c11a4d3dce16f80df07920bca7b8c5b104313dbe2d8821a886301ac2184f6d8b363ca6266856e8f431f9c3d04ef781b63ca23dfc3450ed91d1e3d187be8e6320b43a3420181be022477b85a504021cc20b8c0fd02e2054a7b5c15d02253da624686809ecf013c7124f4f80c23d3a39bc0ed00fd030639b80c09def)) (q (ReplayFast.packedGroup 6 0x193c4634e5b84b20b426c9c08b011e0c1416a4cff8116023467f4d818af6150c8154d1b8e0a1d4c0e44d198122022c256846c9a1b0a7c66bc08f19ae34340df81c11a45343666b808b011e32cc0de8ce299ff15fc10681dc99b321ac1b48900989b19444be4451812202342ba8450989331246268859023a21aa626c119022e2382624c8511112046c44d4c479a1a32a40df8d0e8fb3130429784da8a831b7c0a8852f0232140472d84da89731e243ec4451898e15ba020cc492192438422884b9077e00a40b2816d1cde22ac62390eb011a0f04014816502de05b42788d731a36065c6938d8118ee022c0468cd901a2010403887270f221f8c1bb811d0a81311e0148165188e0e4c48a816d0122022c04684cd1fb61cb42b889b121d626042c38cff21961b6c7798e6d089621243f785aa989312e422890e1219200a40b2816d076e346473788ab188e252c45583930186024404684cd1fb61cb46248571043a26c44c088431092161c0fe87f90fde16ac2258d929893024404684cd0ae2161c7364c478116023436486cb188e31344ca88f1038204d46244d19805205940b68e6f122912e622890c9005205940b68d190a9a12e268cd0c9005205b42288d189afb0a7c4de4d7190321c743494c4b811e02341c58c4b1f1d0b5632e82d48f3320143cc4d2f902a206268cd04109730ebc48a4451a1c243246978451219e12e46b88d7d074636148758d189afb433c1c983a30d8e361487590db1afa4334382879b07160a7c1d788ae9ae311441d190d91a4b0c2c1eb4d19805205b4048808d1a49335e045808f011a335c6b881c31a3143668648d8508a1362e40286448973114469790c9097243fc6c2c3af075223da6c1c3a511f912e60458d2f0e0e023c16a90c908a2436425c4d7d875e243225cc08f01220324340802902da022c04684cd1fb615dc2b89109097214246c18cdd1afa362c6c2863f089a25f286cc02902da43248708d2f08a2433c1d18091011a43648758d25a212349426685090ae144260488fdb0aea0ebc86e50d99a5e1c1c047808b21b20b5a7fdc47b1ff544162e586c4a1b3095c86c50cf875e223280ad0150c89114669790e12192114486787070d8e022c0479105110a441e17f82d4a20b223418c9103a1fa2292880ceef0e1d43fe383808b011e0c1416a50fd872208fa867c45121920efc86750fb8c9a194c4be50f9915a194447550dba1b626ec32a88c6a1b7193432888c8a19f433c86d83d705fe0c2c87c836321de22ba87cc8ed0caa22b2875c18f07b1436e1c986c7005205b4048808d0ff2210c26685710b0e39e26f3c25705ad11461db845121c22234014816d018602446f38d731fb608726f3c3b708a2438444688f721b200a40b2816d0122063c0c981351fb6437448381fd1b29114687090eb076e34bc864802902da0244045808d072613347ed85710aea15dc2c3850906ce436c4998d011bce11447784d7381160234672cce51ae543de1df83d8a19b0c4c18c8317066e233a697c02921d205b2692c08b011e0e0c67b81c11a5d33968658d25038233926b9d0cd1ae543d614583dca1e71874878c25d052d43be328890ca1db12ec23650eb86ce2242874c091011a3ca2870d0e121bd439e10390e58af20772871c20707b14386045808d0e0e07740c781dea1bf15e438450dd920214dc48350db926a14dc49f50d9a1b223dc1b688cea1b30d9c1b188d4a1af24544a590d586be23c238fc71f09b543261df90c8a1a70bbc34b501ba03620da868d04309b14326479802902da05948648e6f12520d8c46890cf87b2063c81650cd9a36070c66c50cb837a06fc65b4ce9838233a2864c02902ca05b48648e6f1251432648b836711e5431e7508152a18b015405650c382c2131427385210a4612547144fa58ca219bc3fc8843216108fe328829f1f4908f611e823f0d89430604382db0e7142fe2d8859a897303dc25c50bd88fe0f942fa841ea17717d420e50b981fe1ec285bc08908fa1ee285ac2e903ea3b92859c131067542c636b870ea15f117c38450ad892e10ba855c6a5091212da41fc83f10410fde267851507ee1b12854c44d089232e2853c6950e3a20a2699cd33082d05f6660817d1951429607a80e7197d3fde23a8ff7083934b616e82e11a59182631f8608a147015c0a250a18c1a09f284fc7ef106542762bc81dea13703f407f8caa8f63017c3d8509980b600d284bc6e90d890a9e16d8225056e0a9a84ac4830bd61062849c68d05f54246084816ca11f141424a842ea0bb123c82e42cf859e423607480ac9bab0a7c3348dd4a117075c38450898b0a029c0f05081a1020f7283dc3cd20f5421e83e858b0fa24216706870ca107155437f4f0f87463c3a82cc2130af64162840cf630b8941ce1099072a0ff29541cc8b86a00741dc295858b20fa0e8c3e990029aa30d0c6a8507d898214ac26d5077898241da735c4c10a56162c73584daa0f714ac2c58f030b5241e63f78848a0ef14ac78184db0faa211283ac20720e70bfc1ee50718d7a0cda837c57b0e1141b62bd84e6a0d71b948065069899a15aa0a4c1030371050e0a4801b0285419e334870ea0cb1d3c26d474d8e9a1faa831c2630669418635f85dca0bf131c273505d87e610aa82dc6610e1141662e285bf1ec60f7282bc6c91031415627386bb0df5) (ReplayFast.packedGroup 6 0x256c2d387eb07b21f4c103819d20fa224c19b811d11b1448e065859b00d2265c4cd85a70fd2383438685f50bd6370a736c3a31cda256a890c06b00d2019c6b183451b7139b636688739d8e1c4242fc529019621cc88f885b0df21b8c2cd885f074639b242fc06900ce225c1d7885e9cdb39b4763cec71091447e37286f8a23b19841318d49a08a0cd263ec06900ce0c6c1ad4c6f80ce01946a48c6f02ee31f26a4c18702f6352288dc5cb0c2d44666de83451acd1ebe11187af0f6a1d8474e87fb049209bc1b18622a22f1c9c3d98417000e01c288ac2dd10811efe0bd87be8e271c4c13651138af20782888c3e1082d443e111910d85d609b27c2cf850f99442e11a842a924b18fc4925109818e065c10f5103818e1a12755c1e7078e3aaa87fc3c505f543be0f580ff02b5439e02f81f30e7143861718272a1bb0434289816ca09307c40ad4fd18aee10fc7f44f5f89260fe42224ed3835e10cc2b64de786da2cca6eac0671ebe059a6dac6d10ded36ce2628dad8dd61b126bec1610dd6357a6b0c57f0b81357e266856920ba149a6acc6cf0ded11661cf84589aaf177c2ee805b2091116632b809910321f1422c4d418dd6147266cc31f02520ce23a7c6670b92190a26ec1cb0e9e1372666c551207d311e02a80b0988b0f5c1778694933f0704045808f133e0bfc168499f84b207024c6c1c11303022c04786611bcd253e2a986fa8dbf14a41fe84ea8a833f4403941c18382246a1c5c21307b1070602088fb038233fc1c587e10dbe253c46085410df626044634541910a02440458029003202342a78555028222f442a84c1023205442a08c470b0e16dc2b649818082032437088c50d0a0efc33783af1ac20d146da494f8dbe33fc020808f129e229414f83bf075e23724bac091011635024a7c3af129e0a7c3f08091011a267c22885730ada15bc4c68587097e1aec2a086fb0aaa21ea4a7c6df0082023c1df88dc920f04643ec48dd9b5a0d146ab438b838233fc47d838b0192023c46588ab11ba34644df83bf0d0237544de48dd930202646be80410116023c6668343077e33d20e0c45103811b7636e85c91c3107061c581c111f6265446589bd11731b2418c88ce838307044838956838307046ac88fb09e21b7c02080c9077e166c45c46df805609f436f8e5e91730ebc44bcd5f068a36ca36fc02b0c6609f20e0c4f10122023422890cd0df21bec29481c10ada15bc2c386c3112e23744618885117a22e436f83930d9243242508ed291bb1be44a78897189a0e444ba895e912f032406180910116197c31a90ec838307044af46df8c6a23220e0c8fb116e15dc27890cd0df614a422886df06320104061808b011e0e44626889711ba1b0c4ba889b131a026414f8c45038125d6364904319b1225e2bb8c4d072211444ba86c910661f5c44b907c91bb0e44228894f0aee313437d8529005200ac36484c11c3220cc2e387d70d8a41f426c8325022a2372866c0c90122023435d8c4b8b3615c246ec577189a20cc3f788190eee0244046833706761b0c12185710b0e24142d381f708a60f7417782c8912f0e443648577189a20cc3f7889712fa047414f88dd219a312a66cd07d022a0cdc46d811d1129241e06190e91cde15e41df821907b1241684f85a89203410c83e47e18a9241021c5c091011a1b1c45b839107163364877890708a224042b98fdb0ada15bc4828587097e1aec35f86d30a5a438441887f90fc2383441184ff0e1a1bdc20885eb0cca1874308890a9a3315f468c50d98616433e10983dc99b322dc66c89669d9338343874dd5875e375266cc3190d8e233e1d790fc871722dc045808d0716233c66c8ec9219e160c10381dca19f22dc1c588cf0d8e0c6445290cf21f93b26764836910a13b26045808d0b06077c09d836906c6216266cc8cf1d92437486c8cd90a6e07dc87087ef0b52161c87350eb8b0a11b2873c091011a0da41b188590ada075c81650d9811602348724ec9919e226c29b90e10fde3b2486c81f706321b1c1ec83a32205436629b8091011a16a42c3856c9d93226c29b90e10fde0c6436a83910d8e1c1c2bb88970cae1fe441186f706c6187486c81f70b5a126c2508ec9114d436630e86c707b20e8c87e90d8a1bb022c04690e6989b195c62648cf8b3a0e4436390ef111a233c86e88330fde022c04690eb03ee4392875c5a91ab3161c2bc8091011a15b2467c08b011a160c0ee81df040e04ec42e836f119d0e2e1c58d589f1f161c7784d5988a2253a6a3c13520590e2e45b8041071507061c886511f1e07021c5c53721c21f5c26b81bb0122022c0148019011e02341c58327023a051c26d84bf06c6243414f872d1966026447e438b8a6e0e44363838b0c3a23ec36a86f710461fe431b90da871714dc87087d707221b1c87587050f360e2c467902d04ba045419a84df0d820ff42f0438b8122023c2ce86c70186022c04681c111d6436412e8707066a1b0c2b741c1863206ec1c8829f21fa0e2c1a18ccd1ab206fc0e08d471a22067410c50d991d6436412e90f98d820cd2875c64b0cae436c87c8c4d061638b438484610d5d43861c886c70122023441588330c9643bc32b86510daa313437b83630c3a436435f872ca1b323ac12e85dea19b02440468115037a0cdc2d486c30b0e15c2865c21321ed346632d8d18a193))) (q (q (ReplayFast.packedGroup 6 0x34866908d2b037e331a8eec5cb0c52177a8edc487088947661d183d6a3af14b45fa51d5823a406a8e9c58b120947461f9848f0889342e24986849a070d7c5bb4cfd9a0633f43488d0aa39f03dc1ed515ba2b614928e6c4870b79472e0fe8d98a393468474551c78e9e200c8dc44bd8b5212f437b5197a32e2bec1c68b06a32f0e541c78b84a2df45bc8cb894906c623d28e2c36d06c62d328e1c2ff05b147062678034a37f0d9c58751ad8db60eac3874b0b96160d9c5784b0da35a2c328dec54b0a3946ee29b8bfca373187c6da51b78a6e2ffa8dac5cb0c5a18428d9c66b0c3e3a2a8d8c36d178546be35a84daa35b0d9c57a4a5f873a0e5452f51ab94860e6458951a987461c3a8d2c7d5065a136a315c62b0b9646928d3c6d70cd61c328d2c6e10c21468e334866f18094686334866f1671467e2988be4a33b1344362519b89a2058c819519981c63cd27d7cfaf0355401e1c79006a32f0db48cac35f1225464e08e907ca3231f5c4158d58a31f451c604518d8cd23a2a5e6c36d1799099620582650bc5462e36386c9165d462633590b0a30f17c470751718a6245c28c2c1fd213d460e3fc88231ab146065208393160545fe159802f037145f60818146a2f714dc2958bf896232c4457c8367167545e608e917793260d8c47f51759e2e1c3a805c38f201545ce364839d023a346a8b8c66b0b16383a8b7c8d311de0d9c4664a3b87320e3451d516d8a6e2c8a8b5caed06ce2c8a03bc0dd00ed37fe36b8dfea22f037488b50ff85be43fa849c0e3212542d603090b4a10f1b648434ff781ba3fda6e1c5471b853ade06f8eb69fe707cc7f94ef785ba3bda41dc0f110751c6606e8718a17707bc0da50ab890642ea7f1c0f72155035e0f88fe28107194c041409d81ae0272417c0e1105d20b606f882c870311ec1c0482780c6209a898c4732261433637190cc8e9f19343a7417180be05c28b3c38f22cd432632b90c8a2d317d43895167810a021c8034f8d892a3e328b2c4a10b4d458e17783daa2c308346b0515f9c2e0b123ecc11b0fb1457617783dca0ab1c1c82a515b9a82063a8acc6bb0df918ce3198e5e8e6b1cd4000800d1a65455e3dc800d082d45561a28d7698e731cc13751538d82185a8a8c0db0e2541fe1f0803f068a41fc39087ad1d6a106405f82709e5f0d140bd80fd00763cbc0a980bb0166453e1388e9f00e13cbe01d87451c8e3a743938271016a3cba8a6c34511f1452e361835a9f5f05ac7d781aca29303ac0574f73856e3dca870c4930cfd1c4e6398712a0ff05ec03a4d77844609aa674c22921c1308602b814694bb41fc1c6839314b92b5e56b86551841317e1ce839f151d06f60de8ce91aed21be2bd84e890d7220c435852d10dd06160c28c5ea28f19ac3348c02a28b28348a1c61f140d45068a08b0706de27e28a0c36d06e2277a40fc039103d44fe7458880a27b088c174826a9fdb03947f6513b809604040c88140a273131c2b551378d8a3cb489ac5d30069383e3678e0f0e1944ce1f58e22a2630f8c2248436a25f17f47e2512d830e036403843ff808e0ffa895c22f04f944a602a80a89a2731940bd8d12932f013c03f4987932e261c2988982932f14dc2968996a21b17d488651278b0a0782892c58109d9448e111911488bf032c013845f0889427e84f85aca24306ec0dc45b58b6a1c2266ec2a50eea430204dc0d3013506f60e181bd19b944662a88216a18707cc27e8154a173116c81f840ea08315dc2364ff98bba3e4635f84ec9e7b008c00b81470aa204fa76fc347101539b614f8e089bff19ac2fc4dfb8d8637d635e85269be708a44204dc585c63b7a6e1c6eb21851e76008841e845b009c00b865f081d08ae116822b0f3936e62e585de9adf1afc35c85228c330ba479e46158c321ae430a4d67995a07946544d63801a107a6a9c6cf0e19329e0f590b898e7004c0028ff892131fbc83e85a9022a07dc0d14507994e141c3778639223e1be4370890912c223e48908c7301ba36e434380691aa6370c79187290ff6189a6a9c0cb00d61a146b34c878cb21772639c06900ca31cc6434d0f80ce01946874ca78c72447c6a94c7380ce01946398ca7068a37126a9c06b00d2019c47c8df30df21b8448489611aa6358c2f88d6e9be705444a98dbd8dc61be226cc4c109b135fe1f08d7e993701ac03384c50a45242606586e30b35225e035806700ca328463984f71935141e28386fb0a0e37cc06580c50dc21b9437f863b097636f444b89089be7032c820859a90bf05fc63445078a0e217a687cc9f1a1e06046f7c17718bd343e0338c9f00ca3186634817318c1327e0c3818302f6343a637c2730e86056a283c0cb0b36141c747485f98de217c06580c5193e12d47dd80cb018a12ec32d84b4993f019c0328c9e98df019442f816f00ce156437186f918de327c06280cb097612d440e8f9098df217c0b785590dc61be406580c51cda31ba6e2c5f1121136e6065806b00d2179c3418d671b8636e42f58dc49acf359c6f985ed1be9359e2f885f51bfd327e6b3817b193d36f62f380cb018a01ac03484bb0d0636f46f785f51bf5217e31c885e9cdb18d425d489780d2019c88c485f90be447c47c911f019615342cd806900ce39b41de8897075624b2736c0cb0a9a166c89085290df21af436686e11cda448c2a98529129a) (ReplayFast.packedGroup 6 0xa7c1c35315a5e2440c3544dd3a2064bc2689c05b0bb9060e5a4836913f105ce689818302e631c269ac3ed0069340669a8da11a0232546e98183103f0afc40f4b91972214dc5c64aa987360e3c5544bc7803a00cc5e3531382aa00243dc53118d860cda987c6bf0bc54c369858ef2a3171b2c8c552af8db24aba985c3a9172d467e8cf856e9bbb12542154dd99bba1c2c6ec5309853e0b1a983cfcd1f8a1ab2982c57909aa06dc982926b0add4c162bc92cb0ad611140db8234a6072d6c5af853716cd4bc635792f10d514bee70e92f525f52e2637492ef0d892d1e5a38b88a6030fac885524587d64bd2921d24524854bfe1ad92fd821a1b1297dc125066d4676375919ca1f343e42ef52f9824a00d297bcac50a6e2b0297ac31d063e00d2972c40525c94bbe19092eea5e701a49644f3780aa3cda0afc15f03454bc624684b4a5df0c8c01a52ed891612d2975c6850d594ba692e8a010a7a2f9a973c59b0932122c35652e582764b8a5c4cb89075e2d5a92cd25917dd4b8e66c8339063a00d2970c6eb09a20c8c36252dfa2da0db496a52dd82c20d5296dc12d06754b662af90350aad402e365900aa5af0db41af8b66a5ab2ee4969cbad0a6e2ec2968c2090b8536461e283c71b211cd60318734968f0eac1d48b46820b041408386c4a59f031c10f52cd840a03321abc3bb06ad4b2e2bc856896870c5c18a8b42a593019c1dd8354a58f13542b552a386da29fa5e2d2a317894ae695c8beaa58b2fbc506852f17f14b0e560853b13a14b065f5853b14114afe561853513a14af6560852d1585475e8eb8beaa5734ae450452bb8dce184a95cc52f17e94ade0b28522a56b0e6c55952b3a122076a958c57f0e114abe36b8c2aa55b08242e252ab8d7a1bea954c3eb08594a9e14c8ea705294a963698f0ca5470db459650a78cd2429c6ac52a1978a0d9c5ba4f098db23c24386515da2ba1a5294fc5550df54a761d58eef23114a6e421870ea533160c274529786d2277a89ac5d122694a562e982770c2d44de20084ec9e133c242804e7b8dce44da3afc7cf0ebd2f460708f3497830b7c0718e9696532ca45e04b6f8dd639ea59bcbd1166d2ca65b78b2899bb0b6c66e512781c61a341708ef49d933b2440740a38146449a949c11504860ce2948c4a1213d49b636c926ca51f04bc2a984e887b707dc1ed528d80d63dfa945c11509bd4a261fa8430a50f031c2cd52118ca24842744c4331d1147d63f5884323e94a161fe928384ba1782940c4cf0d8949fe3678397120a49f61e38ef2a4f71be437f86e30ab147d636c858b23e949e62c591a6a4ef12845f65275881e1782939c6d717e549c61788694a1c70e8c871526f8a6e2412936c6691db549ae2488444a4d3161c91d52678b9617828f4c20720312dae32c91dc964b19642f24a9d964a195c3278a9c964b2dac3288a96951747a45928a8aa4cb0074019840ea4c71ac486850978b96425a930c5872429497e31b825f0bc92c4e20185e2957b2af45898397151d496692c8a0ca4bb14dc29d8a0495af2b5c326865115b12dce36a86d116e5496e2e782510bc5496629c8c00a2db2c6c8b68b16a4af45045918a0d06d62ee28cfc4910b3543b6045809101860324876517ba4ae45ec8cf8beea4af2f9c600852d17e149562148614a4a7019c03281a8a4a3128458a524f8d8e1fe2926c5311631492e2e486670c89492653f8397160d4896273922509d9491e84881a2964b195c59252458a7a14c45015243940a14d45f85241811a022c0ef523f92260d844404d038cb2340a91ec3ed088948ee3348d52a473154c37f4ad38c3a397a568cad10c9e19443268ad29dab017c76a4ae395c619443268ae695cb2b94327865115a92b965728657182d48de2c586d91db548d6328864d153d3b1e2c585311d8e354a72cc6cf0cd6187c72c5219825e4862919c6e904f2172c316861287b7434c1ed52318cd6187c349522f97a20d8c1b68b50a45b185c3098497085130562c585311c1d1156250809908a92b8e620865515c907ee2c581fa95a32b4460a865715c548ae0ce83d8a10b20c436b866b0b164212568c6530caa2b42914c6d11e19489e1cd8a32946f0e6c51b5225825e157255ec39507362af28f0c6e90ba61b125e8d1e117a1488e02880e9015148861b38e02a43f14a4786c6c71e1941662a89058a43b173c12885dea43719642e586290bb9471637386c4a233170488c85bc9caf19648e24a7d9cae356251eca7d144e0e5c51e4a2b872a0e741cd8a2aa433081c0f051f58e1a47d42d35217906638643eb832b09b5485633786d70e19484e1958e18a4230e5c419520f86c62a528fdc57d23f548363fd87b4a41714a48d752098d6a0cc2903c58b0e1940762f285df08164072902c6370d5d480e374835a9b7b18d46de4d41899a3502868c6c921a1480608d89c6a35f46bc19851ff8dd60584290430f861e0f728fec36d152547ee25685bca3f312b435351f7861a03328fac49b23e7199435351f180a602c28f7c2130b7d47b635e86f8a3d718dc35346438b9219bc32151e98ca2193c5404a7d873e0e6453e51e781320b1a8f2c09910661f1c22b51c587f20fb4681c6370bb92f1e20785e296172c2c5978d03178d2c2e8e28b0aa3c7126c22a51e186be2dfa8efc3030ec92dbe1af8b6e9a5740cc6a081610abd)) (q (ReplayFast.packedGroup 6 0x35a40118017027e07340e88d991a0a05d40f2803906da01ba484c507098e238c4d28ed5113a39944844ed5898e238c2ba856b0046005c0dd9187027d253e26380cb0b3615d42b5895b08be008c00b858b11c63b540dd813f129e26948c3c36d20aa24da76ac4c70b162274732936106de33de37d9364929314a44ad89af0a663994440445f9292117c2838cf69293117c76a894912b6264c8c386e50dc64d7c1af88e2a30f117c4a488ef134a1bac8ca494992b6252428386e30b1624da76ac45f125a0db446c44c388e63b5207ec0fd0986140274dc48304463a6a484c36f10d9117e8c3890911b2117c1b188f90dd226dc1d1883f0c3a4d9e034806512c246cc14c830b12d54d661aa82990746187441f518792b6117c9ac853112a541560338065004606e4103812f034526de034806706a9266e1b1836f10b524269ac89091327162c4ad49098b0e236422f86bb12b6019c0328023002e0d8c481836f26c224240d481ab040e3f5c0a385750ad52426034806706aa0e8c9ac86e91336117c032852923662684185863705311c462fa918688bf4d644ad845f11de238c2c5850688bf256c22f905526b24d94065859b132626944d7806b00d2019c9b38dbf1ad237c4388884312121f4c3ec88808e231b34388870d068e17d448986e9136d4d9e22f905526b2155a484c06700ca210c42487d3121141569ac850720aa256a9b0c58b10d941562c5895288bf4d6435d895b0196166c9b0870726c64d94372935f06c2162c43685530ad2117c82a53658b1626929b1c50712e14d862ba8708a6bf162c4815357a6ae23629aac023002e4d529aec20703554d66371935912e14d6e08e84dea6b32364375935786c623e29aac1ab0352081c0a34c7d8dd631f29a9c587107d4d4612e8292a69f01a4033934d8d821ae41ad534b86363a1a9a4c639223d1c7e260871f0ded4d1e32e83050d514d1605582d8a53f0bbc1eb528f8cc23e442f149af89e2261c4c9852b135d46ae11e82b294bf297c8d5511788ea445a849c2e121253bde1a28ef68a931b8c2a4525f8b064a3a51ec65924bd28ae5158a3c84cb198c13250278cbe409a69ac5731a6906de2bc81b684a71984129505f8aea417a762c6e5253d11ae02f8ec4876b079c1da446988d61c1c2345343868244f29a0c2df0e721e0487f4e9b8bea3a6c886533f807e01c299ec76b0e4e01c4002826c9a6705d488b8e47101a00440018d32994f021465345498a921bf299dc6590d514ce602c840ea66f05b499ac31f066d4cb607a8efea64b196431b85dea63315444375315872e0bc41e8530d87261fe28f7c55123dd4c1634286a6a37746ec5f54c17a60a31043298c16a60b19343278c18907f20fc6ac40278cb218dc013825d21f14b9e045809108dd4b9604680910add4abe03f829aa503058c2918ddd0a4148be374827923bb058c1ad516fa5de4672013cfb7004d39ee0ae835a9caf05848ff86c32061377e13e82989bb31aec35e81129b2b1964205925e804f196431b802704b20c0c8ee932c9b23172c6abc6e904f248b2072c0e5015933de979916e804f19647ea802686af173420285dc804f196431b921d07de0d5c90d91dd0b963e2c12f8d572562103c1f5802d004e394c1928e7b25964b9c2cd827f0cf218521abd32506ad2c366c88ddf079e36521abc6590c6e0d5c98a481fa45e2c321abc6590c6e33dc97283bb2662052c1f7830d25e60d5c729921d103e0b0420783eb1cae45ec8c592cb0b0e465c98c8dd9255e2b949864dd986da2a2c6ec4e57a50234aa67bc6590c6e207c18692e507de48748b78579266a17742e68e57260a33da99ace53081e0b04192802d1e5a1bb498fc579263d4b3e2f285df0b9a103a6eccdd91de1395e72b930504694b36680836706da2bb2680cb0706c62d2240fd3250cb218dc90e825f24be013c14d829704fa0c3418585df05561b0402c8055002e00641f793350af24b3c0b79321035a06a4966814b1e961b0499a881f1ebe1264965481f837645ec680881f0b0e4c641d48dd9172d4c665d68baf1b424c626ecc36d07522bea6d0cbb30cde2ed240fcda11bb2207c3859336903f341440f8ca0a66f329440f8d08a66b157c9908556a6671964206925e92bf12ac342486792be14f44335247a48e07621abc5e50bba09fc1ab533186aa09fc2ef932f8d821ae41ac49578a6a255a996d2b126294bee2bc92faa6571b3c95753298c161b12993c20d1fdd009e00b8027081d4c962bf901093cf0ea44f34f8b8c6e19648ee85cb04f24c7412f8f8aa6470eec96e532182c20eec81852cf819a4b3c0f0531f9fd2033298ec6e90c2d4c6e10583dca5cb0c2c978820b2031369e20692e49b4336846d38daa84a7173c12985de86af1b0435c8356a633130478441dd83c2077408190a2a5f743a49828034a5034bb43538f6b89321a125e3c5cf178d0fee26783fa9d1b1bac9404dcb823e3daa6cfc2b305ad099e13392fa99df126c746412583c207740928cee85870a7c1614d9d975a14b45d74d358b2641a267dc405099213b267bc56f19df023401a4bc78cb22f1a160c0911a690aee15d8dcb19f60afc6cf42bb85760adc1608cf6857733bc15d8d9c9b4f1c2c6d352c7a5de36b295dc48b0b3506de0db92c69b5b13346d65255a57649527b6cf6d0ad9395e72b8444a62f) (ReplayFast.packedGroup 6 0x252c1d288dc812f030c30e81c1062219642ef86b90df2435a00ac01522a6433200ac09101160204047808d1cb626fc485884d122a26f44a58041125231e41d28c77191631746498c8f18d60a8415180d508f60f940f580ff086e030400a874b012e06ca485c9bf1cb618744858e5f136a2502485c9bf0192187472f8685136a4cec48549b581921a14015827d18da320a485c0c90d0a26d448589b30cd20eac64b4923924631b44d94c79811e02346468c9118f131b62f88c6c937f26fc644c61d19121be272dc08b011e396c0e049bf937a2454047802b276e252c8a988cb21aa09f41408b6b137e0bc449483a5053e371a86ad3b7122a187414a894b04ba43528a9c08b011e396a866c1c1076d41c635e91529b6f1bfc0cf90710df13226048808d0d764334642c5730add31b6064868518d932061d588f298db00ac13e8091190a023c6408c890bd626ca491c041005609f4064808f0d0a31b46db8c810be2242c1d789229903320431f8c889b6f322c31f8c9698db00ac13e8091192631b46428db7068e242a9dbd00903814ed61af894a993b23244dd829f124d32461c18c90993313342b84c83993a17b4641462b811e32340488c99193a18fc4de862b1365407632f901ca767197c2ee53b184ae4b6a7c8c581080e3e4481353af8c9e1fe29d6c03109a606e439653ab887e16542b453a985ae4e9e07480aaa74b0e7c3fc53a38b4607a410153a1844609ba9cfc20d0b7d4e7614883dca7372c5c1b68bac9ffb11947fe539984fa0a4a9cbc3a91de14e5602481ac934b0db458c4987930e2692537ca6f0236290a9c9c165005e09f29c8c20703593a560718e94a71f1b6c1d7839322014e362828e44a5ff0d6c97f8db302cd0b0e1c882c2a717096433082d8a713096433085dea70f160420384e6a2df45bc01a538589323d428f5c65923d54e0e2bb8568a70307ac0f18c68a6ff036c34892c88d471a8c790537d898a361e37581610a4503962c18d8680930124072501f898a407a9bdcd810af6150c9bcc05909cd4dde1d78319070d4dd634f90e0a6e7197c2f253718b0613b29b6c34126d94dbe047932c943f30ac50f852f183d4db61748270a6d717c48ca52958dce4a5430b8034a2d3120c8b45369891210ba6f6c279052936ee36487f89b6f37b46db85eb1b7537b62f885ed1bd94af614293609cb34af44654d2981e2388c68fc02d019906fe6608d1f037e34a24b7c96f12ca39644b94c7182ee061c0c58c70a47b08f41584f2588b648f2351cf2505e5118e38484630d4603dc25b5005874640129b3c6d50da62d729b2c551035948f6243923ca4db49b46064def830207dc64f8deea6c7101401a5361869e0f5274ac2e11d2a424a9afc03300620c947964f1383ca3c4a9aec1e502ee3c4e78981529d2f021c16d82b71d2d4b2616d82faa53f04240b351ed891e0fcc21851cd8636015c19b51cb8bda443c3b787fd0c411ebe2f887af083146567ff8419232300340098840a30f19543288676a2bb0fe42b7856b0bc20fb49355151890a11e42d34d058cb2341267bc5cb19ed44e678d8292969704040b44b098b2a47342b44aef96122d2c1b68aee96130d9c1b18b08a0ab0bbc34d4fbb82c206aa7c4c13506753d8623984a48c2719e43094f5b84ba47b419a4f3184ba3cbe32c90f89e0b4bd401a8121066d185e2e884250c2d3b66260852d1dab464426d43f18cb2097490e8e2d0bbe0ce41f88059024200d2747c13b1ce93a161218ea487f31afc2b5856f07f249aa71ac6c30d7a1482622c3a310223112668cd5b057e33426f8c6bd066936fe68a90669b3309e4374931d1e0a184a6c3ce0b09cd2f0623b81f5178135a68538d1587464a7a682c30b1db133de31685de93270c2c5b586371d09253e70382949293081c1ea48478cd21b3c1ec83a320ce211c38e915c926f016c160470d8fd6210c2d386890e19244e16e9150886f0f9423d8063011207ac39d8747086d24260718f5a91eb017479848e38c0238a21ffc44907fd234e23a84f7222122a607880651ec1225e23d83e5082d221e0f98f888e9b03c42d792ec8e2315d489c45078cb63eea0e6c9530a0e073422f88d900d20db41b18711259223d2388c95b06c623e42c5852900d601a40338355269e0e8c41f861d0c2e4d9a283c507134a117c74746fb86c2244a283c99326c50736065859b08be256c0338065039a06a438886fb0e9a22049b085068e9b14cc0b946fb8df62692388c06700ca06a4388886d0a7a05ca388c06700ca06a403580690a6205cc9b088971be236fc6b48d150e223cba0e6c0cb0b36256c01180170e9a051c0a288870b16225c28389af00ce35a40348dbf02de01940d58345039a07546c38d0501a200e478c48878046005c3a68145028e256c22f88e3115233dc0338065110d22a603380650a0e2694443c36d26ba24da3a6c95b0196166c0118017098e15d42b5894f0a0e242444b874d11de14c4454813f110e415471a91cb11a522a60338d691cca07346cc88568e9b225c28384c70aea15ac4ad80670e9a3b5445489491cca07346b488811b3305d46cc4ed58046005c0dd813f018a019c03281ab20aa08723a6c897098e15d42b581af022a019c0328023002e14c476a81bb073a04fc0d581f7038a1d342d44ed5898e15d42b580231daa39940dc4ed580ce)))) (q (q (q (ReplayFast.packedGroup 6 0x843ee87ed10d623dc444889f099a15c42c388d5112a238493788e6912b024404684cd0ae2161c874870710d6114400a86c70c3a22544518537117a4e947348843093647cc6a9489590d6114400a86c7131225e444a88c291ab226c45188a0911322241ce89b4911322241cf88ac913f00540fb8451118e1f7401087ed11ee23ac46a886b113e23b4472489f88a2227c47488ed130923a6363811d11d224044bb489f913e23b62c588a291d30474821907d112a230246ac8e7131226644bc88a11186130408e906503b1228e36389048fdb030c6c9890a8fbb0084386c573202100864638437002a1c34476802104260db44a3402192fe26ec3278451132207dc36389ad0a6e00844d184c106da251c10388a7073a4752010c97f1376193c0108091005a0064015808d099a4bec2b888a70b0e0e74482470d918e11440108091005a0064015808d0c3a43ec46a87dd21d2133497d87070ae2161c38685cb081e1772386c0150c3e23a44c589a9114614dc367870d073a36ea3eec8d5118e43ec00a861f08a207dc36388eb0fba23a44c5899d135225ec26084a10b5a427c8d287ec8fbb235446390fb0fb9242e10e88f78116023484e48eb91d614b429b899891d7261429889888fbb172c22880150192030c048808d0c3a1a0448a859b0e0e15e42b885dd043a12fc35d83fd0c22104447586f50d8e1fe43ee90d1130a2624369858b09fd23ae475839d073e242c45648eb91120e3c44748d5918e005430f80c90122023430e8d350ae61a042b783f90d760324016896508521842463c8c5011a02442bb856d011638cc32f9040918b15dc68c8914912b40840ec4855894216b20ecc39b013204740e541c3811602340ec801510aa231444488eb19ae070c31e863f112a23546c988ad053e234244ac6c707323bbc44a48c5a032022c04681d908a2005447b8891128624d466b81c3073a047431e863f1a421bd42288935002a1b1c46388c52435231e06486849137114444d808d0a5a14dc44f8d3511412256367870f0752234242ec4c10a5a136a42ac451011602340ec80c910aa23b44dd88a71322335c42e81c290ab1144045808d03b20054064861f10aa19fc45189b3131623a466b81c30c7e21ee08e8d2090ab246c045808d03b222542e5861d19ae21ec42a48c587fa413a43dccd70c3a4e2443d829f12cd21ee0e18cd708a20324045808d118e22f442ec63f023a267a42ac8c511d510de00a808b011a187442e8855086e246c43d88ed11d6049430f81d911d222242e58cd7118b4e2414f88ac90f721740928981123610dc42e80150c3a21ec30f88c504ba264c38383390d864b924cfc6811a41264e12e8db8918b022c04681d9114626cc68688c492eb197c4ba487b811602340ec88a7193a335a21bc85d0116023421b812503b110de42e8855002a049421b888919ae21ec46a8d93115a234414f88ea90f70dc442c443790ba049443d8957132639d409283b7086e35ca4c9c01510ba04944ab837110a1255e43d889110c6335a43dce751319218e48b898112860a7c4594861923a0a7c4be41bf873e0e4c4c088b0837b06f40df485588a221520e1c0910116023467389931aea070c66d4855864e217400c8029028a255c00a808b011a0764431836f201e214443d88551a1a21824c9c091011602346738d1c92af0c9c42e80150052006430e89570c3e267c0a2836f132526d61cd88849327022c04681d9132621424cfc61d10ba00544ab861f011602347e58327003200a409f88951327335c1b7887b10f221842e5829f271221524bac581080e4b9a4abc01506de21fa4a5c38f073622c2431c36d06de218a47bc36d002921ae62690c9157d2176061885d043215cc82d885d018608642b987090cb2030c42e8217043215cc04680910ada00a469a81670ade1aec36181c108a21afc2d98f71003205041ac835b12ea005430e83a30052059c47b82811b3221ac4ab817291ef00b400c927490d71bbc43c887f10d646ca42ec993002a252c106899f11ee0dc442e499f86d20d9c43149938af2252c10683bb011a02442b786c30d7600a4874816706b1252e2bc8914824b1144010808b005a00a400c802b028205142bc8124928326049a581c0924703240168428802b00544b94915819202440468f6c802b00540168029003200ac569910a8543022c04681d9011e0a84631490b811e022c3309106812f198c70d4015812e4d2c00a484d8122023c0468d8f070635d2068c08b011e0234669838319c5005604b80d1005609f400a806d21e5034630e8e5f0bce025c00a808b011e1874494934b122a213446e90630382232c866894b074a26f414f8cf500720344048808f1ba23fec6e748dd8d7a1b04308484d812e4d2c4c0891512520704465894b072219944de829f26ee3c5c8d646e585fe4e2a315c2790531025e04b8c8911e224544cf93b485ab022c04782d4886f0ea464042a38dca1bf2150c08f19ae348c688817510a106ce32f90ec81ab19644c94015802a025e30e911f12e5005630e8015012e172c06a9389038103562e5938901860c445b5825d1cbe435a04bc0d5219a005404b80c90d0a26d4491862a81ab1984045808f01a9025e045808f012e198406ac25905ad025e015827d011e187414580971eb624544de88cb1252010486681c1053e) (ReplayFast.packedGroup 6 0x3b7420e82b9197a16341f48cc2924f1a2c3f3c5eb0fce4252492c3e507021ef477190949243021c6f9491d8a12166a48dc187267a1d6c3df81ff195206ec48d80851fce32aa48dc7b910821c84002912c922f021c0448cb3197a121c7a949118bea120c77187690832004c886490d875a3314480890b851e3152480c0e305d645a247ecf25197123de07880cc91e7122c03280f11c8200547808cc491db11ec23a8cbd197e024445448e9844208a4473c2b3196523961b88f2291c30b7403088411dea088411482b5118f0ac46594807888e11122c7c58f094d1506000800b0a811f062f3849500d618342fe8cb1198a0b7400a8ff5019a32fc0768c550f8a1f0465e47c5811211cc7a647c1892a01ac2fe8cc5002a03340768c550c1a32c472285170c933bdc65443e989220244034847507d2106477187cd1212111c9358567006232ac0f681e303d632dc6568ca9069e03341de820f02c90fa61ef83e124d632e42bb90ae85f3231c62a42b987c232e400683ad198a0b8434680e308ea018c39d87391e6a1e8c3ba82b90cee17d465885db195e0a9c65982ab056a449a15cc3e507c20fa4009800d01c611d40318c430c9e115c3e087c50ffe206432482b905f20e3466e43ad91c2424c2f5868d08ea0eb420c87e791921ed21d6c68d05c2038c47082f7072e17ac23a8063001a201c20e87b51dc61fec3f387cd1dca18948c384a7075a163c7784807801a1a3417080e311c20bdc1cb85eb08ea018c62188e50f9a201c77284a7230e163436c83ad1de5239634685eb0fe21882470c5eb0d1a038c23a877d0f063b8c3e79095083a242425383df07ca162c2238cbd24d6330a468ccb50d1a038c4638cc511a223563da87291e864252468c5eb11931fec31048c785c2038c8b48cb10d1a0a0c657803d00e61ca43c082f7118b0ad415b82ab1965230e144828f19623a6c65748bd85f622de1e78cac916316bc2cd48ada39632ba451c5f507c2120c20f48a18a2e227e3858cc2912b11e406e868d1f863c8a448cf590a4d027e04f81e0911f13a47328148911b0c3435780f1053522169749258847f0e4418c823e8a2b142c28186c48a1f143c28a8e7e90bf217c63f817b1a95217e0c6885e90d7036477d4863a2560a6a430d2ef206121364268861145e046c5134861822e0464541484d93aa270408e89cc88a71834856444f872a4ad2224c4491a76113c65f444988a6112465e47ed85be23d23d2c0dd1f0a10da3cac17502b116b61f090948b5711d42d284a68adb05842ab444d80b2051a21bc4491ec110d61cc918487a3279c4f443a7922a03321d2c399071a294a163c6d924e50b161cb83991459070e64f8def18c106fe26291c481ff084c1ea402182760082068c94b11a20e44456409587fa4eca040c681246500862c19240802b114401089810042070c21b80150d8e030c435809501fe06fc04082ef058a22f455f88b3116222141d387f9043a230c3d2853703fa46141e880d1089a2132162c095002a10dc01081c310d603fc0df808105de1b1c162893311220264431915e858b0054363883110321e543bb82c7074a026416243a5911e22941b382c31d0a2232163c97d123a21841618e0904863a9447e42c5802a1b1c40c87770592090c1628ea506ce243414f88f281ff04b447b4081812a070c43580150122023407f82c7074e02041d2888e874f024404688b1074b15cc2b683a91f1d0b1e3638091011a24d448b8d350ae60eec49c856d0ade20dc36784c10a5a161c35d86c30fbe1404778814b06b23612040c08101fe02540e1886b004200543638091011a18743fc88191066210c3bb87c50ea215cc1dd856d0ade161c36183a501320b1c7788d530752199449291e30d590b1e045808f19ea33cc1e482c6874b4e5c48e42c7858e4a4c0e540ff8042005404a84370116023c30e80ff04860e9c44d8891110a0d9c15d888d074a40a21d3c1c3012a030c10e808b011e22dc1d38979127e26ac4908099053e33cc1e78ce2874f00840e18081012a21ac00a80ff048622dc061821d086e022c047861d086a07f449a89570a6e0aec1d2c19f053503fe0e18081012a21ac00a86c70ff21fac30e80ff117a22cc44288c30a6e07f42d585ac81ff00840e18081012a21ac00a86c710321ddc30e83a5074e03fc21ac4350b57126c82644358d8e1fe43f58091011a16ac84f8587193223aa1d3c021038621ac00a86c7012a20643bb80c3043a023c448888f114a0a7c16183cf04ba36321d2c979135624844508099261103fe0fe893310c6479a04ac1c310d600840408437002a18744c68e77037e02541eb83a30d8e1fe442186cf0e1e199499d4095861602060e18021086e05bc00a86c7018626044a0831126960edc02087ed12ce246c49888b7053e02440458081011e023417880951b06371a04ac29f1b9235ec6aa8cf31b8e10d40f580ff012a0e9c1d2846a8fdb251c4938911137623241c68319074a08fa0dfc1bf111e0e4444241c38042231404680910aee15b42c3808b1302197c86d904109361fb2010c08b0052006404680210386114487281468fdb0234048856f0d7e1aec79480150dde0324016861d08521a04308896e8fbb0db446d41c3804210dc0e1820903ae24520e1c021005200642288146804300543638091011a070c0fb8451118e)) (q (ReplayFast.packedGroup 6 0x1cac3ad87cf04561ee4005826a845707a406780c7018a310c16e89ab05d632fc2d1882f0406128c1e686530ff220c4408822b0d2a17c413743cb83d210bc0ae816f00ba033c1e3806f136a32d407b8cbf0b463bf4101406f810a0004655912100dd0816661842f040a330c3f2859d042232b40f48590840b058421787ad040a32b40f4816f019e031c0628735079632fc07b89ab196a32c41e79361175d0f2e2d18bf0840b05bc0fb90a5040a03cc1078211032e32d4660859f09e629c488b8bc92222105c3f183cb07ce137429f49bf819e3c8a4d9c06d01e6068c217816102de033c06389bb1f3e32ec1f289b2937703dc65f80cf19724cfc39087a9226126d60f382df0f7126ce20c8f571e45264e1a78cb7069a0d4c217815d00ce05bc19e80910926033406789931982065c656879f13473af4659479f878e079c04382e501823aac3cf81bb1eee267e0dc8caa9327033c249809100da05bc29481ad01e632d416f83c513121c9c39487910f02393c17d8cc50d0e22c62ff867e885f019c23888b11346264c0b08471085e019c0b08999116206b43e08cbf18aa02dc0b7833d133e331c23f8485197a330c0488ff4933f179c9b7860d196632c44cf8ce88f8302dc05e847508e611dc23c8cbb197a330c663809123da4e143e08cb49163266462a80b7017e11c40b0816f067a22c465f847508e611e465d8cbd198e3e7c8f68cb90bce183499f8cb10e423ad413848b19332315405b80bf08e205840b789ad197612044588cc2935b0cf47cf9369085232e42f386e907ea00fc1a6914f196126660cc899893570b741718cb51eaa32ca4ccc1951356266465f49ab82c226aa4d1c161134606b40788cbf135711d42398cbb1353391465e49a3816e02f485280f308ea11cc23b8479196a32ec65e8cc3198e1f048f64999933203c40d64999933206b24c8c4711321267e74f8f229333058403384711a52264e65d899188f63ccc65e498b9e5a42624c4c0691e4201c46578037045e00fc01a8f2d197126160b7818d1e3e330249fc4190be224fa4bfcf75197206842d8897f197603b47b88985197e019471e8ea7003232bc1ff8cc50ac2390466349858e9a3edc718497fa11e1414319855c92f707940f18ca919560664284929e85f303840318473011201941488cb512ee0be43e68ee503d207940f18cc3195232ac084897b0b5625f666081991e3d25ee04686870d1a331c7f28e4092cb0d3c65842f988e60f9477184190bce0384031808912ee0be466181e90b461ee43e4882f12ca1a1c34680c712f31a0c66342f992ee3b8c44b84f10ed20be40f381e503c632dc6548cab21220cf41a78cb11aee25e217cc2f912f30a3c65742f992ee018c044847301c21ee43bc83e512ee0a2417c8cb1198e0f3c89182fb0bce1a1c7d0497785ba1eaa4a3c22305ba11d403180e3018e12642498cc3197a02244a38cad03d2168c3dc8ee50f923b8c4b2496f879e080a4b2c4750946225c85484fd09e6265c4abcca9033233024a3c08908ea018c4a387b51dc63a74772826b03e607bc19e8ca91fd632aa4a3c3e5128e10642f88cc48fdb018c65a80e3007a01cc39087ad1d6a1fb465882dd044624041358cc7067a12642498cc3197a42dc44b81f303de13c4654909119551fb665a80e3007a01cc39587cf0e421eb423889570bce234466384990926330c65e8089112e13c427e84f3195233040cb9393253e0d3c6558cb703da1fb24abc47101c63b7465e8493198e1a341f4c3e9094d250e01e8ffa926705b465448ed890223b4661479d8a52444465c804f112e105c65e83df2171158633289430ac232a41488cb5126605bc3d582e1090617d41a282710ed61dbc72387b70f3a055a499c0ed132e32e41f089331c4a0be465f493381da265c65c8943009a32bc3d588a3914617d43da8e9d221d1586663894301da06544cb8cb90ac232fc1478e25195e006c14882891a4e32d46588d2d067a228c7708d768ac3252c6638483128603b40ca899719720f8420b8ee30f9a126c499868d01c6242466084a7089216742cf82191986159c2b081de928703b42788943195206544ab899707c232e24abc19502ce006c7128cbf05f2252e1488cb4928f0f9423d889708321dcc66385f50f570a24658477389e21eac4a187731951250e27880ed09ee13f46608cc303423dd42d88f710ab2160c81d477381da1dca3d5c4f10932330c27984fd198232a40d08167003638f21ffc3e1002a1f9c0238cb501c61a444a08493197a10dc3d583fe928303b403280cc8f5f03740394047854633047ba8cb907c211d41458caf008e1ebc49fc28519611f9e1518cc11eea32e41f08cc70d121f9a151c01501da019449f83e5197a0a8c24980cc8ee706546ea42a3927e0f9465e85290c3a11d42088cc7075a17ac65a86f50ee6107427884f709e632a4661819502d6059c2b082a3050a04342748615143d1dce34485eb0ee524fe49f8cc70bd6425434487738f6a1fec3b9493f81da11d449f841709e213dc2798ca91986065424c8dd4927f00540768065019a3b8c3e687b51d3a11d424c8cc309e6167c49a8cb5051632bc1428cb10be24d0c1118f9b196e0cf449cc3d3077924d60718691094d24ce7ba8cb907c20eb417c8cc4918733047ba8cb885f3230c17c458d856e0bda1f4c4831012) (ReplayFast.packedGroup 6 0x32e43118cb1054a331400a80ed00ca17c41f0848108323b8c3e6800f19523efc9968493197e32f40238cb501c61a4421b400f99620a9466285f1054633047ba8cb907c225fc661848108321ed474e87b31c8e0d14137800f110d19b67a98cb289eb08ac65a42a38c460a94662866d197e0a8c65d849709e919b6311848d09e9188e1528cc50cda3dd466086f51962331c2f68743195e443c3b787fd0c451d0e3368f7519820a946628cb1198e17b4175828b196a1a2c3ab466d854a33146588cc70bda0bac336874319821d5e37a86250fee3ad4474826c8e87331c33682a5198a32c445681a10e6d19b665c82a5198a32c42f686870d121a2c65f8cb5051632bc887876f0f6e1ff42b08cc112fe16ec6618e27090a32ec1f0893e8ac31bd431144f5854a331400a8940854b13d465d8561054a32da27ac7ab01da0a3c6578269132e32dc1748291196a0d049a183c50ed61da472387910efa19b46638379225e32cc00f82b700fe38f4179819519821d0c27a8ca88cdb0a3c6578997196e4d0c3b4877d0ed61e447238291196a0f141a08269212632fc3ab8ca90cda13d46604757851e32bc4cb8cb726861da43be8291196a0f148498cbf09120654450875689eb32dc0a5817f03e20d541ba815909ea38042d98cc2854b0a241528cb08ac3158466383ff19620a3c1488caf196a1dcc2468947197d0ffe49380ed00ca0a041428289195e32d466280150fe2033465d87e7091a32fc1ff82a311851f9e00a8065198e1f9c2f5868b197e3fd471d84871986330465e86f509e6225c9068624924f019400c804d009e32bc65c8285051232d466287f119760f841ff8cbf265a249c66347f180ca03b400a80cd091232fc24b8cc70d12123c65e8495198611c430e8285196a1ab407187f119823dd423490a917c11fc637a859f094e189e3e687f10c4d32367cc8158932f265c3b94c8b9eea0a2c148926693cf417465e48c188560fac65c466d83e20b7c1e288c118aa036c3df817b19623acc3c082f305f60ad434382ab1966021c3a084710cda331c3068682918303b40d0897f00fe330c00c806b0e1632321bcc49701da0bd60328f52854b0a3c65793430ed21df43b38eeb052232d41e282e90446158466382a51966023c076806526de32fc4a380cc854b15841478caf0c3a310c15b82a7054a0bd417983790c9a038c6b8477381da0a3c657822304d201947a98cb305c60a4465a82d119160adc135876b1c8e324465d8561198e03343b9808d003243344608cab00fe05844f34c9180ca03b47a98cb3051e32bc1488cb505c6088c1348c8b04d61d9c77582a71922331c31f8cbd0c5a41724cbc7ab091e122424a847100ca03b46488cc712960bac1478caf044609a465e8089198632fc07189971972322c135876719271eec8984997995e088c13480ed132e06546458ca904d63a748734c91a25e125c68f4c8f802a17c42f68cbb191b3dfc6634c8b867a03b465883451952349c0ca8fa698df07c402f834700163b9477c8769001e09ca005c009001631ba644c08704524452641c68d233132060f281e718f332a463bc34f196d0bde043860d1976018c2ff8cc5019e031c0618c7718aa03c4076822b197e32b465a84750d220b6c15b8ef505ee07a43c18cc30f9e25ec2d58cc098ef0894067803d00e61c843918c770ec232d415b824698ef03dc65f8c7708ea11e465d860d198d31de0798cad01ee32fc06780c70e7a1eb401e85e7010e31dc65d8ff710121ebc27880110e4e1d6c63c80bb05ca0b9c65b8cc70c0a182c63f8ca902ea13f40a98cc3067a0ef42cd83c10b3a080a63fc34f02da042c97e4c7980ba20d43dc8ca903c6079c6558cb7069e424263bc0f7197e00f43d785e70e421ca475a87fb18da32c43068601198e3314344862098db0894171826c98d73a7c0394c6381de315401e80f3195a03dc65f80cf03ca05d46318cb118da11cc23a8c6b197a32ec13e91ed067a13c40388ea10f2931b606780ef18aa03cc6568c63196205d40f2803d010e031c63b8cbb18da09f419e8071106a1c84172873d196e05641a4835109e24a2263bc0f3195a03bc62a817503ca021c02e80f7197e033c0638d3309fa3c842788cc30e421cac3dc87cf05ce331c7d086871e7e166a636c033018e10aa635c47308ea11dc65e8cbb1986143c8f64c6383ca0b8c3df4c6182de05d462ec1651951313616d82b71eca1a8a499c4f109fa24ca5e4c1f303de07a46548cab195a3fac3f68c5495a700bc0878ad30d8a4674373827c95a700c4017808d00d2181413e8fc52336440c7204a838f5a1cf4513833d069e32a4538c17b02b1289e7088e071976287e2f3841c93cf43bc65449d588ee38ba4dac565077e0d241a883f50d8a181c6ee420180d612547a980cf040232d40778c5506021f963df8cb086030c04155420184021f8e2b38cbc840312541008cc10a0a10a401982b28403017c0bc8201037645fa3a1ccbf01c6252a39ac4f105d61d0c39a85ed198a0a3c8aa8cae8e871dac723834502b11cd6175834504e11646008801302aa1d0c136453f8f661ed47238e9d02aa1376007826c87cf1f343e48ecd26250f2e2f385f10d061a7c662422b80ca03bc0664205998608142798cc1032e32b40f484f909f63ad4217833d02de017406783cb196e0d3c6588f230e4e))) (q (q (ReplayFast.packedGroup 6 0xb8c07d802f05ee125c24c84931976330c65e8cf304fa0cf467a8ca909fa221c688ce49112d33d601782e319e609f40868353069e32dc8d58d1c99e70bdc2f38493197a1264661849719760b8c07d802f056632cc1728cb7077e3d2c19e8ff319510bde1718023005200bc06682b319660b6c65a896505ee338a4b2c30d0cfd163e302932885c732c41718cb30a2b00bc159423b85d6331c24689aa8473163c2878cc3047208ec28a8cc1046e00cc2158cc71966123c65e863f0b3e3f6c5fe458f806610b211ec5ed05d609b43b787cf0b1d08ce2e985e70cca00cc01780dd12ca32a40b6816521ba109c373816f047a08cc73f9255196632bc658829118aa33d463649658bce259413b8cb092cb259406e8221005600941758cf3010e02246598cbd0462123c657822b019a31540798cad04da05d467aceb50e423c82679c2eb00be11e406e82211dca1da41a2827292cb00ac01281f303ca330c65684951ea1247602f806112ca32a203bc479090611fc65f8cbb197a024440b4011807a03741438cc5002a33d40398f470e421c9c079830d06121eb439e875b195a061c03b8ca919f20044679868280ef32b40c380dd1a2232dc0f383c70e8601dc1018cc31982167448e4d1d85ca32ca688c34f077933e665681e501ae054c75d8cb699eb125c1138cba99e7179c30688091975339e01e8ce384fe32ba66dc47905da3b9266bc0dd093632f4224847309452f6e0078cad1982169424d8cd3196a161c0f485c308ee03745ed905d0bce1834658895d22452f6e24d8497197a335c658860d08560fac23490a917b5335e044847701ba018416e9123216e179c3e4842b07d642a42514cd3892e08ac00a8cd292af005466242a59962088c65d910d0ede1edc85582a5198613cc27e8956854b32c465d8223221a1dac723876909060bac0b78061001e32b40768cbf01ba230c660819912f632a477283450549230e06e8cb11976088c886876f0f9e003c65685ab0d1a1a244614cd38522331264fc0d9031201c264ec76f1d6a1edc3908419000e01d2649c1971da1323614882850c2923de6628227195d23ce1e080dd07a632b40f48ea90e851d363a687cb850e32c23a6c5e70bea1cd67d08cc689eb021c15b8ef481db03c4245806501da252c1478caf01e2122c1008cbb051232c427a88f3198d13d60078cad0446019488687690efa0f9e4a0866c8403003c03284950402007c1f583f309ea33143a68e2507ce1cd40d3474d852232d40078cad01be0fcc65e808907d632e465f844908e61d3466085a50946324c3e5474d92ee003c65680df211e25ec2fe8601198e32c434680611e5513d610083f307d632e4016849509ea11a422489ff045632fc30e8065196a1a445f086ad00fa390227ac49500ca13d465487358a2e34a227ac20107d60fcc1f380f1003e01fc007814b034d0f9e2d7874d1c4e196c2bb846e840312540078cad00ca377421484f10a0a145c6608ca9040232c43068601198e331400a84f507ce23dc65f43e788f20f9a27ac2e109e90f9e0f2805f01ba169434483e7094d08066ee800f195a1cd465f8c8d193a33142fe8cc705d6080264ecc8d0e6a32fc24a800f195a005410082dd09e908066ee85e7092a10a427885171952079406e8921194e32cc1008caa991b003c65684950852145c65481e509e237742f380bf068a323239ac4950852145c03280f10e6a331c89780ec8e6b003c6568ca903ca1cd23b9c773195d037606e80e112fd32462408cbb090a11f44f4ccc713d232f2645c28d195d27a61f9912e932f037c06d897f995a003c62a494185b60adc75b473185c21cc249fc0db1e411d5e06d83c505be1d5a493c17b18a923a60bb8cac918b00f465748c392963312456c17b19511ff6661938d19791fde27e841c8fe31c8439e80d68fcf12141448285198a32d4170868b01be0f3c873878105f51f161a18cb68ee7176c65c472398aa32dc1e482df01b21c8c6578757918a1a8a398c68b05f51c8e0fb814b196e09fc65a83d503460f241a189e88d1f3e7c65c462180d6011a2c7c2eb08e21254244848f198632fc65e80dd0b1e1f122f7c497086117a61738cc705b632d417b8c62879b02fc05a8069002a0f941e685e71c0e09f48958cb3005e32bc16d803d196a01cc39087ad082e13c40b68ca909fa318c225ce4119850f361f280bf08321edc39580b51e4605ec7a58ca886f717c4639424781e63efa113c03d0f5e1ca43fd8227198e1a242f58620844f11d401e87af0e561f3c39087310f5a03742498499197a330c76e889709e613f427c85e70bde17a42788cc11952089c252882f089632b40cb837a844f179c063803d0f5e1c9c3ad87230ec21c843988c430d0e1a3c1bd8197195a1d0c1e083cd0622386415a8227048d0dee621816727264a7c07d834f195642ec1bd8cb68e8703740c393a287ff126c1448287050617fc62a8cb519f232bc01e83ff19761ebc393875b0d061fb424c8cad1986061c0f483cf0b46080a1ffc5ff07fd188e344868d198a10de1438cb487ff125c33f4379850a0a2465a83ad19890a96004815285470d0c65440ed998a011e00a80cc801f0ffc0768cb10c460a8c66081a1001e32ec1bc8e3d1d4e32cc00f8037195e08a47e285e71b8a1d9c3b08247056e322c65a400f854633044bf8cc31eea) (ReplayFast.packedGroup 6 0x429467a80f701e232b43908cb518aa1cf47518175067a1c8a2a0c10900ee06bc30e84290e2e32a40f580851976017c17180fb0182391c0f788871986126468844299bb2237430886bf022501de03b842903de32da214ceaf00ed0bde2448cbe84e704241a28ca882b71a1c346873482af00fc3d287e280ef01dc24a8cc3021232a423881f3091232fc06e80fb05c6123c65e808908d605bc063801b00fe249a03bc077197e055c17b8c5482af09cc65a803108521344278842b021232a407d81570a0a330c0f9815b1c8e05ec4cb85e7021232a4171933d1962183c306810f198e32ac2428ca682af09cc65a8997006210a42688e4d021214840be81570547391c3938f2284e701dc65f8029102d01de018842b0bce10a40848ca905c603741518cc30a0a33040bc8c550a82055c0be8cb50e8a391c03b8e9d0e4e32c4038800504e505e6007820102f232b22a0c03108520a8c66185050212055c723817d0e4e091a151c0dd006210ac2f3842909a213c40848ca905c603ec0f984771df202140058cab1962043c3074247932e3c8a03bc02905463d1c03b8246882b105403945159fe21056002826a82af042465480fb09e214140be8156870b150441e42a3821232a417180fb004600a4066822b019e03cc62a8cad02ea07940a9846b1c8e00043938070848f331c306896483df042415141ed8c1e10aa0dac27d08620cf427890ee821b3d3447a85e7007e2302084c109195600c40f68515197604340f78f9519850436014802303da03340da8cad214a04346638247196a1a3423c80cf082a32c40848cab010a0e1447041b5821a331c44f81b4870b145465d81ed00623ea20dac1091956078c0f68515197600c47d4841519620424655808505c600a401181ed019a033c0da8385196d14560868cc70052008c0f680cd019e1054658810919560b8c2fa84830a2a32b40f191948a2b033c21ec00f22d23152086c029004607b406680cf036a32dc20a8cb1021a042c17180310d0a1a042f386030d0e32ec21e8cbd088a111c25783bf197e0cf423a84a51efa09c221ec029004607b406680cf082a32c40848cab05c611ec8ca81e3195a003c3898c54870b3abc41e41ed821204340f68cbb092a123c2b841ed882a32c43388515196608a42388061021232ac04282e301f6310c0f68cc70932124c6618cbd03de0f940608ee50e7621043a58ee30e8e17cc2fb90bb112e10f41be838509f218f470c41ed845211c40848cab05c644342fa876f12421edc0f781ed19860f942488cbc8ce3042408680dd197e122c243857083db11c420c41b58ce21d2c0848cab005e239c0f680fb070606d2338c6710e2e042465581ed082a32c40308085021a042c171803101822284661877f08ea11cc65d8cbd0a2e180c8f6477f8062042c0868671021232ac0f6808505c6105465880610e2e0304014802308e203344508cc30efe1dac0178cbf214a3d8c6568cb507920bec34386830bce371447348a1890232ec3018fc48e2f008c01480cf01ba03342468cbe8ce3008c0148cc70ce2033c06e8717019919c66638109195607b420a8cb100c2021417188c7124a1ce47728e9d1dc619c427888a1197617d420f80131e9d19c60848cab010a0b8c0f684151962018449287391d3a00c433885f5085a32ea338c415196200bc1598cb319d20cf4338492582160424242848308fe330c65d8cbd1ca247b2463ccc70bce231c3748671821232ac20a8cb105c600bc1598cb3068219c2463c10d0216441244fc10b021200c424284790906330c65f8cbb1ca2388a338c1ed00c202141c18ce9168a1da43388ee4882b249413c8925069e32dc0118029082a033c06e80cd197e123424585ef913e331a20ac5ef1976018c0848cab124a0d3c65b81ed067a02141718415197e11d439c87a1118e0f1465a827f050a32bc62a803d11e9231e0178f7711cd10560848cab124a0cf41a78cb70bde32ec4638cc700c607b40ae8163010a0b8c0118029265a123465680cd078e03dc078936118aa061c4fe89fb082a3a4a463c06303da02141718023005200bc24187390f421e043038cbf0e2e033485280f7195a32d475b83c7056a3ddc4634717997e122c44f460789060de462a88d1050e1c5c2f58cc48bdf24941a78cb7021604341a986c502c600c430385ef0862331c24a889e924b0434085802f04fa249465d860f8c0e183c3624925821a042c017827d0b1e331c0848cab05c6104468f8c8d18aa249469381ef198612442458cbd197e250c4684925805e037406d8cbf196a121c1438cbd198a24944734d278b1e323462a8cc70906179c0428716991b331c2418063082202140078c8d051232b465a8cc503c60f3c06f87390f021cc268fc10d021600bc13e858f198e008c01480cd1a3e31541bc80f1197d347e0148023019a033c086810b005e09f42c78cc70906179c0848cab010a0b8c68f87169a473314690c283195d347e0148023019a078c65690a51ea223420aad0c302aa330c27884f70b3633042d885af01f20c2467c4d1d801e0a14078807d195a32d465f81770d22282a688c88702a6056c66184f109ee166c66085b111d133d665f90a501e232b462a81751e45250e65d827d04fe179c6468caf1286315217bc023005203c477442e385c60bdc66382e7134533ce688815a85ef)) (q (ReplayFast.packedGroup 6 0x1a477f8f630bdd053e02e8e07225632cc657808705ca00f475f414b91921ca2089c7711d7a32cc31f8437054e3482084c0f71dfd030662a80b7017a02fc08481111ec60302088c077005600640168091002a32f4662847b197617f4885410980d21f92060ccad18aa32d40ba80b7017a03046588109196e0f24089833d022216742d78f130406330400187590e4a327a088c33d195a0f2462a814b017a11c42cd811109e21bac2668cab0f2a1d143d087811eee32cc1ae923c822731540ba8722822311c4089859a821332b462a80c1196211c40a581090b360444089c567197a11ec65d860d0a0a143c13e86831982069481f906b11090446238859b09e205d405b8077213620341df8e4706920d443938988821332b462a8175029616bc8008cc1034a3e84306860b197613dc50184cd0a45030605b80bd017e1efa03bc0771976044c65580c1090211ec3f18cc281830554661842903de04440848ca905c603ec0608cad03ca1502060c14f198e10a40aa8cc303de04440608cb100ee32ec0848ca900be0b8c0118029001e4e1462a8cb51e8209cc3da87b71d3a1cac28a814d1e4509ce03b8cbb02aa330c08881131956225c3f1414f82aa330c03b8cbb018232c42fa81ef0222042465482e30362079421e8cac8223055466181ef00ee32ec0848ca909ee330427880c11962055466182e302220794656800f0ce231548b48cc68223042465480c119620d1403b8cbb021232a427b8cc109e2055466182e301f6044466384290ce223a42354111818232c403b8cbb05c617d431e883c81830554661811319560444087810919520b8c07d8023005200bc0f780c1029e331c2c78429093209f4066833d1df207940f88cad196e2b4c2cd82150775053e060827302aa330c0f7807719760424654837918aa34cc0a78cac8ac705ec791414f86f2315403b8cbb004600a4468827f050e23dc7a840c184e6055466181ef022632ac03b8cbb021232a41718563029e03046638567197a022430340c1821232a42b1814f02a2055466181ef00ee32ec02f82e301f610a424c80c11c8e34422b1c27302aa330c0f7811319560444087810919520b8c07d802f0ac631540078cad03ca0de4663858f085209f419e846a86f301dc1bc8cba8ac701dc65d8109195209cc0aa8cc303de044c6558111021e0b8c07d802f0c7a180c0f281f1195a32dc38b8563077e3ac41a887ed0e121b142ea8cae8e2f13c403b8cbb021232a427b90bf198119c624c90be8c7b05546618113195602243f1460380be11ac39d8f5d067a1edc003827d0bce2022139c155198607bc0898cab021232a402f82e3004600a465f8ff5091632b406681e50ace32f404487b90e4233d20f7c0230052033c06e80cd091632fa0aac1ef1d5e09cc6588109195207cc03b8cbb09fa0b8c07d81551df217ce04389a282ab01dc65d89970e2e055465a8603198d07be1398cb100ee32ec0118029196e07bc2f980cf01ba265c65f8cb51dfe331c0aa86038bd617de1438cc48be732dc03b8cbb01f6042465481ef03e613f417184291df10ed62f38d6284e709cc03b8cbb076a331c2fa8109195207cc27e82e301f605540058ef8876b0ed465a8109195207cc03b8cbb09fa0b8c07d871708523be42f9833d068e32b449c8cb68be71c5c0848ca903e601dc65d84fd05c603ec2a043b5821232a40f98077197613f417180fb132e0ed462a800f195a10a42a0c1770f6110a6017808711cd107e2fa81b0876b265c0848ca905c607cc3df41b19ffe464420f4113836232dc0148429196a008c4cb8541019a044c658810900ee32ec65483b508ea23b48528c55195a3abc40543b5836232dc7578429196a265c1da41b1885232d40898cb1021232a41a381b0885310a466381131962042465481eb05c600a438b854104561efc62a45418852331c0848ca903d6021403b8cbb00be0b8c238849309321cec65e8cc30f6e0f9427e84168363265c0898cb1005e15040d888e68a8301dc65d81091952008c014847108ea033465f80f1214a315476f8cac885301dc65d8113196217d40848ca908520d140aa4429821232a40898cb1068a01dc65d8483021232a40f582e3010a044c65885f51079055603b8cbb021232a407d80230052033c06e80cd197e122c2438cc31fe632f2089c1af02aa0424017827d0646135408943b5821232a40f5808505c603ec235874102ee25fa0aac1af0be6042465481eb010a01dc65d805f05c605546638429191a120c1418c550f7232bc390817b1e4105561da8cbf035e17cc0848ca903d601dc65d80fb004600a4246932d019a32b467a80f10e42315439e817502a90ed613c8541196a06bc1da85f3021232a40f5808500ee32ec02f82e308ea181c39c8cc70f0217fc66286911eca0bea2a0c1af0be6042465481eb010a01dc65d82e30a8232fc13f8607050a32bc663801118a915060d780770212008c01480f71dfe15022f9c0770212265c38b8cb50a830a1c21443b58a8233141da8997086d0ed62a08cc5086e32dc2a08cc50bfe331c0f780771976120c4d181b180ee32ec0848ca9010a07ac07d82e31df213dc66084fd198611ac0b7805f0e721e84399874903620e0c7bb81bb076a0f047b78cac8a8332dc0d780771976042465480230052187421487170a8211c423a80cd197e) (q (ReplayFast.packedGroup 6 0x3c65683cf05f232f41808cb907da013c048847500c609ac4bb806501ba01dc110800d05721ee466387550f92080c251816f088e059c0b28f5f258d09ae0078cad00ee168c2d2897d198508860078cad079e0be465e8077060232e4032804f058208841f6847500c625dc1ae8ee30ed2105c278816d067a0a241358cb086bb037403b87590f9a3b9410184a312ba05bc0c5844702ce3d24660430188ea018c4bb800f195a037403b83e106020664147816702ca32bc278833d082e1ed47718e9d1dca0f3c6bb892f257a32c2180c00f195a0be465e847512ee037466085a503160f3c144820319621d643ae89110f02465417d8cc70bce1a1c87042b7997632c41808caf04460adc6638901221a31543b4800f0efa32b41e7909286030b7403180dd08e201dc4868cc70926126465e8cc301120f9418091950e721ee477285f11d3a1c847718cc5082e24cc19e841512150c0603b81e903e632b4654800f016e315444b87b50f6e3a743958f23082a05bc21b42b785ba0bbc2498cbd0932330c04480dd08e2251c62a803d0fda23d40f48cac854f0bbc6638493197a126466183e50112088403180dd08e201dc6218269045e08dc6578cb305b60adc18084f50e723b9466e86910eea3b8c15384170832190449984fb09f213f42fd8ca906fe31da180c24717910a8665a8691093618744cb8497091e331c3568cbd054208bc11b8caf0c1232ca150c48f197a022424a8cc3092e331c3488471132e01dc13e8247036a31540078cad0fce0f3c6548e95257a2512123c1f303ea31e20dac05d01120b842388c8311ea42a401b83eb0469056e0ab8cc308ee037413f8caf007a056c24b848f198e32f41438cc50d1201cc3d287210e5632e439e87cf07d6129c2cf8cc1085a13c428685030a1632a473f81f304fa0cf45384157892a055c0adc1ff050e255a0abd08f198212540348cb5054210c428b850f195205f412387210e7a06d4655808d019a13dc0ad8cc502ae238c65c42a187d632e401f83f3197a125406e835d00e507fe0088f4680db32cc65a82a1196e0f240c38c8103ee0cf44cb805d00da01dc1ea879f04f20c044f989fd070632ac0dc81bb03fe1d643ae878f0f0215841ba42a185b6021c0c38c8103ee0cf44cb806d00ee0d3c1a88349054232a40d18741079e16244c4827910f11626238833d0e421c9c39e875b02b2080c278859d0b1216be2cd8cc28b1f32d41e7818719020cf44cb8077011e16bc65b834f06a20d242c78ca88b5f09e465a85af12c609d41e78187190207dc02e806d07460b7c1ea82b113fa0ad40d1842f1d9516be13a8187132e0a8465b82df05620ad475b85919e721df2150c3cf030e32040fb833d132e01b403b834f06a20d2465481a31d661e043c983750ac20a842c7c9890e421c9c39e875b1d7221ac8908caa8ac30f3c4cb92c91282187c691454185063312180c42f034500460798cad030e09fc657803d01e632b407b8cbf00da033c03b83011c0e00446598071198e318c395862319521f3c4178fd919850c0607b8cbf01e632b4640827f195e017406780771e461c941808ca9069e32dc1e3806f19b60044663430184fe32bc6318301196514fe6268cb289ef32d427b87270f2218740368529031a1bd4431833d1c9e0f1465b834f06a206a437e8a0c89ef033c17a44a587be031c33f80cf018e1a1c40384a488c701dc27884f719520d3c0b6443d85ba265c03b87250ed23c8c28a816f02fa10de19e816488530fac4cb8935094e3314346912f198d0de665c803f02b61e944f3435d8e561f3c2398e29197242a401f87a512121a1c4bc41ef807a0b844cb916900e632c439080690ee20a9c33640d981b233140f7869d1fc907be65a869d091a07bc1bc80cd011e32cc1ae88b119610de6032806718aa06a40be886486bb33044cb869d091a10a475a83790e420f3c656800f06b910a633d8dc486f30b744cb87691d6a1df439082f3056e32bc147835d98aa0bd60c68f2285cb0fac89741ef8d3a123425d8cb50b5e16ec6618cad192207a44588cb10cf607ba171c64918a907be1e7899700c20b74644891b19660bd462a40d9998a1a7424680f703de179c14885ff0bfa31546588cbb096e12ec13882e3198216bc2dd8cc3195a324406c81871afe118c65c42e3831a0b8c65c845b197a11ec1f284190f6e1cac03a828d11890b8e01f83e1031a41fc03a8ca90e42019c3d6810902221062138c4b70afa12ea0f7c48d198a1a74341415580ce265c65a80dd197e033c00a8eff102e06946638cbb0f6a17ac3fd81ef01b232b406e8cbf02aa324a05bc07709e213cc0b38197198102ce00a8997196a037465f8817197602dc05a8ca9115a02cc27e8cc31ec601a465885f1068a327413840b3915a32a400a8997196a037465f8817197602dc05980b505c6330c7b18069196217c42c8853f08310b8e4568ca9002a265c65a80dd197e205c65d80b705c606943fb80690be232c2171c7b30f6e391c39582e32185055600a8997196a037465f88171976036465680b707a632dc172815519610b962f88c9d26d90b8e001807484e70554658801501ba32fc06780671dfe331c2f6936d0ede1edc0d241ef8ac233020d2c0cf01ba32fc00a8997196a3bfc6638817019a32ec243909507ca32f20aac015132e32d406e8cbf019e) (ReplayFast.packedGroup 6 0x4dd40338cbd195213f444b419980be3314352827083173184656417983d207cc6568ca90b6e44220adc59f1f861eba0aac65f08dd052e111803d1f721eba05cc06b01720332084c5e701b2331c2fa8cbb0912205c05cc02d0855018e2fb805f8016315400a805f0bce018c658806903fe09fc65780b9197617ac663810902f102e60058c5502b60bda031c05f002a17b42f88cc7251a32ea02fc05f12c2017c035806900ce1874838920300c502ce9d0803d18d5018e02f80691962019c8a68ca880bf017c66380150166018c65840b38172017c66380150016315403b8f47029632ec0aa8cbf090e32f41f290950f6e1cac13c827f195e00f40c58075016605bc0b2415581ba062c671414b802a01dc40b8423197e052c01b823504f608ca0a5c00b18aa005440b8cbf0d12052c3d740b9802a002c62a80b9196207fc13f8caf02aa062c65d881702b632fa0aac00b18aa02cc0aa816f27260d3c1398cb68317002c62a803d1ff632f42438179844e32fa05cc05f198e0054031c0cd05d600540058c5508e2018c3898cbb102e32fc344823d045232cc78e8223195d018e0058c5500ee02cc0d281550f6a05bc74e8f9d02c9017e00a800b18aa042465f80cd01ba11c424b8493093232ec65e8cc31dba02243da8ee30f6e3a743958ffb007a32bc13f8cb10016315403b90b506f63c8c65b833d18c20ef4007c3d31959003663f8cb6801700346628015001632d400780dd197e205c0058cb5001a331400a805f0455018665591130371017e65d800b196a0a2c657828519620034662801500ca003c06e8cbf0212331c2f6910f0ede1edc03b8487091632f466190bd104e13c465482a502cd003e0058cb5051632bc1428cb1044603bc0068cc5002a01941158471001e0bac1748cc7196e334c1ae8c8f197632f41f284190f6a3a74757826e801f00346628015001632d41158471050a32c40078cad00be331c66984991976330c2f881e92329017e0068cc5002a002c65a822b08e20a146588061051632bc0078cad0bda443c3b4805f1dca07a4661848b12f6125465f88c31981017e6628cb10bda19940448963197a123c30a400b801a331400a8065001632fc0788ee91976017c654800b197e018c0788997001a331400a800f195a019448b8fab198e1a2c170848301721dec3bc87bb0f7207a40f18cc31956122c2b38f53197a0e04659405f801e32b40f2800b197e03c44cb800d198a019448b805f196208ec2f8834511da20f202fc06501e2245c0068cc5002a003c65688a9019a330c24687e7198d002e4cb800d198a00540078cad00ca002c65883cf00be32a40f28177033232ec1d681790316331c2d1807d089506660068cc50d22265c0078cad0332080c3ae87812592080617e8cb3056a0aaa0ccc00f195a168c1008cc28317002c658800f195a017c654817703ca0f3c4cb800d198a005403283ad198e05e42d18cc31c82347480c89f882f311d4101875f1269017e0078cad001632c41e7800d198a1a4403b826b00be0594640834f196e0b7c41682210f0632ec3e784751269017e135800f195a002c65883cf050232bc0068cc50d22265c0b7819919821bd402f8cbb0c4e16aa02fc49b001e32b41008cc30b8611dc0f48bdb12ba256474a8cc6801700346628691001e32b403b82dd001632a4135805f197602e43c187cf126a20bc661851702da26640b340ed8a1a059a05cc997001e22f202fc2dd08ea17c449a87cd1dc61da47d1400b85ba265c0068cc5001e32b40f2800b197611d49b5400b801e32b40f282dd00c200346628691132e002c02f8cc11e5611cc23b87fc80bf002c0078cad03ca0b74030800d198a1a444cb89d502f2330a005c089197a02e40078cad03ca0b744cb8e4520ba13c42f3800b18de0cf41df8cb6801b003c656800d1952017c0f280ed197e03741488289051e32d46588caf02ee25dc1e783451aee1dac3b48e9d1c8e1d6c3be8153082a0bec004849f0e7103b64a5861d01b2331c0068ca9001e32b4078817701da330c242828f195e079402f8065132e25dc1448cb1068a35dc3b489171dc9003630e830109e2003465f828f01b232bc663818b198206642868f6719760a2465c88a31961062e0068cbf060203c417c8cc306fe0a3c657800f195a01940c585a1070612241488cb5082a1d743c083e68707003c6568301001a32fc17c8cc30b42062c30e80d9198e12141bf84f119760e0c0278cb922221ecc3ad894b082b265c4b743838c3a0364663828f195e03c403f828905490be60078cad01da142417c437f801e32b40f48cc312f603b417cc18b19810036180800f195a00340f481e3198632ac28b8cbb05f21f8a1aec49304550c0603b816706ba32fc0078301197632b417c8cbd001a32b40f481e31986159c655435d860232ec03b816d13320664660816f001e32b40768cc303d216842798291196a265c1e782030eb23b8c3ce430182de003c65680650402330c0f4800d197e1224694400d929609ac4bb82ef001e32b406e849b00ee003465d83cf044205bc0cc82010406330c2e1875508ee0c04722816d197a42dc48e83d512750c060078cad079e05bc101875512ee0bbc0b083010f7201843d54301927a0ae61df83d4844332b406e849b00ee059c28685171982330c2e1818b08ee21d44388714801b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24848608ee50bce1dd4392810919720fac82e8fc5197a331c31f8e9505520f041d48f87196d042601f87ae808f02dc65d806b0912042402380d8821302dc65d848900d6002c62a800f00be32c44cb810d1ea632cc0a685e71c5632e401f81090f7a1c943b4807102963a62084c0b7197612240a685e708560f7c9b48109197a331c035810d1ea632cc31f8111198a037421c8447096e3e4c3508179198607a42dc8cac82f3145c2d98d6682ab0794656414d821232f466380b7197612240358f53196618fc02f8cb101ba003c16e8dc50ece1dbc3dd87a30cee1a1c25b844708750436007805f19620b744cb8109197a02240058c5501ba02dc65d84890219044605b8cbb09121882084c0b719761224035800b18aa003c02f8cb11ea632cc82e85e71e4a371465c8eb5007e1c847f840dd8212037465f41098212330c05b8cbb00d611e42398cc7197a024472040dd816e32ec0358111198e11fc06e41118212330c05b8cbb00d604447204109816e32ec035847708fa32fc06ececf197902de03b80b7017a037408484f102ce10bc0b640b780be32c405b8cbf01da003c16e800b18aa265c389414b867a01dc0b7814d18b9044e0cb816681db17d4076410981ba019c4c880b7197e003c02f8cb105ba265c0d8841f01db17c406c8cc681bb003c02f8cb100160b8a05bc05f1962002c62a800f05ba11d44cb87130bce24046638411056e1a12031c1571985017e034805f197e3b3c65e80b700c632ea05bc05f197e01a424480cd005a005466286011f99018e02f8cbf00d2018c661848b1ea60334659801501b2331c31f801501b2331c662848b001e002c62a81ef1a41018e23d808900be32fc034800f132e002c62a8063198a036466382e1016e23d401e8d20816f002c62a8077048e07cc654811302ca1c8403ac16f1e45018e1f2800f132e002c62a8015019a123466385eb0d16235484a87810ff61edc39886250e56239202fc069001e265c177800b18aa01740318cc5002a1a44066847100be0a8465d83ad198e0a9c24c849304fa330c65e833d048e022403a8ca9069e4d0465b407589fa33cc44b80030f6e1cac3d7405f80163154662800f132e01dc03a8cbb0c1a12542478427198e330c65e827904ee05b402f81b480eb179c238800b18aa003c3488997075a331c24c8493198632f476e87b51dc61edc3c087cd0e5624d44178f230b3a32b40b7821f07824dfc1004063801e018c65d80750bce17fc66380b70016315408487ae816f1a3423a800b18aa265c390872b0f5a1f3c1f4407580c632ec00782ef050632bc0058c55007a1ebc394878111a2331c4cb83ff0d0e02cc65980751c0d02ce16d858c80eb01a400782ef001631547a9858f0fda32b2031c00f132e002c62a805d00ee18041418157195e330c01e847700c6331c11c82e10d1a09f40ad833d048e330482e8cbd01121d040768ebe80c7180424b80b880bf07cc654400f80ea32fc65a800f00d6018c02f8cc5051a0a1c6578cb101661c8475a8c6d221e32cc66384971ea502ce0058c55007a1eba03accb5001e01ac031805f198a002c62a80d90d4a12246638f53097632cc1738287196208a4146826d195e3ad401e8721225a32b42dd8cc1031a01d2007c05f198a1f2c65d805f198a02dc00786a501ba32f40a58cb907c203640598cc68297116c25b40dd9976017c00780d9198e33141f280b39d36322a007c0b71976018c02f8cc5197e03740a58cbd02f232cc0478f531e8e32c400781550165003e0338ca90016315476e87b70e560374007871905d232dc1e98d0f1e45003e0f281f1001d05e60a58cbd197632fc02f8cc50f96018c0058c551dba1ed474e8dc4829732fc0bc814a8167018c0058c551ea60c4403382cb195232bc1a280b2829702dc0488f47196232ec0a58681198d05e605b80911e8e32c465f8cbb00be33140aac69f0296331a05bccbb00c6017c05b414b85d6002c62a80dd22d1042601f803d0ee502de06580c9198a002c62a828d050e32bc658803d0212331c887876f1d6a1edc390912d195a1ebc65f8f63090e330c65e8827217a02dc65441098016315401e807701b2126465f8cc301ba3fdc499833d0165018e02f8cc5001631540318cb1051a32bc0848cbb0bea066466380d91fc2052c65f41098212017c66285e702f232fc7f18e2b20ba05520bcc1090016315402f8cc5051a32bc01e85e702f211c42478497197a331c0d28cb907d63fa421641a5893611243d283e30f5e199c39087a9087105e62f380b88213017c662828d195e018c65885e702f2042465f8199197602e406e800b18aa01742388495091e125c6618cbd198e022417588f3196e42d43b493428333017c0318cb1021232fc18583c100163154662828d195e00f43a687af19861c843938eb50eb64d0c3a1800f801e32da0bcc00b18aa017c662828d195e018c6588199021232fc0bc831102970ad40a5417981ba11c40058c55051a32bc01e85e700ba01dc343869f198e0bac2fa8cbb20ba125465e8cc30112056c66081791d7e1efc076c16f01da32a20ccc0631962179c02f8cc503321a7c66380b90bea32ea0ccc70700be33141468199197601ac7a982d7062106660cc8cbf0e0e002c62a805f198a0a34657803d00c632c42f385f50e9a331c3d78cc31fc21c8416b87ad1ea6) (ReplayFast.packedGroup 6 0x3c067800b18aa011c65a80f3195a05d48638070808f00440428cab00120cf40038ca903e2003c0058c5500ee011c8528cad0792448478a4047867a001c654800b18aa011c39e817b02a5011e0058c550e420422008c007195207c40058c55067a00443a08cb4802708bc4c540118022003a006c00704d20d52003c00f000e0c240238cb100263ad4006833d1d3232cc0038f1d195e44f40a54047801a003c00380118016315413c8010801b003402f8cb0801b01dc0b2800f000e03cc006800b008e004c3d6800f000e03dc65f800d09e211d48558897083a331c65e85e70be24dd4662405f80ee0594003800b18aa09fc657803d001e002c62a80070022179c07b8cbf01e600342788ff7008f06b42868cba80271c84007800701e632b4067800b18aa061c7914007801a001c65d851719861434660800b18aa32d40238cb1001e033c21e87590f9a004c65f84770b3e128c2538429126a42a434689e91989004e00680071976145c661850d198232d40058c55001e03d4656818903d2168420a4007996a011c65882dd001a13c400387210f5a3ad402f80ed04da004c20d405f801a13c400387210f5a225c65e8cb5008e32c416e800b18aa003c0679169198e1cac3e78cbf08ea244c20b85e70949001e0058c55001e033c03b800700ea0592003c00b18aa32d40238cb1001a13c400780cf067a001c661850902f1001e16e800b18aa003c240805f03d232b485287af0a2a001c7e9876e80bf003c067800b18aa01740d880ed016e32fa023ccb5001a13c400780cf0186002c62a805d00ee011c0b286eb069e0d3465b82df00be32ec0378721131226140c38cc3195a120412390a5016f3d0400087ae80df017c65d800b18aa32d403b804702ca0d3c65b82df001a13c400780cf00ba1eb40378cc5016e13dc6608f1f198612041239156816f01dc13c816480df002c62a807702ca0d3c65b83c5001e033c02e8283195e01bc6608f1f198612041238e97134501be0058c55031a1d5a02fc077008e05941a6800d0dd6003c063851307ea07b2023ccb5001a003c06780c50186002c62a807702c2011c65d850d0a26146c28b8cc11cfe330c13e90a1084a18046638035198a121401b868b02b6017a023c16f001e033c0058c55008e1c8479140478f5a00340b0816f196a13c40238cc3090201bc17082db198e289c659406f8016315465a800f019e01bc65b80b70bce218c1418e070a7e32ba05bc4810f5a1072037c4810f5a003c067800b18aa01740fa87b9076a053a023c00d09e2003c00580770a2214647ec8e7f214a09f423a8a1e801b003c06780c50186002c62a807702da059c19e816f085e003465d8047196a01bc658834f06a60d3465b82df078a262439387290f221e041ba82fb016e32bc117898b197235fc30f8540816f05bc005875718a901be023800d197601dc0b6816702de003c06780c70016315403780ed01f2084479187210b360812037c047196a0b740058c55001a32ec03b816d02ce10bc00780cf0e25011e0068cbb00ee05b40b3842f02de0cf400780cf001631540238cb7069e32c479187211d6a31cc00780c70bea0f2c6634047801e003465d807702da059c217816f067a033c0058c55008e32c41748fc7195e01bc2f385f50be2331c662869f0bb626ec8708cbc80df003c067800b18aa0ba40798cad03ce0e12023c00f01e632b40f3800b18aa03dc65f807702da059c0b780cf00ba00442f383c7136632f44df89930e4a331c0378cda801b01dc0b3816f001e031c0058c55008e044c7cf800d01f226ec4d4400d80ee059c0b7816d001e033c06380c50016315407b89ad196a388c9b489ab05be1744374800d1961011e03b8167001e002c023805fa14a06b2023c07702ce003c0058047016e32d2023c05f198e002c62a8cc1093601dc0b68167085e05bc00780cf018e0bbc07c82111e461cac3e78047126a10a46628cb90bfa47b466b405f9982037402f8cb481bb002c03b8167001e02de07981ac80bf002c62a849b00ee059c0b7800f018e0bbc07c8211112a011e2cf85ae801f002c62a8077001e02dc65d8047197e043402f8495092e330c66381e903e632b4654811101ba044c660859f1129037608680b71976017c24a8cc303e632a421380dc8223043405b8cbb00be125466181f31952002c62a807702de06340b3850d1981017e05b8cbb00be32c40888ca900d63d4c659814d0e423ad47e04111822202dc65d806b00be32c403b816d067a05343908eb51d3219b20a6c111008e32fc05b8cbb00163154084868e822302dc65d806b00163154007805f1962265c7a98cb30222179c6e28eb50e420534286817985ea33020a6c0b7197601ac0868ca903d632ac04680cc822304340238cbf016e32ec0058c55001e037465481f3198638a41bc40dd808e32fc06e80b71976017c658800f132e002c62a850d0a2e3304661859f20ba10f465e87cd094610a4854410d821a32cc04780b7197601ac066800b18aa0174007899700be32c416e80b71976123c65e8495198642dc3bc8047197e125c663868d05f60f04088814b877632da088c00f00be32c416e89970016315402e80b71976123c65e8495198642dc3bc8047197e125c663868d21fd04360238cbf01ba02dc65d800f00be32c416e800b18aa265c02e80870452)) (q (ReplayFast.packedGroup 6 0x473475240cf8ba2109430840c180ae01340d440bf86362dba05ec6c71a5d02ee33182d8816f15ec2e240b38936170a04fc11920350226018801f027d021e043811902362902043ca6d022e2cb2042c6bb0d860d6203bcca1194a1c2c64a401380d2004a03acc7110bd01ce31b83f080df13149c3406d8a8e40aa031c405081a13949714061873e195c8f2405f8c9a492a02ec6610bc5011e14f8319075e0e441c3403f8b06489201bc39115fd004695981a2801f098409e8338801b03ac054400b8cc2096467b400982e605fc0c68184800f0f441d583af13e5000e22e904b003e476a000c007195200dc3e2800d1962001c654800b18aa002465681750002003c0678077000609fc657803d0bd201c46598721046e1cf40088309213633e2001c037067a003465880071952002c62a8009195a05d400080bf001e033c65a80f905c20b6c0018cc7196632ec06c8e07079a179c65e8d7f11f900de0068cb1000e32a40058c55001232b40ba8001001e033c03b8037196a0b6c65982371e4600443908f79195500de0068cb10002001c654800f006e32cc2f48ce2806f003465880071952002c62a8009195a05d400780cf00ee08dc0088cab19ce3c62008c1b9056215e404f400d801201dc03080071952003c0058c55001232b40ba80cf05463e5a004c001001e03cc65a82df196e0b6c65982e1198e0b7465880bf0176001c654800b18aa000c65d80090e422a0c278846309fa33043388cc28013003c0058c55000e32a406785628007000416f8cb705b632cc1708cc705ba32c405f80bb000e32a400780cf018e030c0058c5500ee1834708834906a24a240bd84f113122a0c3904001800e32a400780cf0016315400080bd0006011c85240038002002c02e800f01f2002465e8cad001a32ec0038ca918aa00dc65880030e421cf475a8e4520ba13c42f384dd101900260038ca9001611fc23e8008800732b401b8cb1000e32a40058c5502ea017400780f9007e00040068cbb019e01c40088003197238ac89985e709e24cf4723880c806f001c654800b18aa05d402e8cb5007e00040068cbb001e033c02f8caf045e0a0c8508cc5198e164401b405f800e32a40058c5502ea017465a803f001e033c79087290f02017c6598f73189a32da02fc7290f02017465a803f0002003465d800f019e381c7088601198e33143458731105a0f041de8cb680bb000405e80071952003c067800b18aa03dc65f8047808e1f9201fc001017a001c654800f019e002c62a833d007e32c402e80f3195a05d43b6405d80020cf401f8cb100ba11dc661849b001a32ec05e80071952003c06780c50016315407c87c10eda14140be405d800e32a4007800b18aa32fc85280f7195a202c65a403f867a003465d80bd000e32a400780cf0016315401f8caf008e32fc8528cad02ea3c8402f8eb30e42426c3c0873d02b213c47888cc500ba114c663405d801e011c65f80f7196a4294656800d19761a2c242882d198626d465b4047801a32ec0058c5508ee11e46618cc70c1a055a01fc00d1976003c0058c5504fe09e401f8cad214a11dc031403f801631542c7806c806f003c06784790e62429445b400d800e32a4007800b08ea120c2408cbf214a002666380c1198500060038ca9001631540bd8007195200dc0aa8037008e1ca43c087210f5a001c65481f3198600040068cb10be6002465a800f214a00fc1a4835100ba32ec0378caf1346003c06780b30d0e1a347f28cc680df003c852800719520314061800b18aa01dc0098cb907c2234c20b8cc109e223443388cc680bb003c8528007195207cc66181eb1956002c62a81570aca183a01fc00f006e001c65481eb1956000403b81b904160eda01bc00d196217cc0048cb5000e32a400780cf0016315402e8ebf006e000c01f803d08d632e4657833d00dd00360058c55000e32a40bd80071952003c067800b18aa0174621800d196a01cc1e080470e421c9c39480750eb61e0465682f305f6079443586550f720e7c0428d1a80eb1cf40038ca9001e01dc1058f97133d01ce1dd8000808f003c067800b1e463152006c0071952003c067800b18aa03cc65681e50f7d00260038ca9001e03cc65681e5019e002c62a805d1d2500060038ca9001e033c0058c55196e07c40008cb501e632b40ba80090c3232c2004c0071952002c62a800f000232d40798cad02ea32dc067827f195e00f441a807100121fc2000c00f019e002c62a805d000e32a465b81f100023b943b487b90e42003465883470a2900360068007195232dc0f8800b18aa017400780cf00021ee439080111972011c01b803d195e01be117800f018a030c0058c5500ee09f42f3803505820fac65e88391975011e0038ca9196e07c40058c5500ba003c06780011dad00460058c55007e011a000c00d196e001c654800f018a002c62a8077010e02240008009196632f40088caf046224dc65c80470e421cf40bd80d6808f003c067800b18aa01dc0848071214a062a008ccb7001631540038ca902f6002c62a8009000e32a40f8800f019e0d0c02f400d996e00346588011008e32e40448cbd001e0214655800900020cf40038ca9018e01bc390873d209213c47cf8cbb110e159c661406f8016315400780cf00e5017e0a98ea11e41011e008800900020cf40038ca903e2) (ReplayFast.packedGroup 6 0x159626a834301960c2c20d456389f61354033806526aa145e1c381cc8a1714dc4a645058cbe38521a1c06900ca142c28b85630aca0a64149902d00ca13541a1857b00d2019c28285db05ba13b22b2c06509aa0d0c2bd806900ce40b42b082990526176c27682dd133623322b1c50b0a2e135403480650046005c77384fd0526097409f454190ca14d44a945178a1601ac034806700ca145c4b88541070e131481f8529205a117c293858705320a4c2b28d0f0ac2158a2b2c0c50432176c9b845418a2e40b40e6451792e2142c2a085168ac701a4033806526b2216a2b0c36906c6215a2a0c38712b601a40328865053214f430e853f0a370da447c45178a16135406281cd027604d410c83dc8a17142c034806526a213540118017028e14540a2450b92e201a403380650a2e256c28d81a9034614a42ab81f70532187429f88f90daa12f42c3850b066e0d8c46c453f80d2019c1aa84e107464d4a28fd1791115146e28b806700ca157c00488648a2f25c403380650a32219468780090b62145c2ad84e11336236228cc4d500ce019410981a28a2f13540358067066e0f7436186bd042622442ad4515840e0f72288c54b09f50e1e2a38387207d143e440887d236621da252c4a50ded14364d789868a1701ac0338dfa89cb13540338065040e1392284c369121d141691f88ee8a07155427d44fd8aa213ee26a806700ca084c0d544dd89ba21b4296886889f31b0c43744f78aea40ea27ac61d04550d76333835c89e3164c6af44ef8276120a05dc0a7017513ae32886dc870f04d41c344e5825a068a270c06b00d2019c16e903289bb14ec29a898289ab4bcc26a892d12e20d9c47c44d5a5e624b447c835f05ea2362269c57b0b7912ee32686670d2512e629684d8895b29241b18a3e894f28d41ce8a8c894b1b4c36a8902893f0c2424f44a3826a40da24fc20f07b9121e09a8e7524a6263409a833b1cc61b0c275805b063e121c9b1448f971612845ca4049a1220122243c31d1cc5121632f84070b023fe21e7c39d079d120e2c184ee8903041427082e285570b64155447f8d121a446f2447d86c62d9223dc54d1c7d11de04c800088eb103c239c65f1b710f3e9ad811d0709037e06f83ce88e3229433488a6879f0f3c9ae446d8dd6148c6b786c308c511ae7a2873e88c73a348b7445d8d8a114e26a84d30069041e0838c20889b308422685e2889712c4355444986da2c8221ece07052507ae9c08c7503ca319a0f1c1eb1a9a078c6a241eb83d607946bc443b87ba083c0664439a372200c02f43e387c634e221bc34f04f910c62668520885f021c4e4811d13c510a61cf8aa6883f37e43458de0883b2a84547836113b1106e07b84ba883313c49218c010a66283220bc707255910262be84ad0d5e11b40748408882b1b2c81081ca8823490c5fc440988da44a423343ffa70e1afc81343e989421a6a1f3c64f20a101b6262806d0a8e0bec1bc83eb09cd03ae12c8303164a0d4c07582d887cb19343278b2687c737746b743e195d2291408e8b40844708941118dae87bf394c22643d1898a41b21e6c3cd14de046408b8b2e879b286c4e5811d13c90f2e5cf861f17390f2625686ae877b18e49c441f19fb6164c0f843b78b2647ea1dac1fd09790eb61438ebd05a10ea65778b28870f117c64d41f1899a07c4834438589720cc21c1c5091fce41a21c0c6bd0d8646aa1bfd181071e0e7452c410b821605b20dcc1b90add0dee4d28bae86f3048c099803486bb1954938423b8aea08ea0e2c39d03890d4e32c920486a31b64903434788824eb2161c65105850d0e1099364860b15cc58440cf8dce033a180c581226d0bf62b993aa85f7151c9be42f98dce185a17bc4c526f50bd631c8f5a81d703ac7fe42f38d8e460a175c0db1ff507d60fa92c485d319848ef42e786424782171c0571ce1039602b8035027e428c20280e485bb1aec8a542db826a01b2165d26302210b263308fd4856f154c8ac925e855305446b242a787fa1162152c30926350a8e185904c8213194c084426b8b9609ac30842a18d92406a139c57f210109c60a4856e84df1544732426d8afe3972135c4990d0109a61e2881484c30ff4945409f8d92027a123c57f273d08f6381905507b908ee82f8f25202508e61cf8655106d08de7c5921a846b1bbc01342338af647ba118c66105fe1d92115c64d214d071608e81c484532c441148b5506da2e0a114c35f06c62f52113c227187e19bc62042278cd219ac61e42218dce148a10fc1e903ce20fa102c39f0132385c16442018cae4e920ffcec90d2507d60fa85350a762f920faca010a5a280a0f9c4c70a86164c69a8fdb07da07c67f3851e83df148c08092b683db01642718e53028906c631a81b0836b0c5c1c78330836319642ef41a5a5560cd20ccc54f0dfd012602481a2832b0e8c2c38e56831b167c8d3418b853e401a0c4c39f07262ac20c2c06b248905fe00e802f028105f607380ae82f306541aa4175853e017a0b9c1072381056e1078e7c82b3165c2e184890a49055e3228799070d05567ee826300b9018e131870700c6053e8228338829b09e4991414b903e2cda08dcbb916ce0d7c59141138bd613fa088c5371e1904367ee85e08213128434940f98cb63852079c65d060a1aba076d2f5067103762f086c106710366204912481af))) (q (q (ReplayFast.packedGroup 6 0x10c22f9cb5f1c0614f42f8ce6713d517be09a8ccc8bdb0bfc89c91c28bd70da44fa440188022d6a2f4c36725a90096012833a84e7083467f8273048d16e61b38bac88bf16e422f8afa81eb03d418745d7a41e29fa27ac9d106d22a52252c3090199060e1b78a0a80cb01940c18bb8874b0e942528b84823713d408d45d5818e085a2e1cca302f635aa2dcc38f07362a8a2dbc12f0b0608242a881e10b8a3cdc24145b59646277c29a8b188b6714d45ec45b18b620d7c1b589ea8b632bb41b289de8b5f09e417c857889eb13d468045ab86c62c1a2d2c2ef0175168e14b8295009e3eca1b8c371170a0e5c55145a182764c422cfc4e5240105fe0bf833881d30e741cf8a7e815f03a40574481835e1cb200bc017090111b600b846c88bb005c22e4453802e114a231c01708c510ee00b843a80db005c03642e3802e0b8a1bcc01706f1164600b932c84e7005c13940e5802e03922c7c01723ed018e00b8062821b005c08640ed802e03b20aac01702a901ce00b807282e7005c0b9458d802e44d22c4c01710c115e600b8b888acf005c7ee43a7802e0e9a2b2c01725290fc600b83f08ac7005c7824561802e4bea2a0c017263d0b0600b82c08a7f005c9634267802e099a28fc01725e9146e00b8da68a33005c9714517802e4bba187c017061d144600b901c8a1f005c7a8450d802e4162285c0171ec5142600b8e428a07005c70e44fd802e3882066c017019900d600b803489f7005c70544f586da45aa272c11d0232277a270c39514750b161628a5b073e2aca26ecbb9072a2c8a224c449176d13561a18bb4894b0e341c98a5a890f121c247c36f06c627aa243d29715d9117e1c8838f14fd106636a811088230db458e440186c62c5a1fcc25705fe0cec14d83879c960f721b8c391071a2aca1a1c36d163d0b762ba83f8839b2ed458f836d1815032e2a3903e818b005c70f406b88321042034c4011d01019e00b813725f100960128bb916920da41b189f9025a2c1a012c02522d604b4032c065141a0d945b3406586ce0dc44f54025864e0db408d4023877e408a00bc023004a005c43288d906c24d2447c4025802e140c73781cd00470bd400bc0c510ca0d0c26a8025002e25c401183d31a1e04ec1b788d8804725c4034806700d5005e4b8834309aa0314034806700ca005c2af802300ea0f4c035c3550a35008e0628864802f0314432802512e2135410680c500ce019401180171a1e01d40a280cb0ab500964b880c510ca01ac01280cb98fa146a035c0170046031409f8487004a0314035806900ce032c42b899b05ba4d3c37584e10a52148a065c0170046031409f836f018a0d0c26a806900ce1584687838711990096012848f00ce01a426a8343002e008c062845f027e129468783d306aa0c2c28440258196031422f81cd002e008c09f84a51a1e019c03280090b6e0d0c0348529091e0bbc01286bf09da175c14b84f509b9032e03380170046031422f813f094a01942ad8008804b123c03380170046031422f813f094a01940048529004a1aec1a184d506160bbc065806b00d21a0426e861b0456187c4b04025891e117c033806909aa0d0c00b8023018a04fc2528d0f07a60d5403280090a520c2c17780cb00d6009434084dd064a08ac362861d0c2a1bb226ec36f163d129624780170046031422f813f039a01a403384a505ba4d3c270852910de1372270c4d500d2019c1aa83a306860c2c062806b0a1e1ba430d931d0cca187489f44a59336215a247c0170046031422f813f090f23bc06288810686135403480671a1e0f4c1aa86fa88bf4d2c062897108be213c24384e1094a209424744e1818a1502247c0c506861354185887d05fe214c3638238890f01a403290f288bf146c4b8438787a60d52062c45f070e25c4062861d0686135418582ff051a123c272848709f61382243c4d508be0e1c294850d090e073227dcd5910461b1c27d8135039913ee4c788bb11321954986891e89cb117c1c384e4891f0d0c062828d09aa0bfc185845f070e25c430e848f09cb13940e6448f92b614dc6ac88230fa62094247811509c30cec0e6448f8d8e41f44d088bf0472227222fc0c50c3a25c41c384fb0a52356428c811509fa253441187d310ba254a1c3c511070e256c4b880c50c3a0d0c26a845f06160bfc146898f1176195424788df0a1614fc8bb448f870e01ac03384e518fa0cd444c88ff0d861af41cf86d5243e148a22fc971018a18744ad853708be139436786f710461b1c1a184d511260c2c17f896b116a1954986891888bf0e1c4ad8971018a18741a184d500d2019c0328023002e13840a381a303ee0f4c1aa845f0d621b54247851f1199117e033845f12b614dc03584bd0b0e133429344e188be256c4b88537018a187426a806b00d2019c03282070346045424784bf0a4e161c41f83a306aa4d5a247c0c50c3a25c429b8ed4836b130415040c592e203140da8562845b098c33090f8818b03140dac06900ca43c2062c4d5018a123c28c84fd0426045479e8d610afe408c2c383a3077e4d3c384822d1cf2210c46c87850bc2090c0da8918891f145c4ad85290686135403380650046005c2ab9357136e13841d183d30b0e068c0a385790e12404446c86cf0c96197c36388731de60e3c24740c58686135406580c50aca0c2c25b865f0b69) (ReplayFast.packedGroup 6 0x1892309c4a90775165637780150d72159c2ca9256892f1bac30e8659002616b48f586ef004e0fc41fb81cd09520fbc34284970932184a2d6c01307e2187432c86210b5919c6255837a8c4312ac00a858e860b004c1f886590c3a0c1482685ad92be1aa2182c6590c3a004c377802707e20fdc25485ad0c420c14324c3bb266118fe3fc93af0ca22afa182c61d0cb24c1430e86590bca394c0b391eb09320fbc3128197832e0c12312c5730b810c3e545836d061d188600991eb0dde009c1f8861d0cb24c1424c83f70bbe17947c186b9039a12a41f78613a37a45022d6c30d00260054258c4ab019912a600a861d093b0c2c682861320990fc630e86e92436172c13c823708060fc49164411958e2f7404c8a6687ef187431f43f196d6486c02d85cb002a14fa1bdc015020f12c406640138cb2041c00981cd8c3a487400a831b04ba38b42ef83390b9a181499c40138026041c0e69140861f2eac3278bb483f31bac94041cd8cb2005430e830b1a0a1abc2468ec1061d004e30e8659243a041c3778027002a12a40e6835726660de401a815d04f614a4009810709521bbc01383f10c3a196490e81cd06ae0054999803502ba145c24e8a2b07ee1b3c36381f908220db41bd449d8cb20c0c12c82d31d7a0a521bdca3f162a2c6c58c85ad03fa162c9c486250cae29fa0fcc6590d0e1b1c30e8bab14b624bc5d8892b175e18842c58c870bbe4e241fe82431566195c22c820523a63bc4071849d03f24d020e6c3f10dde004c08386590c3a0fbc33b837b22f607321bdc16123fe361c2c6867b1bb90736009810709521bbc013837b07e21384367816f067a1bbc1b68b17162a2c6c3248b1901fa193c0e6464987e20584338437b8d9e0fc4363861d0c92296c5d68bb117662c1c0b0811306f519ee1f58c8687e3005430e831b07e119de3778013020e12a401386ef0aae058429486718d9e196430e83ef0dde1b1c270864906da2c5458d8b1d0b5a321c9c4850714fe0fac32b8d2b0b0e49fa2d6d32f163e0e8c33785ac8c9313845d58a5b175a2c1c08e8621190e4e241fe8ab30cae4142310d32f1b422ed41d185ada75e4a6a283c659190e3eb42ef44a98cb21874232c30b093e4bc2168c4c523fe37746c342ab802a18742f285df081a159a083c0130dde041c25482ab05a2097492b42d18cb21bbc23292568557187432c86ef004e041c00982ab05a212a410d850704ba050c2d681c31d4e0a2c25791030d5916b64fc836d13bd141e32c861d0bbe4cbc00983bb095318741858d051d064132232c2bb020240a2168c40720c24e1a15dc0150c3a179420185108557041c37785070abd041e37780270cb2005430e84a90a26155c2d684030816487401a815d0576041c13dc1a9034e01f410e41078556187413d828b209a16b42058403002a187432c82ab0dde009c289851707e245f4083845b0e5909ee37780270b5a102c32c85130c3a005420184a90aae0aec90e803502ba06ac13d8645209909ee00a827a8577196430e830b1a0a1abc3108d24855716b42058403002a187432c921d006a057428b83f10dde12a42898557004e177c06a86b90b2a192414286590c3a144c82686ef22f6155c23282ab05a20aec336d2a31565192614d81ab0c8b0c3410e4591a01e005430e80f3a68e164407945ad8cb2005430e93730bba1ae451e85670b2a09fc13d86ae8a27005430e8357080e12142ee85cf06f112a6254806f8a8e01ba254c01302c2196400a861d09521634643840308164874289846c8b1b17341f144a980261bbc32c80150c3a12a4201840b243a00d4268851325b209ec7b591ea8a2738ac7e286a68953004c32c86ef002a18749b985dd0d7e1b042e68b6f04fe4c1c96c827b1ed61ab213dc4af09520332067cfcd08d1004e32c80150c3a1ba490d8b6b0b96016c009827b019e08da13dc357245a09ec2d640cf8026144a063c0c70439004e377921b16d6016c2e58659002a1874009858d019d144e90d85cb0c3a100c6ab422188c24042067c0cf06ae13142bc40cf881e0fbc2af82f90442033a009c01524362dac02d84030a2e172c30e86e9212e4b84009851306b519062088bb28c7f0d3432d8d0b081118f61ce811d0541044e2c5811287ef407c17d83f71bb918ae1b68b308c4f0f1c2d4462587322412311c6cf2201188600a861d091a03340ad80f11e75124638884910c21184e2c883dc896b12d476091ce8c23131c2ba82708b5b13ec2bc41e7a07a210a07ec58b0d8e20c44198ef3120a38343ed87d703ce03f41a8450187fa136207ec85d0982136407e84ff0a02054c72485ac8c0b04f4308434d8cb647e2110c60d0c0a08841a68dac89d34de427445138d7e144c98e42e385c613b22c6c27925ba0eec30e830b0c5637b402682790dd200542ca807d0b1a184c066461b9bce2f3a30cc5931a81185e32b82048c2304a401a409f8982027a305c30907a916561918e7a85fb16542b482fd22c2110c8ed46098ca64a42089c6f10dea0474260907d0fa238343ed81131aa50e16260811d070a136a270c4e114b60e74583460796920e54576444f889e4922301d16d06c64c0a059c58701651806500836916b5085610a85ff86120f722feca67073e2b1a2fdca67073a2c722fbc669021117d660588b915990f2632d83c887a3150c1e844318b26)) (q (ReplayFast.packedGroup 6 0x2bea1f7c36307de2d8c3268496840b175c36393b315a21fe44218497163e28fc58a8b210d9e36fc10244978d8e1c143c4836314920474904863c87df0fbc1b186b517022a7c52786510c790c1622f830488c703a4516839b147d0c1630e926707fa36e4325810f0cbe0c140099051090e0454103849f218a444a182c3fd00261b1c41b90d10bae12b43ea84c126b62c6458a83051642018425084331fb62c6a211ca8d07222c0a208c4a708c60e7c52043ef86c60f3c527410f96d6097408743e1969e0db4579410f8026043c96643258d5209fc1f7410f96d6004c2c8810f04ba1002087c6f516d6097490d861d06164134792849b1a0a199412183fd0dde009c32c810f07c2004c192836316323b1c58d43ef8d4e44cc30a4385873a0e121f0c3c91ca60fbc0dcc5730371043e3738b6b2436016c32c85cb0026187490e825d06164134792810e864b0f84363832487c32d1458f841114990c961f0865106490f862118a90864b0c941f0842394f628a4208c317079d0f861c8829f21a21acc80a432595d22a441f0839b20a1043e00a861d099a11749af83250a0e043c39643f780264b321f2c61f15950d568a28a0a8693100c9d942e387ca2c7a168c5cb22360fac91641c5838a0d5215dc4d103f108ee32f82ba8163101c9d940138162004c9a5834903172c8430f8b1c82bf09741fb40b186de062c168861f016218740af8407080a36445f98a0717ba08ec1c78b928477194c36388311c1a194c30f86c71806451c91d92370b0e2fec2a8823b09a5057e0c582d10c3e0c9c05880130dde1b1c00a849702be108c50382e3082200fa211c0130316108a0afc01508462fcc50391470bf6057c91b82e317f6097c128857b0aa213ec27344238c3a005437485cb04f248cc6ab911b1fca108c06644978c3a197c28993b30b9645120c5c2d10c3e02c400984a90c3a0dbc0c58a0688c70c9c1cd84a685a30dbc168441189920dfe265857885a3104416880131416004c19380b106fe30245fb8463080e2f84224864f002619bc05886c7002a14345ff835110861fe41c78b9488c7004c1bf8c09064e02c436382e304b22b2c1cd844905c60964565865104be005412884fb0c3a125a1bfc0130822301201fc26f007d0b8e00a861d0bc2179435f85cd0b9e1c1c1bc84ec85a302c4009861d1416062e2a38dc305a21c1c1ab411386224aba058c0b108220dfc00982e301630dbc05840fd853e062c7698646816302c4089861f08222fa2058c11301620e3c30f83271726002c22f40b18226104405880fc87b712841ed929081fb187c367833d228e2fcc601852d0982193407e8bfb0d8e0db43fc863d1766210c53391a920450f2e5df86571575044e1b780130822044c1cd838f072a14fc23183ca8a7f004c5058acb20e62eda231c113002610440588bff17ee30248d1832d210d044e00984110162044c5f6801308c6143e2968bf688c7118c00986cf17ee302426085c90a0a2f84327850e8227004c0898bec8a1f1b1c90b4113802602c461384110226118a24bc8310ffe383433792150c8642c42c38433074615c496585691fce1c1c99883d68227004c3678327067a2ffc5fb8c0901fa044c328864f14d22b2c5f080a70dca1122231c013180910460098349802a187437482792466446c7f2928c8163004c25480b106920dfe30f934b16390d2600980b105c74d2c590418385fe3b9a058c36f002612a40c180b12285060e00980b103050716326865515bd06de54483911601057e32686531825040e1cd838f1555031e1cd838f155d02c60b086eb0162152c21840b1818e02c412e85948163004c37780c704be096412e84a90cfa058437580150c3a13341a486c10b9a4cbc2b38b6f074609fc14082e30b0e34ac6af81b720ba3f342bb80b119322b440d7810302be07dc0e2861f228e104467e41c58d8e0dfc382875317da2c840e28a6885c7118c30f8b1d158e0b8c1cd8ef088c71b1c28786c7167230ec57086cf073619447794349899a031c128825f04ba004c25486ef002a187429f84630bba0fac69585990b5a005430e80cd00fa0c24107860b06920a62063c161002612a437580150c3a031c32f8ea50b7e152c2c685e124ca125c03d8fcf0a2e184e1f5846c8b7f031c75285958e0e004c2548d7d0b3216542d6c4490c3e19022cac707093e0e9a063c61d0bbe004c2548161265e16342a580c70bca1bac3608e611f9d143e22f8acb1f4a3022063c61d0bca005403d80590536068c28783d321be031a2bcc25f04a200d2285c0150c3a33dc90e825f006912a630e86eb010309e488d84270101065e27d81968933084c86785bf0a1617120e6cdb90e0e499c2e281cd0b81125e2a581611f7606a410483de87ef005430e85e101ba0fc62e685cf0c090d5661d865115c107367c6826a832f0de498c4013832e1bbc01380130cb218741f886af0d4e12a418681cd0af6126488c41cd8c3a196498286590af6073400a861d243a13ec1ab8354839b006c20681cd05550fc6338801286ab00542e58578860b29fc58a8459147d0b8e6018651158d073630e8357002a177435f86b905c5065e37780270cb2187407580130dde009c1f885ad092e0c1430e86590d5e09fc1fb825f039a12a42ca8c871ca6184c1aa861d0cb247ac342816707de065c8f586850932) (q (ReplayFast.packedGroup 6 0xe44178449189222a441c98a28892312441c98369139d12461b489c086e32ab41c98a32827704140058370804304ec2d0937104ba008223ac62d24cd11ce09d85a125311116523839f15250eb659e8393148d0bc6522836913890086010851a848318b423941cd8cbe177a0a4c7d30a010416005810480a3014402583ad0525044e308844502921242082c0170dde18b42e5825d25062dac6dc83fd0c96197c9a581051f123a1c6f8833b0d86045499c83eb236a1994089826b077e0e2c1eb922b07b20bbc8ad917b0481044e31691b50cca04546dc87070c962dac00b811304d63da42de819d039909063638819102a1342089c6c7103211d4828871d1e1a134436a869505e22d32082c62d04ba36e49a5864b16d6172c9418017022640b4743898d1be2041402c8241030a10148da826b1f6a3da48b092e905e5044e316825d1b72197c5b585cb250637c419d805909da4ce41f591b51fca044a276c62d04ba172c9418cd9080a1034120802b09d9090628f8241006913b666c8405081a114401a44db877e349225ac4b51e190fb62e983ec89a7005c17944d18d8e20dc78687d50d621b5426d8b7489971bbc294924310de07d2180cd69231903164c6818501890366361830101b112d69108e0485e30bc454c44a98c0a140c19d40d9863a181406c851e86e7376c1b98dc0893f19a440888431b7e1a52232c51f08c9127636184cb09071324062447f87220e6c581441f88fe107a008c0110b0a120a063c0c70845121e2438a59072228d2243c393073e2aba008c2070021095612a80608907081c923849f015911962b1802f01890b36166908c88ab084c7d7425b84b642ca1aac3550a6e14f44f643f795ea14dc57843e5823a217200ec01d049a4d121edc6d107b50d564f7853b16e109c61388363237d09c65a9836d15ed09be185829b22560a62133c4cd20d215a47f391d10a4908ee7ef8149066d08ce1198391071e29ea119ca9107362ba20e4c26702fd062e361831f256d05fe19a833b026e147a0afc15f072e0e34548415f967a0e445494061863a05fa012d1fd14f5005e30e818b045a005c1fb815f03161bbc012849706a900961fb8305002e09bc0e4861f07ca0fdc0c5823317c2062c00b83f704ba187474384650d82009494280608393005c1fb826f060a057c377818b0d8e18746028c03158e17f411d8bdd0e0a20cc3cd87c704e207241aac36906a907260af86c703920c6473690fd17660e8c1c5427184ba1b1c5fd84a108aa116421983fd1c5a4a0c06e87070d7e09c211dc18b04670974119823a87ef062c30e8f3087df1bbc03243db8da61b545bc4233863e3a1a0c5c01707b608cc0c540eb8cba03aa1edc0130dde005430e849d023509be533861f14d1055e1d781568467005c1b1815e83932e5430f8b9282bf004c5b0861f16c900965f4861f17d9005e005801702be009200bc3f7004a119400b81c9004a004c2db8486802f005c18286c708be206438e88311c1a08cc012861d094e0f6a119c1c90c3a00940098017094e0c145b28b5915da08cc137848684671b1c54a839b10661fbc5b18b5f0be62cfc8b2829f2016161c0d787108393009423286c7002e0c1423188311c1a0fbc01281c900260d8c2438b1f164249a411943ef8c3a009400b84a70d8e118c18288190e3a20c470681c907b71b5436386f506c62c7c58d8b21162a19a483383a307b5072630e80250026005c25383050d8e2d8c54a8b6514922d641cf863f1066210c3a887c708ca07245af923b0b0e08cc24341c981320e7c250901708b210cc1fe84f7098e15d42b78115035e072200bc0252436103400a8b6b002e095430e865906ae100200bc6ef0026005c08d410f8c2240fa00bc017021d09de13b8abf0c9e2b2213bc6510cae2f7a087c013021e121a137c61d07de09bc1ab84cb0a15057e2e5801504ba057c20684050a32147c302824184ee0abc12043ef8aa204bc1f78482894f172c058449784ba4b6a232c01502be40b41bdce87064b101418e86048093160c733812f040e078402481da802f2dac01286592436187400b83250cf20c2c1bd904c802f196490d861d06ae2dac00a85cb0dce005c6c044018a3e0fb63028336840b0efc25a410f804a18742e580b10cb2119202ac6cf0e1d00960058013004a2d6c2dc802500aa0974009810f25b61802087c055004a043c2e5861d250609746dc865f1ca62f5c1fe8ac100261b1c2538a6117ce49dc22c4055804a004c2004025840a09741f68055040a004c377802480ab081412e83ed040a043c377861d24ce36e41fe865f00aa0c1400992db0676497408a9051092e0e4427a44978bd62cfa1f6c20504ba081430e92671b721c1c32f92651ca60cd419d86c300b20b0413840618d8e0e7c0308497086614b48db8fdb17ed015602a83ed25b609cc7ed855a894f1874933833b00b2432c0a04497a0a60cea239c25d08e511d637785e926050fbe10484171e6e3fba102c20507ed015623a933900aa4c9a102c6f504090c161828c090ca22b2a182c64d0caa2b22102c45f060a043c2e580130bae081424b8b1f1642194436786c70ff2210c1f78486892f004c1b18b6316ca19441b186cf16c61b1c3fc836f108627ac1f7d0e320cd081600982430bae1b1c30e820507fa0fbc58f8aed147e2c843348651271e) (ReplayFast.packedGroup 6 0x3640908b5a829f0fbc9668123069a009209ad2cd0236048c01283ef04c6026c88e833b066a499472981310d860b040dc4123804a0fbc2f792cc824314b409d834881b32d342968b4e819725d47c89027024604cc2b3402582be000c1f786ef004a036498180cb07de057c012809b0006048400b814b1e1a04d4368813b16f9052e3289235115e01ca09ac65f02aa3c341fe86b10542045412e814e81970fbc0af80250136000c09080d9002e2a64133865103d23c32012c15f0006005c377813502960fc45858265019608a4328802484533c340aa86d107fa09c42e5862d2765032e37780cb001608a4138864d245109960018606826b057c00183ef002e1bbc037813502960f8436985311e1a194432682290196009209ac407026a04bc27b415f80061bbc132930302bd099e377930282bf000c0af92cd04ce0c0400b8f0d0da2000c09d8b6084cf000c132815f259a098c88e833b07fa04541338b7107ce2da2133d11d07fa260400183ef04ce1934327807316d9099e00b8f0d02aa07a609d8b7282bf000c1f781e9024304849d8815e83d309940018017089e099c15e8aef001607a41388813104a36d215ec26707ee14dc1ca8b4c84cf2d441ca8af484cb0fbc6a392cc83e704ec1ed41e98dde032c005822906fa09c209ac10909460e64575839d148d048616583ac82130af422240d992ea04d406c400386ce000c5da40ed8942194c084885522ca1a6c8a882e103d23ab2001c3670005018e047808b05ad000e96680ed0236000c214813b0d8e2edc8a38a5b271e2e12001c11b01da0b141f7806300064b340f986d5002e04849698f0d0ca213b2090c54b076d03b61f78003259a026e4c0826301da04c4090809b08061392076c2630cc60ce407686c1162503b61318981067203b4360826483e7160416d40cb80160964055c30305d218dc4a7400380c6032c1f7854b03e602ac1338209025a3fbc2a58fdb0b26000c96843a18a96099a0f9c3670b5502ae1b381f300c60fbc06586c7074a4b344c0826301560e843fc8843223a13f419a833b176e4ce435e83eb24d246f2055c0cb07de4b3424b80aa874b0ea41d242678ae6164c13343a987de4ec496641f38196018c1e883ef1cce07ca065c36707521bbc96a83ef00c60d8c583813501950fc6377814b0a6e2c2a1d4c3670daa005c1d483f1081e0b14786440f87de125c1d483f10daa005c204c44f1e190ea61f7840909460ea436a80170d8e1bdc21c882288131b5400b86ef081213841d4c3ef27621b5400b86ef0dee208c8cb83a9249d102678683a98c9e0ea2031c36700c50e3658c852d162d0c1e3288a8c80c71b5408d8063060e4b3425a83ef1b3a04ec00b86c70dee208c21c8429071a0b146dd4307860e0fbc03185ab069b097403982f1003200b468c840e860f141c2d540f98cb218dc204834d0792124c2c740ab8cba40dc12b830320c603e409882d9060e02aa283c063096b17bc1f7406382361b541f78017259a018c70286c70dee208c21c82c5096a194421484ed916601ca21cc7d31302098c88e833506760ff418f831d022a04c401a84df080629749d78bba80c74b3408d86d507de005c09a800f00c60b1425a407380e60974360932480c7003c32883f111660362007c0631302098c007903919f6103428f438d871a4a8421c8bc283cb059c28181e482370fbc37784970235036606c833689cb147c19a44db884a12762af92b6827304e40938566860f1974183838105a50e661cc8395147110be32686690456463491d8bc10d2510a6328864d15750fc6328864f1569021e217808714310e8632683978c9e2efa1c6cb87053e2ada1bec66702110d765b08a9506ba2d921a5c4e50b3e28fa1a4cb7b16f20d7454d43018ca2193c54b42f18c6e2c92165c399071a291215ec399072e28a215cc2d305b2381c89c4261a04e25d41f88f90801f336404d805d0d82003a075c63701d508962e5858c83cb14440b3c5cd0691042e1a5810a82ab14dc1654105898e223a06dc0db0d45031697b8acc80c72604031409b93020552021d34b020a04ec0218d470136002c8658b9107224bda04dc0430276026c06292db040e3a4410392db04b6263423282f904fe0ae2062c13b09b60414381801700160dc418084868137010c09d8d470dde026c783812d040e432c2ab810b034d026e021813b04b604144c684650ba2351c00b800b09da10a437b88230fa618b494182612059010e9a580430a52002c09d810501364b0c974839f072209cc529409b808614a409d809b0b9603143169282818b097466c902d131a127420680c4813704ec02185290016041417882732485010e9a5813b02ce26340e480310a0e1bbc02186e7099e109495b80230abd010e005813b02ce26340e480330562141c1e08105002e1bbc248855b0c5a376c6b5825d03760c9c19d8da9057a0894122876307420df46c48fd703a2366c683817703ca010c04d45078042059e0b385018c5a172c12e928309eb40b402c8fb4885313d41c9842889eb29541c88a2e89db1b4c36a8a9b073e292a0b3d34b04ba059c09d898d098a1b9c19a833b063a181421281ef09a3138c23a40c58dce07bc21280c489232d2c99a816882cf1244374831b04f239d41ad812902cd1246082800b05e10dc61b8839f0722295a178c491073e))))) (q (q (q (ReplayFast.packedGroup 6 0x19c0c48ea502d209cc04e804304fa168a04ec4b30139019e0198189007a09cc03385850bb6100c0d9817e80cf00f40f4827300d600cc30e84730bb2176c752833b022a019c5068a01049e280a033c033007a11cc0f48ea51ca605a419d908b00e900ce9a58033007a44740e0825d00cd02761018a0c80cf178406e85cf0b9a019a019c03d03d24d2c01e872f007a44740e081c9003e00cc24884ef03e609b48bd8189037609743168d4927320b3c33e8061194a37ac6fc8d6d1a1205ec04e420397f22d9c0dc82a883e700f4139803d03121cbc25941e9825a4e420dccc0d17c612846004189807a00ec0c486590c6a0084958927a8313009c01e410d802e3b6201dc207025a00ea079ca0b13fe128450240b581ba04f408640a9816a403a01ec0f30152097475281c1007a0cec09e8335063a100410a81890337110c066418984ba03cc01e83350d8633640dc4177877e0f5a079c03d04ba0cd419d80a91d4a0704192825d066a1b04361803d01e6055627387070bc503ce01e8d4705ea1572054c03d04c6198419a831d0d7a1b0c6cf8203066a0cec09e86c1204e4e9a030d1a3231d01362c0846e807b00f412e804d2032015e725833a809b013412e80611d4a00f4185829b0c624e62026c03d009a02a4145815507ae39d41df404d80ae00f47978057009a0ccc743404d866e1af437c803b0426155c026403b80760f6205acd9301e502a619d819b2031016619a831d2731015e31b803c809b39d4026405180a20d141a08d5c80a335446d8403d807a014402c92b9016a015c0bb855b049202a20bbc6f924f61af410a8ea7066902d602c8051051e02d202cc05100b200f40bb825d0676066c1ee822d181505de028828f0445016616b8db680a300f4028805925720fe41b882f50ab6092411d8a1d14460624952405980a200f40bb82650716084c839803b022a069412e8ea5066a0a5c18e837104fa010c6178c2315c601620d2d1d7181505de028803d03d20bd412e8ea5066a0cec14d8297063a045417f827d008629e46178c23174e2b8c0f94051807a18740bb92b900a2069417a850515a208a460541a584ba0cec0bb803d25720454752861d0ab206945fa8beb1816093e9b3871e82ef097419d81151d4a263430e803d04b61194127826508aa41cc294837102be05da127c25d1d4a263412d84650676045430e803d03d2093c0d2815f04aa0dc40bb4255866a1af436182ff0cc2080a127c2f50aad092600b8c0a8477015c2e1422986e20bca0c4ca210caa275a0bbcad105e630bc6118059898208a2026d337035100f601e86ef002e01342ad81f500b2015c054c0b507820c9c140828f049e095c39b8d9b1ad60ac40bb80a8828300c400f814082173ed419d4059807a1bbc02681f504aa010c12e902d26963ed402c8d490cbe4e6400b86c71ab2208c414871d0311034e26c8ada809b00f4069810b009a0cd4752831d008608b413e8294845b013419d8ea5033e06440b780170dde0f04193828505fe0abc05490cb22f501360b780170dde0f04193804d05160a04867917b0aae095c116898d08ca00c46e082ad02da0dcc1a28d6a845b0a040b783c1064e0cf415683728217034c08582238676066c9ce410b851e034e12e833b02623a9401e80170dde1b1c069821322f6042c021898d08ca356441188290e3a057c1eb818985de0bfc56887f90bfa121c333869482bf197c2018d488217034c12e8335063a3a9401e83d300864e62069c03d04ba3a948658ea50dde0b1201ec03d04ba0cd419d86c101a63ed402c85e081a7097401e82f5045a43e40af865f01a607dc109917b14d630345f78c0117c60624364929081a73a9487b40a99ad637041a2837280af124418d805680e3122420d403d85ea0974752833b007a3ed42ad81f50922012c2808a0d0cfa089c6b6817b194900f612e8ea5066a0c7419d82f50c5a00f41ee819b273100f61e0832702de0ddc3c6876104b60cd418e833b06120a4414382ff056202a401e819d042645ec111403d87820c9c0b783770f221c9c3c787590f1a1d8419a82490b3a0e2c11d810b01a601c47de803d19aa33ac6768f7b199509268bd85570447089c33e8dab194a088c01e8248858b155c7d74203a3560b4a01dc3370216068a01cc03b007200020f5c28b070d02d619d804b1f6901c61bb878b0f223ad4393912d00e23ef405a8cdf1992455467040d383d60ddc3c5873d058a0b2c069820285b7016402d833a85af0a3c0d2819f06750b2e62b8c5b1f2e3162162cc6918f63e5c63a42bd883e37f46f1868d1bed0a8636085d107d909c64e589f1271e27da133c29f202909968678ec50aaa0694145845480af0cd419b80571c6d07ce26081f28453351c1508c2283e70e4c15041e997ea2fac2958bfc82bf2b8c04d8c1682ab066c87a414f8bb60c9419a400fa23a138c007414ba23a098c27a405185fe40dc12b80511f6904ee8db8bec826b1bac2a581610861048e2b385171b6504862e4866f242a13cc2fc40258da21b4c5e54003800600945b141098da614c478640d9878a1a52012c00302420fbc36392cd0236009404d8109246a1fe440881210006005c09d835d1691009608d802507de0e8406c412187de000c96688fb00e50366966812300060fbc00b86c7023607cc09a81090296053c3fc8f0d1022) (ReplayFast.packedGroup 6 0x2cc33091c30462002c17f803c8167000c06a80b282632cb459a841915f102ce09880070dde052c30180070282052c5688131000e005c0a784630a521b1c1b187f90e0a2d8c5248b5916b62a5442187530cd2076491d8d7103ee02ca0a7cad10006001c00b8b1f0d9e118c36387f9093d052e568800708c6134a098c00301aa04c20a0c47d164104c609881138a5240fc82f8405022504f609e839d0736270209ec9cd073e270a09bcb1f073a489c58f4131802e001c56886cf1e1a03a4256412da49a2c6a085cbf70a6a282a069c0b50216136406941299b3a0db41c640d381a63042092c6550ca62afa085c65509be1364518811d1509034e05a865701a5039e505853b17d903762b9856a81af14cc0fd40cf8ace117205bc17d22921712029c053059902d605a8c0f0cae2b6205ac6550ca62b3a03cc07915aa194c573409b8a9e39ca03ec45308821cb496581d1257643aa003d34b000d01e632b865518310146186805080eb143c5f6406589763a248e34057801a119a028d1030895012e31b92ce8087154c82340418a523f240354005848a0014125400785ea001c24b8040803f01f410881aa800f001c00f825b04ae026c330804320c60c741594043a7520b4a01ecfed087900ce2a581f0803f0bd400f803316ce2fbc2fa8b9680670084001401f9a8e001a007cc350b1630aa003c007006601e400f800f000e00f401980f1016e001c01980790086007e12e810a800f00841dc801f0186085c003401fa05a007c02580210772050417a825d066a13d417886c30d7a11d47c080cf000619f40f78b47044e07d46f4401fa05a0bd401080510baa012c007855b04ba13f419a8fb509ea1af400f84750856015a028d02d05ea012c01083b904ba0cd47da84f50d8228f423a85e30cfa192c0018b47044e31446cb8c97030e09c2025c00f0086012c27c83368097010c007857b0252012c1bd84e680971b0c2414043801e153c020c02100c9003e010821b001e030c1dd8033000f0494020808b011a070c0038ce510a1003e021814b0086418c12b903701ae003c021c0b501ba40b401083b90006086c03a8033009644ec41d80ef1f6a0a3c1408043208e2214586805116ad010e0018fe524f6221415e804280eb00841dc800304363e0403a800705ea22144ec89f713e2288c627823e81bb02d417a855e816b097419d8335016a035e36086c3064a055205ac33b09c6336401080b50c720192067c42d1bba38d205fc5591b7a157a04ecc370b1630ba039c3470aee245401a407191d626544d8852b134d01668cf856a80872b9c6208ba9170622e461240339d4e01fc025833a804300840198ea503d639d2019c02100662634743825d205a13f435e86c11c96010c0cf81910a46035c9ce85e08087392c0258042807707541ee4021a69600ec010803304e6152c67f81c9042a00c426780cd1d0e05942cb84211be9008601d802104c6198419d870903ae43da010c2f500b200cc01d80210382081c2af809d04163a1c06686bd1c6a12540c5405987ba070401d81c9003e00c401984fd00e2079402c812d25b60b348894059807600840198059029d01c681681c1007607240198021025a157c184828d1d0e057c35e818b23a2150202cc0310dce136a02bc18f112100ee12e803b0676015c01983d91fae34d202bc2f5269602fc02c8071019e04c402b83dd01ba41740738fb100e62072073c4af01ce11a206ec0bf00b201c409880572435033e16a81c080e30c2c02cc07101ba0162038c131017e01c44c680cf06760cdc776831f01ae11a41f98502819f02fc098898d01ba0bfc911825d20ba0cd40af80d7019d04c6098898d017e3a1c01986c30d7a0c7c24e825b08ca09740af4131817e097413040dd848202fe9a582f501ba0c2405f8137027a09744c6803306760cd436186bd063a05a4098856302e7108406641698abe3ed400f8ddd1f02148209ec25d017e04dc82e8611067504de05f814f027a0374184898d00660a3419d833509fa1af418f849d026e16640664137826e149a09ec0bf01ba04f40a7c25d066a0a5c18e827c827b00cc184898d051a0cec19a814f027a1b0428f819b07f502fe4c68033017e10940b4825d06764ce423a4169854206fc18f831d095102fe05f81690c5a097401986e706760cd4361831f093a09ac1df922b0a3905a64c680dd00660a840df831f063a12a400f816904fe0a342b24169931a00cc15081bf0dce351c0c584d10675016612e8058826f064c28e40dda05a3a1c18e8333052609f474383330c5a0a6a05fc0bf1b7a00ca05fc30b017d035e16d8184817f00cc1ee8137041e05dc7528e7501ae0c6c05f8161033a05a406e80c904f20a0c97541699f264bb4292413787ba00cc10c80c3026e157c0bb8e7501ae0c6c6d981290acd04de1eb83dd0432030c01981771d4a39d406b831b0dd63f5c06e8e39069e0b7497f40dd8dd60d6c117846d02e60a0c1fa860f260d02760c7933502c9019e24584b680af196c38484610d5e0b94355403d8e6e015a019c067006600f419d828b07ba081c39b4067806600f409681371c96010e2ff807e80773a941df403385ea00cc01e8043204600ec2ad8e8f077d010e2ab8d470ab900ce17a8189007a00cc021858504e6100c0d981c880870974019803d08e6499472981e903ea)) (q (ReplayFast.packedGroup 6 0x194c55a4041800e00dc8a08041006e008c003810f0112031c00380170126009409180d2811300dc08780070046010403080170226138406380250d8e206441887f51c1a04841b68b1f164202241e2906682432ebc5da81211765044e01b810f0046001c063804100c2009400b80d2821f010401b8023000e005c049811309c2043c091ce0506da04b2089c0410af64042087c0251e1a03ac187410b8da61b444ce4105a61e41b2081d05f09ee0de42ae40938a8e024a030c57b1b860622020c007006e0104063806101ef009400b812901a5038e5e68b1e81a71384786404181d60102030c041000e00dc00b84e101d6031c1798085008200dc011800700c24502063c2e306da031c1cb8bd2818f194c3268bbc80c319840bc805d24ca0f7c0338fed1b3d0166375857302ee0e0c30c4041808200dc0039140804b1b4c368862b0049010601b80071456005c02c8085027201640208659178e012c31b82f1009e0a5c21b8060810b1bbc96f4061806e001c1ef8659009618dc02781870c8a068a02cc041074600dc0038a2b002e016456882f300c21bcc56886c72201016601b80070046016409482f1000e0f7c0208659178e0e8c00b804b0c6e013c14b84370352068c2dd91eb0cca3a2a02cc1792649010601b80070046005c3778041016e016496f8084817328ac17940b7825202163678ad114563c3202cc6eb02c2152c00f80851cae148c2cb80b880830bc401b80071456008c00b83fd07be4994729805915a201040b08085030a020629482f280b3016400383df006e008c3778659009618dc0c3804f061a087408140599ca6499400383df07fa00dc011801700b201040b0854b010a0612033c1610a9606a202cc037000e008c00b932502f21b3c515827702523c32020c1290d9e1bdc41187d31456034c786403b8b92099a01bc03b05fe00dc294803b00b21bbc01380670046005c56880b70b06020402040b78dde04ec8dd8885040e211a033c26d00ce091a02cc03b05fe00dc08980588127131480f82fb02c23774112840502a9016601d82ef006e001c00b827708c6016496080890616039a02cc007006e118c13b803b05de005c02c91bb01120c2c09d4059806e09dc01d85290046001c00b821300b2475c185884700e9022633480bc80b3084c0bc81691f760f7c14885e0807700dc294809300b2160c044866105b202dc0639243007640aa063c66120dd02de2c1812f040e04140ed40898b0600dc29480230dde0204773804190ce490c020902b081a10140938122810304bc1039395010101660bf8093006e14a4011800700b202dc92180b30aea022205bc007006e016423180930a52008c00b86ef0d8e15ec05b80c702364afc01e865701320354059810b0e0a1d4c07180611ae1038e33e85290936171403085b503ee33c419781ca818f02cc0c44059812600dc2948023219e031c263857500b1031e17d91d1021d024e0a580370dde024c77385151109024e01b827700460cf400386ef0d8e118c06a80b30cfa024c8dd888522f645b40628b91027612cc382883102de058418b829f0cd21e6c3ff82af21fa402c6eb8d5b0c8e37348b383b10766038c261409381aa00dc36390cf2582039c367866923b24402040c583243100de04982ff0dde031c0138023006e1ba4316827908ea020416840378dde031c0138ad1000e005c01b86ef004e2b4436782f320460e8c10686f7107e3a2c41485870e3a458424d823d029e11fc761406781ee019a040c6e90c5a0202063c09305fe001c2318017018e04e656882f2820706b42b681a2818f0c2c049c023012602ce3168dec8127001c00b86ef02fa02cc2c18027018e198416982d9053a023c75e809302720ff41498f1b025e252410386cf03b60e8c37b81af098e208c3e18e8b107e161c965843302061c0c22b8b99071e472458f41038d9e1bdc41187970712040c5ca418b8aa2043a044c4c5205613a404441899b020bdc2628543011302240fc813e82fb031c0a5c66102960b4a063c6ef0166009c568817d000e005c01bc6c71ab2208c414871d0ff200dc063413182620a4a059c0b302ff198416982d91d7a3fb414940b3802e001c0be817f0165061e14d92cf009e1792059cad1016506160b081a91b0e013c980417f8cb218dc44692f082fb3b9c0038017204a192c32c86610167134c059841082f70acc169417982c2152c11241778ae613c20b4c2130a9605840d3415f8d8e188a098c17907a9016608280588237271c29a8a62807b16cc4ff4023807a046c0118661007a002c17f85150571008e01e8007002e008c098815f02d208cc54e82f282bf008c09886ef2606001c0988233153a134a098c03d0046001c00b86ef06d20d8c098802702ca0d8c36a86c70dee208c0af8a8b018e1fe2098c007004600f41b18a8b0daa046c00b86ef01aa04c48b6815f95163c3437b88290e3a057a0b4caed1c060dbc2f84165825a399c4ef4023807a008c08d414f963e0e3c5d2414b8566499492d41038d8e1fe4326814e806f00dc1c7839b1552040c556837d154900de58f803702960df40db415f963e00dc2fb814a8273160c02e8139251d053e3298b9a82972a041c88afc8263108c0984037806e2a1a09bc137151a195c5934141a4a22c6a09bc6530caa2a02059c13707ae0e8c8c6403d8006) (ReplayFast.packedGroup 6 0x12c03c80c586160d4c25581068167156c1e681f5028602ca057c71b015e47c414d407980960314762850d231607540cd80e100f2303410988311c1a301c785918881c33b142be822715c6462c99580cf15ce30c459d8c3f188230945d485c9053e130418b8d8b0d6d033e10988191db6440438e85870746170407f849b21a50316025934903aa02142ad81f504e6050c1e680b3844e19f46a14085810a4d245714085a6922c8c025934903360754606934926561b2c2bd870510321e6c4028acd044e3b6c2c38085174602cc61e4085972e05d4605404b818a02140258b1b06da06fc5d840c5810a012c5ff8ac516360e6c32a836f140a07545fd86d1018a19ac36380ed02be3b6c2948194818b07545fd8bff158a0e6c5f88ac50caa004c36382f30ff203f42e48bfc810b012c06280e100b6040c0099349004e495c3368641019e1b4404280d30ca21352070c0c500964d240dd80e10026009c0918b19160e28fc367858b07690386025836d269203140dd86cf0d0e004c3638027024601343368baf125e24ac5d98a5b1ab2162c60a8823097a29f43398675040204ca062c0e103aa012c9a480c5164229fc32a80ed0a7a45b40ef89de81db004c22f82f2818b03840ea804b26920dbc0628a0b1596077c1cd813b02fd031636380f308be05fc29b80c517222fa432a80ed021d05fe009830505e503ce00981df13a2281c1cd865501e50386070804a82131bdc414871d00c903860ea86cf002605fc22f86c701c22fdc5f9865505e61fe408740e18a62162c084883f1c1e12f453e86550cae0bb410f80e108f225a44b68f3482ff2b2c5619171158d05765018a0b24f2281a099c21f17a1012e9a48c0102ba074402d9349164604cc92b80cf009505769a48b2303a24d2456681bb24ae2ee431b839b17f21b2c0138a6b02ba015c0bf86570fa62f8c0d4919317dd0576294815d22f507469a48b2303aa4d246068acd180e302c5cb85c90cd60e6c32a86cb04cd02765668655210a2fe2007c22715c61fe440c8843100a4cac76d8351001e02746188add02ea2e820dfc1030377013409941b783a2075c1b683068353061c2ae8068830f07942e780b080b7486c3148b6b00b609e417c8517245e15e2099c30b1a0a3a0c1a9404d8dd2486c314804c819f15d40d4404b804e06dc01381030d96006c0398ae5106220dc70687870036009c02581610cb218dc12f8649030d012e32c8637243a1334375804b019e159c01a82430626321c1f58331206a06ec93081be80e7196431b921d1b2a01ca081c637099a0c2c06a8d05209a097c24686850b9616ba026c27905a100fe263865f00d2101c2ae925b09ee00fc08181330099057632c8637243a4ccc1ab803506f2057413d41e582ce0de424241a98352370a0c2c01305e503ce363868705e60614294806901e5077e2ba8dc283b718b42e581671aad0136220804c83af0d0c0e841d58c5a172c6cc41d39ab220a438e91b30cd60e8c8b1869880d301a41ff837f270d00c62c5803082c71b243658b168063169c83c91a68037006c0188163077616220e8c429157219545e94087909a195404341c9858e44020e1c4030816145a0e0cc0b05862e5a0dfca79023a308a0ddcc1f023a29d20dbcc5f146d06d683b83c71cd506b629581ac836706ac1969002835b015c1e1907a831b0e540c641ab8b161b648e98f0f1de506a626282e700d9069e19191dc83130c2c6e9902e82b719a4605413f800e06246c082f702b604fa0b4cee704e605a425241898a8609cc0c4415b864604040ad419f800e152c13980ee819b1ba40b0854b019906765fc926d1815066e0cd8a8f07222c120cdc39b071e2ac2051c2070145064e0f3835082ff1fac421817e831f130490981b4831b1b5c335881904d244020c2c66b1ae105fe2c586271e05015e36c858b24fa474a026c58100ae01320bec08b011a16140ef41778fba24c20b4c57f05fa13342ad416582ca14f458d415b84f2480a0acc5290afa1262066ce130199049e190812682ab468458f40cd82b60334291414f82c2151c17d815b084e15d41d340cd884e033203ec07d006903f63f9884301f9052e60d8c1d0b163c0c80285a882573f4425240a38256028a076c38f0ff1020e41587ef10521c7441187c3010603b2097c4c700b9049e13a8b6e821f210c408818d246103f68d384f31bfd01667ed905d00b103be109854b02d23eec063807b028d031e01882ba807f399c01f4069899201a2059c65101f902861ce8414813f193442340638a5e027a01fd25f007d017667f857f05fa0332020c0410016008a027cb8d0a5a2e3a011c023006e01045b5862d016609e414b80ef06210106020804f059200dc0039141009e01047338037000e01742db812280bb001c01b804f0082399c0128017061e1022027c037000e4504087805d009e010401b8023000e04a4063808480bb00dc0039141009e0104011812700ba1afc36085cf0cc2416c6cf80630142074c6e54127800e00dc00b830f0243113c17940c7841205840bc854b003e05642f184b7082d013e01b80072282031c02080370046001c094804f0109031e0208037000e005c3778027018e465c1794113a3622caa027c20924ca152c0b08fbb034e013c99c802d0c25043e11a80408143198402e85cf0ace02846cf40898caa))) (q (q (ReplayFast.packedGroup 6 0x1400d87e124ad0076002801b003e00bc00e401b8096007c0028259008200bc8a0812704b2198400d8d9f014a159c5898034805f096433082ff0dca029402685ed005e0a4c093856700b5012e00f80050096014402a80590cc2437a02cc00b04b239bc0dc84b314be305c049918b02c2198433e8227177229ac6d280590bc617942e683e30c3a14a46b88435187101661ef8d3f065e2c8a02ac259024e058433080550bc617949a6828702f5015602581c32641012e118804b024e0aca026c275009900f67dd8291051e0a24169838116dd00be37581a6804b02ec0204005800a004e00f906b004e03aa002c01f04b2002c028800520e600bc02080cb0afa04a401280410026198401e80e30c36193411585a501a500f622480131ab2208470688230fa60104363803d0226136442e84c107fa178c2e3881b065605545878b1f00aa0f14115403d80263564414871d10461f4c9cd84d907fa019426a402f80a200147628c0d00a20014762802f003e41cc330800b04b201d460b8bf9231600f42f2861d17720164603407580a20014762802f003e41cc330800b04b22fe4995918b007a178c9b985c70c3a01dc0d28bb9180e193402cc18d164500f633e82272656462c1fe92a9007a0694603864d0b922fbc2608b2309ba067470c84f30652368a017c01f00160964330800500a215440828ec5265600bc3658b22805f007c762800b044e017460b90730cc209642068087005e0aac26e87f922022ee440880d8800b4d2400f800b04b2014403d917b000a01f46188c1b18522ccc00980410c3636d402c882314e61f4c9ad83fd00e901f603e8013000a4d2403d917b003e0ad46ac882910421c74706895112aa2c645fa836d085d01f6002934917f100169a4807b003e00142ab8259008206e48bd84b30016089c33e8df880ef462c5918bef09ba302c326818e807b2fbc60584c10c9a13748684005a69201ec8bd801f00160014606801326561bdc41587ef1042383441187d3007a0ff422480758cc2496c026403d89b22f1417f814a800b4d2400f800b265601ec2ab917b04b2014400280130dee20847068075074601dc320825905fe08c401e813080ef004c37b88211c1a01d433e866b24f2469c6fe858700ee025c069864d17f901de6d583a302de0ad41e082ff0262379414482df01b601da002c01f001619f49a4807b04b2089c002917b0aae36ac5f78b231772300419781b4800b4d2403d917b0aae007c12c8dab00a205bc15a833d07820bfc372805906ea3794052878d0f161e443b0873d0e4e001449f832f194a350c0c88e4b028e45f46b681e301f6054a03dd34900a2007c12c80cb008230349a4807b003e002c995805104b2032c02081b90966305c33e822718a60b2452f87f922022ee440883c50d2d01ee028801f26920964065807d008201ec606407d8462094c159407b80164cac17f8259019601040dc861d182e089c8ec81fe80eb1b64781918920ce30ca02cc0a70cc6081c05191c32112093408f807c803b198417f8231042a00741594051a692007c92b80238cc2008a026c2b30461012e12c8661046217b401ec2750565008e12c82311d7a17b200fc07b009600f401181610a96014402080c1024e11b402c801f029a031c0b985788047012c03a8059007a014437786370cb20134013921d01f2008c12f8087061e03da03ac05900a2021403a813706da02241e5407580a20164025803d00ea16dc00981290241021602c8051010a0164028804b007a01d42db812903b6004c012840880eb016401e80510026012c03a804104be094405b80878af615440cb84fb080a139a03ac059007a0144009804b00ba01d4042c1b70c9a075a03ac129017101762a8806880b300f4025805d01c2049c066805901dd0176025803d21b2012c0288075054a1cbc011825f04a2114c02e4075809600f4028850d0426004c042808700ea027c8eb408788c6004c09c4085809600f40ac804b007a07542be80510d9e143410980130dee208c41087d31c1a021456b81c5010e026c3288c2d163e0f9453b409b946a2b6c1f28a8c810f074c67791a6810b118c0c2403d807a450402840798d8e1fe4421866b2312345405e403d8096031402580510dde01e401e846300a2012c09f807b0082090c00986c7010a1bcc07381250ff2127c960403d80a201ec231803d0082090c00986ef03ea021636786f71e1a208c05a8137010e1e143e991ae807b012c028807b0082118c128825f23e2090c00986c70b3a0cf427d86cf15a23c3429492bf099600f408d906d0e0a045407286170132176c3a980fb0202333c06f81ca80f71414025407982d20a94097406782f2031c03340518096014409a807880cf01640b0854b089a019c03d803508da0fac2f1828f0bb9016e32f807b006a059c201828f0bc50146042804d010a016c025934900a2009c07c8b23004e2af48c58bef159a026c6038bb918160f1c7d2409ba3162ee45668be314d6302c0ec8751242102160ea805b00a24d246069349180e4d245fc934923162af436c80850caa2ee4335930b220102169a48acc80f30144036d34924ad016e028804b0136021431b8659266648741ab819724ad01662bd806c80a3012c03c80590616016c32c835300a212c202cc0e103aa0162070c7e104e6152c2a1816880f3) (ReplayFast.packedGroup 6 0x94453f865500362c6c0438b17002228fc23188370faa00f42be816727660ff425c8033005500f60108b150c2e0bbc86740118042009c12f88db04a2021c58b800b1dce09cc145854b0056004408a810c8037005401080131646001457683690076006c00b8021001629fc32a89df15da1b5436386f710464e9451f803d162e011622f8110807b002c31685cb0162012200dc59d002a00840098b23000a2bb40058a7f0c5a172c1b489df0d8e236c294916d025a01a42628e651caa2c5400d82a7147d00c62ce865516461b1c4088813274a209451f86f702ca45b2009c639000a00ec37f86f90a521ae4371802b002600c401e884310921f4c3f7804506c2011c0cc87d916b5011e002836124f62d7c2c5916501622d62022c6cb0df21b8c01586cd0d721bfc2948e5f13d6281c18a8045033228142c59165016227fa022ca010982206c2e48a08807b00c400980150df21b8c01586ff0a52397c01d803d140e05748c48a050746408c0cc9009138e28044e884c10caa18f201ec6f90dc600ac72f8021000a0d845b0918924f20e8c5af90092046066454a8a4908c62d6c32a80628063004c00a86f90dc600ac35c86bb0dfe397c010800500762bb458e89df0cd60544018803d008a38348c483af15f50116128825f00421be435c938914fe195472f8b1d0cd6277c371802b101e011451f82a50e5e3a9c0568ddf05de1a5c0a0820d033215fc0ee40458fd21f4406b89071636066458b403d800a19f40b58d4e80630054010800515da277c9c48a7f0056054401d8b1d0cd6090c2f085df0b4619f4383865f1c0e07b48ae90911a2e33440c08c47039e3532009c0150df21b8c01586b90dfe14a472f8021007648e48418013163a2c5c58d866b0062064c04a801a80271be435c9389002a008491c816321061be4371802b0d9a397c01d801317d22f9c560866b0b1619541cd8eda8027420c37c86e300561ae437f85291cbe00f432586550bba2b1c56283fd002500f672f86ff0a521be4371802b2106008491c8163007a06cc5fd403d8dfe14a437c86e30056130484180212472058c00281b3158a0e6c5fe8b5f16861b7200ac03b000e0054022804b0c7200145a4836113f2420c5d886db062a1b2c737802b0b1600f45d9866b24f2210c02680472712113c76d40478b8e1ae440d86fd0982011a026c64d176900f6022863300950056022804b0c721b2c00285b1072a0d7c8418b5f1cde00ac00a8b61007a002c32a8a94802b19ac00a86532109005647d8b59002a061c5ad404b800a4b5c0028b4906c62ee2023c55317590116583800515da0d9c59185b10c7201148418b1a808b2c1c0028aed06ce2c8c2d88e6f005618e402287010e0613840d682b7162d01161d58e6f00563c0c42587a70b1618e436d804514fe002c9c48b1f163a1ae4326929d0dfa154c0b140458caa4c5477981fd02c60adc51f403d9c7e11ec2948057005500ee002803d16ca2c8401d8021176d00f601e8c0d000a11f201ec00516ca00ec5db802116421b2c31c86f90d724e24565839b007a282c737802b0dfe0c14294855503562ffa01ec03d000e2c8201ec00506c22d9201dc00706be2c82015c02b000e2c62012c2ff04b20092015c6cb00562fcc0028b5d06c62fe431c86f90d724e24561839b00762fdc335865503920ebc5c7403b800a2d741b18bf900762ebc1b08a030c7248e45f286ff0a521be435c831501aa47a4643824314c60ff41e7403b800a0d7c5ae4035a08e18ec80c81a104dd00be31d80a8805b011c1d791748057001c58c800516ba0d8c3198bf8804f172c31681cd0081007e4e189cd0c2e2782007c00f06aa2ddc29c8b7e8033001c92b401589821b5c2c5852b06a2064c7848843108a21243e987df0fde41f427f85a9008a05c4209846a801f0d544f8400985fe096405d4005800e0024002934902ee25ca004c009001e04d400a400f801e18cc00280c9005248cc00a8681029e009c0398236802b003c13c86e90c5a446c4918004801f00140078cff002a01840cf4015800a003c8398cff04264d2406480910d0a062c6828cff003e436c0148019028e222400a8e591136259c686804e802b0054179401f805200640a380c90d0a022c04688f1132a089c43d88aa801f4d24002800f02c21bac0478231019211443428d05003200a4016802b221603448c5801f21b6005426680810a45007e86d89b9125226f446582270075003e0029349011e08c4068801501921a1468290db08a2462c038800f02163c32007c00f13610026003806d0012001406480c304f218b49198f27254d00260108005011a002469a8005005200640179349000a03243428d0501921a14016801900561144442855f003e05f42b0401f8186022c0468219189206f42388d428013001400486c3003d0026002802900320024017c4510289002600486bb000a007e0468091190a0324048808d1895002600280c3019237541ac83a3011e08c43428d0521b64d240688015001233fc22880b303ea0bca004c019018601fc0648dd50aba01ac004888310fe46cc43c4005800e001200ec45301b9006e9288b20802719ac0c940058026007c00d801d000a00bc330854b02c20824112803d271100be002801b0fc2007c00e818324ad0076002801b003e002c330801d0a96049c033401d803a)) (q (ReplayFast.packedGroup 6 0xda40068009163e00bc53f801715f500560198001804e0054015836f02de00043168c06802b009c002802b06de05bc000863717061b5c00c8023002a19541cd86cb0c3a19ac012402b800a2bb2013c16f0c720002012d1010ff2311200fc0070036277a00bc391002d007634380088037006c002800911f600740258d050c6e000418582a3091a10ea00ec0090c6e0004386800516be19648069047008639bc35c852916b600ac681814923e9006e18a835f0012196438686370036135c00e900d208e49ec35c86e30a52340c2ef802b07fa090c26c83850fa21f4c706801f23ea2ec200fc70d1a0a47a4332835114c90076004800b06c60c543658b97159a233c605401b801218dc1b083630e1a001400d8973141a012c5f78d050546061c24682048037002431b836106be1964386900d208e18cc35c8d03003602fc4fc84070311006e0048633000a010c01a8bac802b001420e4013a23e44aa007cd130bbd002e12c800b000a02aa006c16f000e0122000c0150042003400a800100121964682830b0d5e4bc424680c301e9003600a872f0012197c0098001000a00b4054803d1a0a0c2c6ca86af095e003403f92a704de18342f384a72436050c0078045017e116c69b8c651a6234f401c82ea802b004c002801506d6001c5764015800a2d22009c00513d50006002803713d600dc01889c7006e0004009854903321be437085051426284450786c9098200544e9839f142a3e9419f84ea802b0094009c019004200dc00d8001142e006402389e5062a0e7400989f7144a276436d83af14464c5c78b90668003000400a8023003100560128001806e2744000801b006e2832000c031088e02bc00380990332050c00a800080371bbc00c8021003a1bbc00d401d806e0074009800513b6277418c89cd0d8e0ebc013401d806e216401889c30dde0064363804113c2090c12c825104be04f44e680990cae007c41982ef0ea20f741eb81f70746071c77881af0b0e0072024c01b1645011e18583c8806f00140238007006e0dbc5764037806e00145b38047806e0da41b0803f800e2c8a01ec03d06c20da40038a42807b0014528836f000e28e201bc031000a00f4524803d033200dc72f803e808b046408b8af0807f00c40108143000a002400a80a9152a0c2c13783c91e3611dc5ac403d8062066401b80210286397c00283610012005451f830b015209bc1e48a7f1e3611dc58a4037800e001401985b1169100ce1b08365160d00c62bf9011001100b631a86f90dfe1ae437180b10ab1009e87e8b1e804b1be435c83bc802f17243378651053e0c640ab4015869628045308117162d004e04b80eb0011004636d802c801300ec002801500260044365801b001200941b1803716b2090c12c8653152a0e6c01382ef00a6185c524804916b6415c41b871d0f0e1f5400b8b5f264e09cc08a920a802f194c00b83e8804f00dc12c8a9516b2094412f80270a2a2922013c3dd0ca60e6c36588330ea2026447d81f7042602840ec8b5f022a2d6c250860909f61b7c22c4025801200540098011003600140128027159a002c11886e505fe096470383d50526081c7f64027804a00541eb801107361b2c01d800900262f8c329802710321c740dc82ef0d2e004c0ad803a804f0094009801500220e2c00d40258026002400a8011003600140128acd001608c437282ff04b2381c14990751fd90096004801317c600ec1d18653002200145b386cb07361fe442186db20ce302a004c0090d9e0094002801100120d8c5ad802714920e7400a8013003600c4002801100120d8c01d864d16c500c61b18005002e23ec0888f0d02b22d7a013c005002200241b180150026006c01d8207004e027c5b14027802e002600a80130022006c365800500762d9c013858500122b3432a839b10321b6c3bb80330a2a30040048acd0cbe0bbc0188c0719ee090c0e0403382b6033a018c00912e604ac04e40278026004401d8a6b073a009c56680310c9a302a018c03b0026004400a8231053a002c60386cb1032201402f8c0a804f00940098bef14d6004408e839d000a2d9c18a865f0d9600ec11c87870662090c67b8c0718160c541ce811d0d9608e43c383310caa206440284eb00be1d3c25f82bf086612048b940258026004400d8975019601bc02e8259007d006e002848f000a2d9c1b08a0c8023004c00a8021000a00ec5768b2306d21b540088b1d0c3e006c51f802514fe009c32f8585007a2c6c0198031080e05940328b1e807b0054010801b007600140098b2315da0da40088b1d0a0a009a019c021162e29fc32a8b230c3e011458d402780422c8c51f80250c3e277c57686d511ae0f0458a803700922c5c0138b1b22da020c8dc4027840e433c2bf827300a60784294854b022a1c7c015401b802600540108b230076004458e861f000a2bb41b489df0d8e006c58a80410ca6090c12c8a7f01d2185c3fc82ef1022433c0a084bb163d006e009801500422c8c01d8011163a187c0028aed0daa236c32f801b0b02101c0348b1f0a52042200dc015004200ec0098b23000a2bb41b489df00222c7400d86c722da46e44118825100208e453f8231053a017c58f401b8c3e00848398a7f01d2195403c4011800a004c00a802116462bb41b489df00761b1c46d80270b9618b4005824304be) (q (ReplayFast.packedGroup 3 0x2c00480050036000c0108d05001a29fc58f866500222bea005c00b0011001e00d803e8003000431a870d0cb236f400a9287002d000631a870d0dfe00042a680188003004c185865900020c3438690df0439000632c870d0c6a001c90e801320d61bfc37c86b9001e340c0d8828b0002008c2ac82c10d7605b40d192cb028d000631a86ff0aa6000400f40238052004c31a86f90d72340c35d8e530b1e10fc9c140138c6a1c3432c86af002603c497886f90d72088468140138c6a18cc14c8013053500662a2927a802f4aec28440158192166a006c01b15d90006003800106c20da400680090c5e2c740008361002a) (ReplayFast.packedGroup 0 0x3003a000401d4003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32205 : (runProg 6 (evenMask 217) (s32205,get4 s32205 0) p32205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h84 h87 h93 h94 h100 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s32205 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z780,(R (R Z4839 u36 36) u100 100),Z780,Z780⟩,⟨Z1743,(R (R Z5691 u36 36) u100 100),Z1743,Z1743⟩,Z2649⟩,⟨⟨Z194,Z4042,Z194,Z194⟩,⟨(R u84 Z999 84),Z5197,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),Z6806,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨⟨(R u65 Z415 65),Z4332,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1220 84),(R Z5335 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2212,Z7005,Z2212,Z2212⟩,(R u62 Z3190 62)⟩,⟨⟨(R u28 Z558 28),Z4548,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1459,(R Z5503 u117 117),Z1459,Z1459⟩,⟨(R u126 Z2391 126),Z7366,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,(R Z4898 u117 117),Z811,Z811⟩,⟨Z1802,(R Z5783 u117 117),Z1802,Z1802⟩,(R (R (R Z2689 u20 20) u36 36) u50 50)⟩,⟨⟨Z290,Z4096,Z290,Z290⟩,⟨Z1038,Z5220,Z1038,Z1038⟩,⟨Z2044,Z6878,Z2044,Z2044⟩,Z2916⟩,⟨⟨Z469,(R Z4396 u93 93),Z469,Z469⟩,⟨(R u121 Z1276 121),(R (R Z5360 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z7067,Z2238,Z2238⟩,Z3351⟩,⟨⟨Z590,Z4610,Z590,Z590⟩,⟨Z1521,(R Z5557 u93 93),Z1521,Z1521⟩,⟨Z2461,Z7535,Z2461,Z2461⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,Z4949,Z859,Z859⟩,⟨(R u109 Z1902 109),(R Z5869 u117 117),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2738⟩,⟨⟨(R u7 Z317 7),Z4220,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R (R Z5248 u36 36) u100 100),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z6897,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2962 121)⟩,⟨⟨Z488,Z4452,Z488,Z488⟩,⟨(R u28 Z1346 28),(R Z5421 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2266 u36 36),Z7167,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3425⟩,⟨⟨Z657,Z4734,Z657,Z657⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R Z2504 u128 128),Z7628,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3996 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,(R (R Z4992 u36 36) u100 100),Z907,Z907⟩,⟨Z1961,Z6733,Z1961,Z1961⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨(R u7 Z343 7),Z4276,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z5304,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6933,Z2171,Z2171⟩,(R u121 Z3046 121)⟩,⟨⟨Z529,(R (R Z4494 u36 36) u100 100),Z529,Z529⟩,⟨(R u28 Z1397 28),(R (R Z5449 u36 36) u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u109 Z2323 109),Z7264,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3489⟩,⟨⟨(R Z704 u94 94),Z4788,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1663 1),(R (R Z5660 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7723,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z797,(R (R (R Z4845 u36 36) u100 100) u117 117),Z797,Z797⟩,⟨Z1756,(R (R (R Z5702 u36 36) u100 100) u117 117),Z1756,Z1756⟩,Z2656⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4060,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1006 84),Z5203,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2010 71),Z6817,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2884⟩,⟨⟨(R u65 Z424 65),Z4350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),Z5341,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2222,Z7033,Z2222,Z2222⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z564,Z4564,Z564,Z564⟩,⟨(R Z1471 u61 61),(R Z5519 u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2406,Z7393,Z2406,Z2406⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z4922,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u100 100),Z5808,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u114 Z2693 114)⟩,⟨⟨Z294,Z4114,Z294,Z294⟩,⟨Z1049,(R Z5228 u93 93),Z1049,Z1049⟩,⟨Z2059,Z6884,Z2059,Z2059⟩,(R Z2926 u128 128)⟩,⟨⟨Z476,(R Z4416 u93 93),Z476,Z476⟩,⟨(R u28 Z1290 28),Z5371,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2242,Z7078,Z2242,Z2242⟩,Z3357⟩,⟨⟨(R Z596 u92 92),Z4656,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u63 Z1557 63),(R Z5584 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7562,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z4954 u36 36) u100 100),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1925,Z6133,Z1925,Z1925⟩,(R Z2744 u61 61)⟩,⟨⟨(R u71 Z326 71),Z4244,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1102,(R (R (R Z5254 u36 36) u100 100) u117 117),Z1102,Z1102⟩,⟨(R u121 Z2117 121),Z6902,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z492,Z4462,Z492,Z492⟩,⟨Z1378,(R (R Z5431 u36 36) u100 100),Z1378,Z1378⟩,⟨Z2274,Z7197,Z2274,Z2274⟩,Z3443⟩,⟨⟨(R Z677 u46 46),Z4748,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1614,Z5618,Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z7637,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R (R Z4999 u36 36) u100 100),Z917,Z917⟩,⟨Z1972,Z6749,Z1972,Z1972⟩,(R u63 Z2827 63)⟩,⟨⟨(R u71 Z363 71),Z4296,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5313 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u122 122),Z6942,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨Z543,(R (R Z4501 u36 36) u100 100),Z543,Z543⟩,⟨(R u28 Z1404 28),Z5457,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7287,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3501⟩,⟨⟨(R u7 Z714 7),Z4800,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),(R (R Z5667 u36 36) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2616,Z7793,Z2616,Z2616⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,Z4850,Z802,Z802⟩,⟨Z1765,Z5722,Z1765,Z1765⟩,Z2660⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4072,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1015 84),(R Z5208 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2018 71),Z6849,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2897⟩,⟨⟨(R u65 Z431 65),Z4360,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u87 87),Z5349,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2228,Z7041,Z2228,Z2228⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z574,Z4580,Z574,Z574⟩,⟨(R u62 Z1509 62),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2423 u45 45),Z7440,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4928,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,Z5814,Z1817,Z1817⟩,(R u84 Z2699 84)⟩,⟨⟨Z298,(R Z4200 u93 93),Z298,Z298⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5233 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2076,Z6888,Z2076,Z2076⟩,(R u57 Z2940 57)⟩,⟨⟨Z480,(R (R Z4424 u36 36) u100 100),Z480,Z480⟩,⟨Z1313,Z5385,Z1313,Z1313⟩,⟨Z2248,Z7124,Z2248,Z2248⟩,Z3382⟩,⟨⟨Z620,Z4668,Z620,Z620⟩,⟨(R u63 Z1568 63),(R (R Z5591 u36 36) u100 100),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2487,Z7601,Z2487,Z2487⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4964,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1934,Z6597,Z1934,Z1934⟩,(R u62 Z2781 62)⟩,⟨⟨(R u7 Z335 7),(R Z4260 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),(R Z5264 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z6916,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z503,(R (R Z4477 u36 36) u100 100),Z503,Z503⟩,⟨Z1385,Z5436,Z1385,Z1385⟩,⟨Z2281,Z7223,Z2281,Z2281⟩,Z3456⟩,⟨⟨Z683,(R (R Z4772 u36 36) u100 100),Z683,Z683⟩,⟨(R Z1630 u64 64),Z5636,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u121 Z2547 121),Z7654,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4021,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z942 u20 20),Z5022,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,Z6760,Z1977,Z1977⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z367 71),Z4308,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1197,Z5317,Z1197,Z1197⟩,⟨Z2189,Z6958,Z2189,Z2189⟩,(R u28 Z3080 28)⟩,⟨⟨Z547,(R (R Z4506 u36 36) u100 100),Z547,Z547⟩,⟨(R u28 Z1413 28),Z5466,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7295,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3517⟩,⟨⟨(R u7 Z722 7),Z4811,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R (R Z5673 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z7827,Z2623,Z2623⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z806 u79 79),Z4865,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1788 u36 36),Z5750,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2664⟩,⟨⟨Z267,Z4082,Z267,Z267⟩,⟨(R (R u84 Z1021 84) u92 92),Z5212,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u71 Z2023 71),Z6863,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2903 u64 64)⟩,⟨⟨Z453,(R (R (R Z4374 u36 36) u93 93) u100 100),Z453,Z453⟩,⟨(R u57 Z1248 57),(R (R Z5354 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,Z7056,Z2234,Z2234⟩,Z3326⟩,⟨⟨Z581,Z4596,Z581,Z581⟩,⟨(R u62 Z1516 62),(R Z5537 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u109 Z2438 109),Z7483,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4937,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z5850,Z1894,Z1894⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨(R u7 Z310 7),Z4212,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1078,(R Z5243 u117 117),Z1078,Z1078⟩,⟨Z2080,Z6893,Z2080,Z2080⟩,(R u121 Z2955 121)⟩,⟨⟨Z484,Z4436,Z484,Z484⟩,⟨(R (R Z1339 u94 94) u122 122),Z5409,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2255,Z7155,Z2255,Z2255⟩,Z3388⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4704,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5596 u36 36) u100 100),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2495,Z7615,Z2495,Z2495⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3988,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4976 u93 93),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R Z1950 u46 46),Z6715,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z4266 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z5274,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2157 u46 46),Z6923,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z518,(R (R Z4485 u36 36) u100 100),Z518,Z518⟩,⟨(R Z1390 u92 92),(R (R Z5443 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2290 u100 100),Z7234,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3471⟩,⟨⟨(R Z699 u94 94),Z4782,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5654 u36 36) u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2598 114),Z7682,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3715⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4032,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z952 84),(R Z5052 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),Z6772,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2857⟩,⟨⟨Z386,(R (R Z4322 u36 36) u100 100),Z386,Z386⟩,⟨Z1206,Z5324,Z1206,Z1206⟩,⟨Z2200,Z6987,Z2200,Z2200⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z553,Z4528,Z553,Z553⟩,⟨Z1449,Z5476,Z1449,Z1449⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7306,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3545⟩,⟨⟨Z762,(R (R Z4826 u36 36) u100 100),Z762,Z762⟩,⟨(R u65 Z1704 65),(R (R Z5678 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,Z7845,Z2634,Z2634⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R (R Z4840 u36 36) u100 100),Z783,Z783⟩,⟨(R u114 Z1744 114),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2651⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4044,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),Z5198,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1996 7),Z6811,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2876 u87 87) u127 127)⟩,⟨⟨(R u65 Z418 65),Z4334,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1221 84),(R Z5337 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2217,Z7030,Z2217,Z2217⟩,(R u62 Z3192 62)⟩,⟨⟨(R u28 Z560 28),Z4554,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1461,Z5506,Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z7384,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4899 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R Z5784 u117 117),Z1803,Z1803⟩,(R (R (R Z2690 u20 20) u36 36) u50 50)⟩,⟨⟨Z291,Z4104,Z291,Z291⟩,⟨Z1041,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1041,Z1041⟩,⟨(R Z2052 u36 36),Z6879,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2920⟩,⟨⟨Z470,(R Z4404 u93 93),Z470,Z470⟩,⟨(R u121 Z1277 121),(R (R Z5361 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z7070,Z2239,Z2239⟩,Z3352⟩,⟨⟨(R Z593 u92 92),Z4612,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1553,(R Z5579 u93 93),Z1553,Z1553⟩,⟨Z2463,Z7551,Z2463,Z2463⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,Z4950,Z864,Z864⟩,⟨(R u109 Z1908 109),Z6029,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z2740 u61 61)⟩,⟨⟨(R u71 Z318 71),Z4228,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1098,(R (R Z5249 u36 36) u100 100),Z1098,Z1098⟩,⟨(R u57 Z2099 57),Z6898,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z489,(R Z4456 u117 117),Z489,Z489⟩,⟨(R u28 Z1347 28),(R Z5424 u93 93),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2269,Z7169,Z2269,Z2269⟩,Z3427⟩,⟨⟨Z663,Z4735,Z663,Z663⟩,⟨(R u28 Z1607 28),Z5612,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R Z2505 u128 128),Z7630,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4000,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z908 114),(R (R Z4993 u36 36) u100 100),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1962,Z6736,Z1962,Z1962⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z344 7),Z4278,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R Z5307 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6934,Z2177,Z2177⟩,(R u121 Z3047 121)⟩,⟨⟨Z535,(R (R Z4495 u36 36) u100 100),Z535,Z535⟩,⟨(R u28 Z1398 28),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u109 Z2325 109),Z7275,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3493⟩,⟨⟨(R u7 Z707 7),Z4796,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R (R Z5661 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7728,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,(R (R Z4846 u36 36) u100 100),Z798,Z798⟩,⟨(R u114 Z1757 114),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2657⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4062,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5204 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),Z6820,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2885⟩,⟨⟨(R u65 Z427 65),Z4352,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),Z5342,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2223,Z7036,Z2223,Z2223⟩,(R u63 Z3231 63)⟩,⟨⟨(R u28 Z565 28),Z4572,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1472 u61 61),(R (R (R Z5521 u36 36) u93 93) u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2407 63),Z7394,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),Z4924,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1814 u100 100),Z5809,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u114 Z2694 114)⟩,⟨⟨Z295,Z4116,Z295,Z295⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5230 u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2064,Z6885,Z2064,Z2064⟩,(R Z2928 u128 128)⟩,⟨⟨Z477,(R (R Z4421 u36 36) u100 100),Z477,Z477⟩,⟨(R u28 Z1291 28),Z5377,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2243,Z7081,Z2243,Z2243⟩,Z3359⟩,⟨⟨(R Z597 u92 92),(R Z4660 u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u63 Z1560 63),(R (R Z5587 u36 36) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7563,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z890 u20 20) u50 50),Z4957,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1927,Z6245,Z1927,Z1927⟩,Z2772⟩,⟨⟨(R u71 Z329 71),Z4248,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1103,(R (R Z5255 u36 36) u100 100),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6903,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z493,Z4464,Z493,Z493⟩,⟨Z1379,Z5432,Z1379,Z1379⟩,⟨Z2275,Z7198,Z2275,Z2275⟩,Z3446⟩,⟨⟨(R Z678 u46 46),Z4749,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1617 28),Z5620,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7639,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4012,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z5000 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1973,Z6755,Z1973,Z1973⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z364 71),(R Z4300 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5314,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2186 u122 122),Z6946,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z544 u79 79),(R (R Z4502 u36 36) u100 100),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u28 Z1406 28),(R Z5460 u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7288,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3503⟩,⟨⟨(R u7 Z716 7),(R (R Z4801 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z7814,Z2619,Z2619⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z803,Z4854,Z803,Z803⟩,⟨Z1779,(R Z5743 u117 117),Z1779,Z1779⟩,Z2661⟩,⟨⟨Z247,(R (R Z4074 u36 36) u100 100),Z247,Z247⟩,⟨(R (R u84 Z1017 84) u92 92),Z5209,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2019 71),Z6850,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2899 u64 64)⟩,⟨⟨Z436,Z4362,Z436,Z436⟩,⟨Z1235,Z5350,Z1235,Z1235⟩,⟨Z2230,Z7049,Z2230,Z2230⟩,Z3318⟩,⟨⟨Z576,Z4582,Z576,Z576⟩,⟨(R u62 Z1510 62),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u109 Z2428 109),Z7455,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z4933 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5843 u117 117),Z1871,Z1871⟩,(R u84 Z2701 84)⟩,⟨⟨(R u7 Z304 7),Z4204,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5235 u36 36) u100 100),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2077 u100 100),Z6889,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2945 57)⟩,⟨⟨Z481,Z4428,Z481,Z481⟩,⟨Z1322,Z5387,Z1322,Z1322⟩,⟨Z2249,Z7139,Z2249,Z2249⟩,Z3384⟩,⟨⟨(R Z621 u45 45),(R Z4696 u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u63 Z1569 63),(R (R Z5593 u36 36) u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2489,Z7602,Z2489,Z2489⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u114 Z897 114),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1937,Z6685,Z1937,Z1937⟩,(R u62 Z2786 62)⟩,⟨⟨(R u7 Z336 7),Z4262,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z5265,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6917,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z514,(R (R Z4478 u36 36) u100 100),Z514,Z514⟩,⟨Z1387,Z5438,Z1387,Z1387⟩,⟨Z2284,Z7224,Z2284,Z2284⟩,Z3458⟩,⟨⟨Z687,Z4773,Z687,Z687⟩,⟨Z1640,(R Z5647 u117 117),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z7656,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4022,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z943,Z5026,Z943,Z943⟩,⟨(R u7 Z1981 7),Z6761,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u71 Z368 71),(R Z4316 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),Z5318,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2194,Z6971,Z2194,Z2194⟩,(R u28 Z3081 28)⟩,⟨⟨(R u28 Z549 28),(R (R Z4508 u36 36) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5468,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7298,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3519⟩,⟨⟨(R u7 Z723 7),(R Z4813 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R (R Z5675 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z7830,Z2629,Z2629⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z807 u79 79),Z4866,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1789 u36 36),Z5758,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2665⟩,⟨⟨Z268,Z4084,Z268,Z268⟩,⟨(R (R u84 Z1022 84) u92 92),Z5213,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2030,Z6866,Z2030,Z2030⟩,(R Z2904 u64 64)⟩,⟨⟨Z456,(R (R (R Z4376 u36 36) u93 93) u100 100),Z456,Z456⟩,⟨(R u121 Z1265 121),(R (R Z5356 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2235,Z7059,Z2235,Z2235⟩,Z3328⟩,⟨⟨Z583,Z4602,Z583,Z583⟩,⟨(R u62 Z1518 62),(R (R Z5538 u93 93) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2452 u79 79) u127 127),Z7484,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R Z4938 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1895 u45 45),(R Z5863 u117 117),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u84 Z2710 84)⟩,⟨⟨(R u7 Z314 7),Z4214,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5244,Z1079,Z1079⟩,⟨(R Z2081 u100 100),Z6894,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2956 121)⟩,⟨⟨Z485,Z4441,Z485,Z485⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5415,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2258,Z7158,Z2258,Z2258⟩,Z3390⟩,⟨⟨Z652,(R Z4712 u117 117),Z652,Z652⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z5598,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2498,Z7622,Z2498,Z2498⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R (R Z4979 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1951,Z6718,Z1951,Z1951⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z4268 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5282,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u46 46),Z6926,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z519,(R (R Z4486 u36 36) u100 100),Z519,Z519⟩,⟨(R Z1391 u92 92),(R (R Z5444 u36 36) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2292 u100 100),Z7237,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3472⟩,⟨⟨(R Z701 u94 94),Z4784,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5656 u36 36) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u114 Z2602 114),Z7683,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3716⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4036 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z958,Z5193,Z958,Z958⟩,⟨(R u7 Z1990 7),Z6780,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨Z387,(R (R Z4324 u36 36) u100 100),Z387,Z387⟩,⟨(R Z1207 u20 20),(R (R (R Z5328 u36 36) u93 93) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2206,Z6988,Z2206,Z2206⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u28 Z554 28),Z4536,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1450,Z5478,Z1450,Z1450⟩,⟨(R u126 Z2386 126),Z7332,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3546⟩,⟨⟨Z771,Z4829,Z771,Z771⟩,⟨Z1706,(R (R Z5688 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2635,Z7847,Z2635,Z2635⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z795,(R (R Z4842 u36 36) u100 100),Z795,Z795⟩,⟨(R u114 Z1746 114),(R (R Z5699 u36 36) u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2652⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4056,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z5199,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),Z6812,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨⟨(R u65 Z421 65),Z4336,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,(R Z5338 u93 93),Z1223,Z1223⟩,⟨Z2220,Z7031,Z2220,Z2220⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u28 Z562 28),Z4556,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1464,(R (R (R Z5509 u36 36) u93 93) u100 100),Z1464,Z1464⟩,⟨(R u126 Z2394 126),Z7388,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4901,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,Z5786,Z1805,Z1805⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨Z292,(R Z4108 u117 117),Z292,Z292⟩,⟨Z1044,(R Z5224 u93 93),Z1044,Z1044⟩,⟨(R Z2053 u36 36),Z6880,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2923⟩,⟨⟨Z472,(R (R Z4408 u93 93) u117 117),Z472,Z472⟩,⟨(R Z1282 u93 93),(R Z5369 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2240,Z7073,Z2240,Z2240⟩,Z3353⟩,⟨⟨Z594,Z4614,Z594,Z594⟩,⟨Z1554,(R (R Z5581 u93 93) u117 117),Z1554,Z1554⟩,⟨Z2472,Z7560,Z2472,Z2472⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z886 u20 20) u50 50),(R Z4952 u93 93),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R Z1920 u117 117),Z6053,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z2741 u61 61)⟩,⟨⟨(R u71 Z319 71),Z4236,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1100,(R (R Z5251 u36 36) u100 100),Z1100,Z1100⟩,⟨(R u121 Z2112 121),Z6899,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z490,Z4457,Z490,Z490⟩,⟨(R u28 Z1349 28),(R (R Z5427 u93 93) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2271,Z7187,Z2271,Z2271⟩,Z3428⟩,⟨⟨(R Z675 u46 46),(R Z4737 u93 93),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1611 28),Z5614,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2506 u128 128),Z7631,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4002 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z909 114),(R (R Z4995 u36 36) u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1963,Z6744,Z1963,Z1963⟩,Z2825⟩,⟨⟨(R u71 Z361 71),Z4280,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5308 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,Z6937,Z2180,Z2180⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z540 u79 79),(R (R Z4496 u36 36) u100 100),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u28 Z1400 28),(R (R Z5451 u36 36) u100 100),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u109 Z2334 109),Z7283,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3498⟩,⟨⟨(R u7 Z710 7),Z4797,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5663 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7729,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z800,(R (R Z4847 u36 36) u100 100),Z800,Z800⟩,⟨(R u114 Z1758 114),(R (R Z5705 u36 36) u100 100),(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2658⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4064,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1009 84),Z5205,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2013 71),Z6822,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2888⟩,⟨⟨(R u65 Z428 65),(R Z4356 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),Z5345,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2224,Z7037,Z2224,Z2224⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z566 28),(R Z4576 u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1504 62),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2408,Z7399,Z2408,Z2408⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z827 1),(R (R Z4925 u36 36) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1815 u100 100),(R Z5811 u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨Z296,Z4192,Z296,Z296⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2070,Z6886,Z2070,Z2070⟩,(R Z2929 u128 128)⟩,⟨⟨Z478,(R (R Z4422 u36 36) u100 100),Z478,Z478⟩,⟨(R u28 Z1300 28),Z5379,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2245,Z7106,Z2245,Z2245⟩,Z3373⟩,⟨⟨(R Z598 u92 92),Z4664,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u63 Z1563 63),(R (R Z5588 u36 36) u100 100),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7569,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3966,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),(R Z4962 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,Z6257,Z1928,Z1928⟩,(R u62 Z2774 62)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4254,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1114,(R (R Z5256 u36 36) u100 100),Z1114,Z1114⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6905,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3018⟩,⟨⟨Z499,(R (R Z4474 u36 36) u100 100),Z499,Z499⟩,⟨Z1381,Z5433,Z1381,Z1381⟩,⟨Z2278,Z7201,Z2278,Z2278⟩,Z3452⟩,⟨⟨Z679,Z4768,Z679,Z679⟩,⟨(R u28 Z1618 28),(R Z5621 u117 117),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7642,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3691⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,⟨(R Z940 u20 20),Z5018,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1974,Z6758,Z1974,Z1974⟩,(R u63 Z2833 63)⟩,⟨⟨(R u71 Z365 71),Z4304,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R Z5315 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u122 122),Z6947,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z545 u79 79),(R (R Z4503 u36 36) u100 100),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1407 28),Z5461,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7289,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3505⟩,⟨⟨(R u7 Z719 7),Z4803,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R (R Z5669 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z7822,Z2620,Z2620⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,(R Z4855 u117 117),Z804,Z804⟩,⟨Z1782,(R Z5747 u117 117),Z1782,Z1782⟩,Z2662⟩,⟨⟨Z263,(R (R Z4076 u36 36) u100 100),Z263,Z263⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5210 u36 36) u100 100),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u71 Z2021 71),Z6852,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2900 u64 64)⟩,⟨⟨Z440,Z4364,Z440,Z440⟩,⟨(R u57 Z1239 57),(R (R Z5352 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,Z7050,Z2232,Z2232⟩,Z3319⟩,⟨⟨Z577,Z4584,Z577,Z577⟩,⟨(R u62 Z1513 62),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u109 Z2429 109),Z7457,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),Z4934,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,Z5845,Z1874,Z1874⟩,(R u114 Z2703 114)⟩,⟨⟨(R u7 Z305 7),(R (R Z4206 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,Z5236,Z1076,Z1076⟩,⟨(R Z2078 u100 100),Z6890,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z2947 57)⟩,⟨⟨Z482,Z4432,Z482,Z482⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5400,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2252,Z7141,Z2252,Z2252⟩,Z3385⟩,⟨⟨(R Z625 u45 45),Z4700,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1574,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1574,Z1574⟩,⟨Z2491,Z7604,Z2491,Z2491⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u114 Z899 114),(R Z4969 u93 93),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1948 u46 46),Z6713,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u7 Z337 7),Z4264,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z5266,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6918,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z3022 57)⟩,⟨⟨Z515,(R (R Z4479 u36 36) u100 100),Z515,Z515⟩,⟨(R Z1388 u92 92),Z5440,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2287,Z7227,Z2287,Z2287⟩,Z3469⟩,⟨⟨Z689,Z4774,Z689,Z689⟩,⟨(R (R Z1653 u92 92) u94 94),Z5650,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u114 Z2593 114),Z7659,(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4023,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z945 84),Z5049,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1984 7),Z6764,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z369 71),Z4318,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1204 u20 20),Z5320,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2196,Z6973,Z2196,Z2196⟩,(R u28 Z3091 28)⟩,⟨⟨Z551,Z4516,Z551,Z551⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5470,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7301,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3524⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4814 u36 36) u93 93) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7831,Z2632,Z2632⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z808 u79 79),(R Z4872 u117 117),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1790 u36 36),Z5771,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2666⟩,⟨⟨Z269,Z4086,Z269,Z269⟩,⟨Z1023,(R Z5218 u117 117),Z1023,Z1023⟩,⟨Z2032,Z6868,Z2032,Z2032⟩,Z2910⟩,⟨⟨Z459,(R Z4380 u93 93),Z459,Z459⟩,⟨(R u121 Z1270 121),(R (R Z5358 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2236,Z7062,Z2236,Z2236⟩,Z3335⟩,⟨⟨Z585,Z4604,Z585,Z585⟩,⟨(R u62 Z1519 62),(R Z5546 u93 93),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2454,Z7508,Z2454,Z2454⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z4939,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u45 45),(R Z5864 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2729⟩,⟨⟨(R u7 Z315 7),Z4216,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1081,Z5245,Z1081,Z1081⟩,⟨(R Z2082 u100 100),Z6895,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z486,Z4443,Z486,Z486⟩,⟨Z1341,(R Z5418 u93 93),Z1341,Z1341⟩,⟨Z2261,Z7159,Z2261,Z2261⟩,Z3422⟩,⟨⟨Z653,(R Z4716 u117 117),Z653,Z653⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5604 u117 117),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R Z2501 u128 128),Z7624,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4981,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1954,Z6722,Z1954,Z1954⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z341 7),Z4272,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z5283,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u46 46),Z6928,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3033 57)⟩,⟨⟨Z522,(R (R Z4487 u36 36) u100 100),Z522,Z522⟩,⟨(R Z1392 u92 92),(R (R Z5445 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2293 u100 100),Z7261,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3473⟩,⟨⟨(R Z702 u94 94),(R Z4785 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5658 u36 36) u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7684,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3718⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4038,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z969 u87 87),Z5195,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1992 7),Z6788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨⟨(R u1 Z389 1),Z4328,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1208 u20 20),(R Z5329 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2207,Z6991,Z2207,Z2207⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z555,(R Z4540 u117 117),Z555,Z555⟩,⟨Z1455,Z5489,Z1455,Z1455⟩,⟨(R u126 Z2388 126),Z7339,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3547⟩,⟨⟨Z774,Z4833,Z774,Z774⟩,⟨Z1712,(R (R (R Z5689 u36 36) u100 100) u117 117),Z1712,Z1712⟩,⟨Z2645,Z7851,Z2645,Z2645⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z796,(R (R Z4844 u36 36) u100 100),Z796,Z796⟩,⟨(R u114 Z1755 114),(R (R Z5700 u36 36) u100 100),(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2655⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4058,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1003 84),Z5201,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2007 71),Z6815,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2878⟩,⟨⟨(R u65 Z422 65),Z4344,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R (R Z5340 u36 36) u100 100),Z1224,Z1224⟩,⟨Z2221,Z7032,Z2221,Z2221⟩,(R u126 Z3207 126)⟩,⟨⟨(R u28 Z563 28),Z4562,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1469 u61 61),(R Z5511 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2401,Z7392,Z2401,Z2401⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z819 1),Z4921,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1808,Z5799,Z1808,Z1808⟩,(R (R (R Z2692 u20 20) u36 36) u50 50)⟩,⟨⟨Z293,Z4112,Z293,Z293⟩,⟨Z1046,(R Z5225 u93 93),Z1046,Z1046⟩,⟨(R Z2055 u36 36),Z6881,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R Z2925 u128 128)⟩,⟨⟨Z473,(R Z4412 u93 93),Z473,Z473⟩,⟨Z1288,Z5370,Z1288,Z1288⟩,⟨Z2241,Z7076,Z2241,Z2241⟩,Z3355⟩,⟨⟨(R Z595 u92 92),Z4616,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1555,(R (R Z5582 u93 93) u117 117),Z1555,Z1555⟩,⟨(R (R Z2475 u46 46) u64 64),Z7561,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z4953,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1924,Z6065,Z1924,Z1924⟩,(R Z2743 u61 61)⟩,⟨⟨(R u71 Z322 71),(R Z4240 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1101,(R (R Z5253 u36 36) u100 100),Z1101,Z1101⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6900,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z491,Z4460,Z491,Z491⟩,⟨Z1358,(R Z5429 u93 93),Z1358,Z1358⟩,⟨Z2272,Z7190,Z2272,Z2272⟩,Z3441⟩,⟨⟨(R Z676 u46 46),(R (R Z4739 u36 36) u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1612 28),Z5615,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2507,Z7634,Z2507,Z2507⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4004 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 Z910 114),(R (R Z4997 u36 36) u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1971,Z6748,Z1971,Z1971⟩,Z2826⟩,⟨⟨(R u71 Z362 71),Z4288,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5310,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u122 122),Z6940,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4500 u36 36) u100 100) u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u28 Z1401 28),(R (R Z5452 u36 36) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u109 Z2336 109),Z7284,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3500⟩,⟨⟨(R u7 Z713 7),(R Z4799 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),(R (R Z5665 u36 36) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2613,Z7783,Z2613,Z2613⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z801,Z4849,Z801,Z801⟩,⟨(R Z1760 u100 100),Z5714,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2659⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4068 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1012 84),Z5206,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2016 71),Z6830,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2890⟩,⟨⟨(R u65 Z430 65),Z4358,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,Z5347,Z1228,Z1228⟩,⟨Z2226,Z7038,Z2226,Z2226⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z573,Z4578,Z573,Z573⟩,⟨(R u62 Z1507 62),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2411 63),Z7428,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4927,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u100 100),(R Z5812 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2697⟩,⟨⟨Z297,Z4196,Z297,Z297⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5232 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2072,Z6887,Z2072,Z2072⟩,(R Z2930 u128 128)⟩,⟨⟨Z479,(R (R Z4423 u36 36) u100 100),Z479,Z479⟩,⟨(R u28 Z1302 28),Z5380,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2246,Z7114,Z2246,Z2246⟩,Z3375⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨(R u63 Z1566 63),(R (R Z5589 u36 36) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2485,Z7574,Z2485,Z2485⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),Z4963,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,Z6585,Z1931,Z1931⟩,(R u62 Z2780 62)⟩,⟨⟨Z334,Z4256,Z334,Z334⟩,⟨Z1118,Z5258,Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z6915,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z500,(R (R Z4476 u36 36) u100 100),Z500,Z500⟩,⟨Z1384,Z5434,Z1384,Z1384⟩,⟨Z2280,Z7214,Z2280,Z2280⟩,Z3454⟩,⟨⟨Z680,(R Z4770 u93 93),Z680,Z680⟩,⟨(R u28 Z1623 28),Z5622,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7653,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4016,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z941 u20 20),Z5019,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1975,Z6759,Z1975,Z1975⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z366 71),Z4306,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,Z5316,Z1182,Z1182⟩,⟨(R Z2188 u122 122),Z6955,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3071⟩,⟨⟨Z546,(R (R Z4504 u36 36) u100 100),Z546,Z546⟩,⟨(R u28 Z1410 28),Z5462,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7290,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3506⟩,⟨⟨(R u7 Z720 7),Z4806,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R (R Z5670 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2621,Z7824,Z2621,Z2621⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z805 u79 79),Z4857,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R Z1787 u36 36),(R Z5748 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2663⟩,⟨⟨Z265,Z4080,Z265,Z265⟩,⟨(R (R u84 Z1020 84) u92 92),Z5211,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u71 Z2022 71),Z6855,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2902 u64 64)⟩,⟨⟨Z452,(R Z4372 u93 93),Z452,Z452⟩,⟨(R u57 Z1242 57),(R (R Z5353 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,Z7052,Z2233,Z2233⟩,Z3322⟩,⟨⟨Z579,Z4594,Z579,Z579⟩,⟨(R u62 Z1515 62),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2432,Z7460,Z2432,Z2432⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u65 Z849 65),Z4935,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u45 45),(R Z5848 u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u114 (R u84 Z2705 84) 114)⟩,⟨⟨(R u7 Z306 7),(R (R Z4208 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z5237,Z1077,Z1077⟩,⟨(R Z2079 u100 100),Z6892,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z483,Z4434,Z483,Z483⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5401,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2254,Z7154,Z2254,Z2254⟩,Z3386⟩,⟨⟨(R u109 Z632 109),Z4702,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R Z5595 u36 36) u100 100),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2493,Z7612,Z2493,Z2493⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R (R Z4975 u93 93) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1949 u46 46),Z6714,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z338 7),(R (R Z4265 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),(R Z5273 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,Z6920,Z2136,Z2136⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z517,(R (R Z4480 u36 36) u100 100),Z517,Z517⟩,⟨(R Z1389 u92 92),Z5441,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2289 u100 100),Z7229,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3470⟩,⟨⟨Z691,(R Z4780 u117 117),Z691,Z691⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5653 u36 36) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2596 114),Z7681,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4030,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z947 84),(R Z5051 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1986 7),Z6770,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2848⟩,⟨⟨(R u71 Z370 71),Z4320,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),Z5322,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2198,Z6978,Z2198,Z2198⟩,(R Z3092 u64 64)⟩,⟨⟨(R u28 Z552 28),Z4520,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z5471,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7303,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3531⟩,⟨⟨Z758,(R Z4824 u93 93),Z758,Z758⟩,⟨(R u65 Z1701 65),(R (R Z5677 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,Z7844,Z2633,Z2633⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z809 u79 79),Z4896,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1791,Z5781,Z1791,Z1791⟩,Z2671⟩,⟨⟨Z287,Z4088,Z287,Z287⟩,⟨Z1032,Z5219,Z1032,Z1032⟩,⟨Z2038,Z6875,Z2038,Z2038⟩,Z2911⟩,⟨⟨Z467,(R Z4382 u93 93),Z467,Z467⟩,⟨(R u121 Z1271 121),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2237,Z7064,Z2237,Z2237⟩,Z3337⟩,⟨⟨Z587,(R Z4608 u117 117),Z587,Z587⟩,⟨(R u62 Z1520 62),(R Z5548 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2459,Z7518,Z2459,Z2459⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R (R Z4940 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1899 109),Z5866,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2735⟩,⟨⟨(R u7 Z316 7),Z4218,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R (R Z5247 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,(R u121 Z2961 121)⟩,⟨⟨Z487,Z4444,Z487,Z487⟩,⟨(R u28 Z1342 28),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R Z2264 u36 36),Z7166,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3424⟩,⟨⟨Z654,Z4724,Z654,Z654⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z5605,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2503 u128 128),Z7627,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3994 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4989,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1956,Z6731,Z1956,Z1956⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨(R u7 Z342 7),Z4274,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5303 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u46 46),Z6932,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z3034 57)⟩,⟨⟨Z523,(R (R Z4488 u36 36) u100 100),Z523,Z523⟩,⟨(R u28 Z1395 28),(R (R Z5447 u36 36) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2294 u100 100),Z7262,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3475⟩,⟨⟨(R Z703 u94 94),(R (R Z4787 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1659,Z1659⟩,⟨(R (R u114 Z2608 114) u122 122),Z7701,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3719⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4040,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z997 84),(R (R Z5196 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),Z6789,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2874 u87 87) u117 117)⟩,⟨⟨(R u1 Z398 1),Z4330,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R Z5333 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2210,Z7003,Z2210,Z2210⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u28 Z556 28),Z4544,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1458,Z5492,Z1458,Z1458⟩,⟨(R u126 Z2390 126),Z7364,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3548⟩,⟨⟨Z779,(R (R Z4838 u36 36) u100 100),Z779,Z779⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5690 u36 36) u100 100),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2646,Z7852,Z2646,Z2646⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32205 ok32205)
