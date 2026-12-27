import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28529 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8264916047727113371672) (lf 90117) (lf 90117)) (node (lf 124256223805603) (lf 128656551526476) (lf 124256223805603) (lf 124256223805603)) (node (lf 50032947060803) (lf 1071975465952673814) (lf 50032947060803) (lf 50032947060803)) (lf 1957999)) (node (node (lf 81000834017446539126980612) (lf 9150503880653881835548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 131956697071716) (lf 129205167022243) (lf 129205167022243)) (lf 14698586323) (lf 13872496543863466164312)) (node (node (lf 117108257235091) (lf 116559775957036) (lf 117108257235091) (lf 117108257235091)) (node (lf 1482805) (lf 137999446966294) (lf 1482805) (lf 1482805)) (lf 15101272217) (lf 3195163)) (node (node (lf 837756402579759250) (lf 8043618185729653817398) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228358193) (lf 1130525563669954602) (lf 4228358193) (lf 4228358193)) (lf 15772442787) (lf 3391845))) (node (node (node (lf 1335431) (lf 112160387203096) (lf 1335431) (lf 1335431)) (node (lf 127004935774371) (lf 126458065109076) (lf 127004935774371) (lf 127004935774371)) (node (lf 1053962173263995074) (lf 8781623065464292442182) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1657386792662138928)) (node (node (lf 385035) (lf 8412490009113151242280) (lf 385035) (lf 385035)) (node (lf 11068316684945203691532) (lf 138004682154094) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 121510599237843) (lf 2056413)) (node (node (lf 7822230218758660702340) (lf 8043600170231632674868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65425170161687) (lf 1130496975293464602) (lf 65425170161687) (lf 65425170161687)) (lf 9224371956933029675162) (lf 3326247)) (node (node (lf 88521223397517) (lf 8486484158687564480566) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 138001460822078) (lf 13624729795) (lf 13624729795)) (lf 65427989127207) (lf 3482023))) (node (node (node (lf 10000343173) (lf 125354526933016) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 125358687682646) (lf 57727649128487) (lf 57727649128487)) (lf 7449731147) (lf 679987)) (node (node (lf 1140957193) (lf 8265096200508301541416) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1130534357481406472) (lf 4228243495) (lf 4228243495)) (lf 122610110881991) (lf 3260675)) (node (node (lf 5972893719) (lf 7896161325630509187124) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 1130512368859136032) (lf 34638710399003) (lf 34638710399003)) (lf 123710025195735) (lf 3408193)) (node (node (lf 6375596055) (lf 8043699252721969889338) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 138003608305758) (lf 15369543813) (lf 15369543813)) (lf 66528037642343) (lf 3473789))) (node (node (node (lf 9740061028098481635332) (lf 9150359765465805717532) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11812544678) (lf 136354072559706) (lf 11812544678) (lf 11812544678)) (lf 1974479) (lf 2007269)) (node (node (lf 1204243) (lf 7896017206044386557996) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 137998105378828) (lf 7583703085) (lf 7583703085)) (lf 66526426865689) (lf 3260685)) (node (node (lf 32437539397651) (lf 8412724202890844700724) (lf 32437539397651) (lf 32437539397651)) (node (lf 499757) (lf 1130496976098770982) (lf 499757) (lf 499757)) (lf 123710025179297) (lf 3490125)) (node (node (lf 123705863954585) (lf 8855491099955487916090) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503909063) (lf 7969660049559096819724) (lf 15503909063) (lf 15503909063)) (lf 13355992207350703931434) (lf 14630838362)))) (node (node (node (node (lf 548871) (lf 7896017195049270280216) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 8412679184486756958292) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 8781505954281794551846) (lf 58829979607107) (lf 58829979607107)) (lf 13503521126143398363182)) (node (node (lf 112710479093893) (lf 116558702215196) (lf 112710479093893) (lf 112710479093893)) (node (lf 1053944578930204834) (lf 136354877866086) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14430134467) (lf 136905708437720)) (node (node (lf 86321931657349) (lf 8634058105779951190060) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557072917) (lf 138000520839190) (lf 3557072917) (lf 3557072917)) (lf 1794139) (lf 3440925)) (node (node (lf 981886983952621714) (lf 102266795671606) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 499761) (lf 1130511270421233712) (lf 499761) (lf 499761)) (lf 13134604255219359170628) (lf 3309929))) (node (node (node (lf 1597603) (lf 9150539907251877609496) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 136353669906516) (lf 127005875298467) (lf 127005875298467)) (lf 182524098199620) (lf 17248952559)) (node (node (lf 81605370723245044590002182) (lf 8264952085320225423400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129754184655018) (lf 1130488177992351752) (lf 129754184655018) (lf 129754184655018)) (lf 9002984002601856041108) (lf 1941725)) (node (node (lf 84023517438318590189256710) (lf 9150404814656219037748) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135252682399910) (lf 1130512368456482842) (lf 135252682399910) (lf 135252682399910)) (lf 14832853205) (lf 3260715)) (node (node (lf 990879889489084556) (lf 8855446061760190873654) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 1130534361507938372) (lf 1613893) (lf 1613893)) (lf 61029808136231) (lf 3252619))) (node (node (node (lf 13221666949) (lf 128653061865496) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 128657222615126) (lf 3288670245) (lf 3288670245)) (lf 1695947) (lf 2056439)) (node (node (lf 3288473609) (lf 117659019165736) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 137998104707084) (lf 11879702695) (lf 11879702695)) (lf 1108004270019068102) (lf 3350935)) (node (node (lf 2214797321) (lf 8855392017465150701620) (lf 2214797321) (lf 2214797321)) (node (lf 94905178124558541550665754) (lf 1130525562998865952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1008928926708973774) (lf 3195205)) (node (node (lf 14966595743) (lf 8043744288718243676218) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172895966150788) (lf 8191327221019652587528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642281) (lf 819738704125280280))) (node (node (node (lf 10268844169) (lf 8264952078723155656732) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (lf 16175079629) (lf 8121147479)) (node (node (lf 10403094675) (lf 8633886968994110799916) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849705) (lf 720657312494387220) (lf 132503030849705) (lf 132503030849705)) (lf 119311441764505) (lf 3244303)) (node (node (lf 50031738707987) (lf 123157382692916) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094009373) (lf 1130512369261789222) (lf 4094009373) (lf 4094009373)) (lf 1859683) (lf 3473749)) (node (node (lf 1008894837821505680) (lf 136351925076026) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13356277897) (lf 8191327223218675843084) (lf 13356277897) (lf 13356277897)) (lf 9224444023324234301610) (lf 15435874315)))) (node (node (node (node (lf 286739) (lf 8633886957998994522136) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 119860995244116) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291233317385788735498) (lf 8781650069469870669862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1080995317913796782)) (node (node (lf 918828891648401540) (lf 9150593952646429409308) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538393350187) (lf 137998105485324) (lf 33538393350187) (lf 33538393350187)) (lf 8043744303020015894674) (lf 1007707)) (node (node (lf 117108257235077) (lf 8486529189186280128556) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 138002265882646) (lf 1499191) (lf 1499191)) (lf 50033349713947) (lf 3244321)) (node (node (lf 33537319477275) (lf 8265096208204882935862) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 1130525564072607792) (lf 4765294659) (lf 4765294659)) (lf 134155788370116) (lf 3441003))) (node (node (node (lf 1409359877) (lf 117657945423896) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447494) (lf 8412724221582542372950) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13758980237) (lf 1007735)) (node (node (lf 1302663) (lf 9150395800859894513704) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 1130496974085505032) (lf 1433647) (lf 1433647)) (lf 52232775721031) (lf 17248952545)) (node (node (lf 1253401) (lf 8855274923874838855732) (lf 1253401) (lf 1253401)) (node (lf 991287) (lf 137999044902938) (lf 991287) (lf 991287)) (lf 15101304989) (lf 3178801)) (node (node (lf 2214846491) (lf 125356540198966) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565911115702276) (lf 1130534361642156102) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1108016365720846534) (lf 3473785))) (node (node (node (lf 581639) (lf 6641584557038233780252) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 123159932829786) (lf 7046766629) (lf 7046766629)) (lf 13893198023) (lf 2056403)) (node (node (lf 11879456909) (lf 126455112319016) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 137998104821772) (lf 12819226795) (lf 12819226795)) (lf 53332287348821) (lf 3211529)) (node (node (lf 119307817394313) (lf 8486466143189543338036) (lf 119307817394313) (lf 119307817394313)) (node (lf 137451705688218) (lf 138000118136868) (lf 137451705688218) (lf 137451705688218)) (lf 1004422578034032798) (lf 3260743)) (node (node (lf 999903581619609754) (lf 9150566947541339553850) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12027736550504384708614) (lf 666609713080860684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1925227) (lf 837769590141796359))) (node (node (node (lf 221195) (lf 8855247889082935050268) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 128657893703776) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1843345) (lf 16712130791)) (node (node (lf 1220629) (lf 8633895976193365557292) (lf 1220629) (lf 1220629)) (node (lf 132503030800529) (lf 1130496974890811412) (lf 132503030800529) (lf 132503030800529)) (lf 16711885015) (lf 3178773)) (node (node (lf 85232590957989897410068490) (lf 125356405981236) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732412989545260630046) (lf 137999850209318) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15504023779) (lf 3473755)) (node (node (lf 2617548835) (lf 117661435084876) (lf 2617548835) (lf 2617548835)) (node (lf 1777861) (lf 891803990382395414) (lf 1777861) (lf 1777861)) (lf 15906726093) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 8633895965198249279512) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 8486529211176512684116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314784459) (lf 8781541996272953114686) (lf 129207314784459) (lf 129207314784459)) (lf 1076488969238724782)) (node (node (lf 253969) (lf 9150638988642703196188) (lf 253969) (lf 253969)) (node (lf 33538393350181) (lf 138001460928574) (lf 33538393350181) (lf 33538393350181)) (lf 12544308436063486623764) (lf 2056379)) (node (node (lf 117110136348821) (lf 128654404042796) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680295) (lf 138004682096662) (lf 34638307680295) (lf 34638307680295)) (lf 121510733439179) (lf 3162407)) (node (node (lf 10478020867438799962124) (lf 8486466144289054965814) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 6644359235) (lf 1130512370872401982) (lf 6644359235) (lf 6644359235)) (lf 61029942616163) (lf 3285391))) (node (node (node (lf 2483134469) (lf 8412724187497681911832) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 123159664394326) (lf 22542605918217) (lf 22542605918217)) (lf 8707854107422429315212) (lf 1007699)) (node (node (lf 1695903) (lf 100066832859176) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1130514566271811592) (lf 7449485359) (lf 7449485359)) (lf 52232641470487) (lf 3195139)) (node (node (lf 2214797335) (lf 7896125296833490157620) (lf 2214797335) (lf 2214797335)) (node (lf 8120606745) (lf 1130496975696117792) (lf 8120606745) (lf 8120606745)) (lf 1826911) (lf 3359035)) (node (node (lf 2080595991) (lf 9150639002936354357302) (lf 2080595991) (lf 2080595991)) (node (lf 14295867589) (lf 1130534361910591562) (lf 14295867589) (lf 14295867589)) (lf 1108016365720617126) (lf 3375485))) (node (node (node (lf 1122313) (lf 6862963500321660567580) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 126458467762266) (lf 57727649128457) (lf 57727649128457)) (lf 16040714439) (lf 958565)) (node (node (lf 1187977) (lf 136350717116456) (lf 1187977) (lf 1187977)) (node (lf 16040583343) (lf 1130507969470382092) (lf 16040583343) (lf 16040583343)) (lf 53332287348761) (lf 3326217)) (node (node (lf 118757524668552) (lf 8265123228703135580212) (lf 118757524668552) (lf 118757524668552)) (node (lf 4094124085) (lf 138002265882660) (lf 4094124085) (lf 4094124085)) (lf 1585320401457315872) (lf 3244363)) (node (node (lf 6509830169) (lf 8486529196882861523002) (lf 6509830169) (lf 6509830169)) (node (lf 14430036163) (lf 7010429357724455305228) (lf 14430036163) (lf 14430036163)) (lf 58830516477995) (lf 1053944576446644282))) (node (node (node (lf 24740152582149) (lf 8486322014807327686684) (lf 24740152582149) (lf 24740152582149)) (node (lf 102815948431523) (lf 9150621013826612281444) (lf 102815948431523) (lf 102815948431523)) (lf 5839167571) (lf 16577781943)) (node (node (lf 46732801187861) (lf 102266124582956) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026295952) (lf 1130514567077117972) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 16711885013) (lf 3277079)) (node (node (lf 120407060603027) (lf 128654940913716) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844192414) (lf 1130511270018580522) (lf 105015844192414) (lf 105015844192414)) (lf 15772475619) (lf 3408225)) (node (node (lf 6644097059) (lf 123158993305676) (lf 6644097059) (lf 6644097059)) (node (lf 118760544960648) (lf 108858631045142) (lf 118760544960648) (lf 118760544960648)) (lf 16175177901) (lf 8412471985918548705304))))) (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 131955086458956) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829040083011) (lf 8191327230915257237530) (lf 58829040083011) (lf 58829040083011)) (lf 62129856929895)) (node (node (lf 81000834017453136398098442) (lf 112160655638556) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 837765199746654370) (lf 136354743648356) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295916739) (lf 1153058410315284696)) (node (node (lf 99516339626131) (lf 8265105209906579554348) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187621) (lf 16844619798) (lf 3557187621) (lf 3557187621)) (lf 136904298930329) (lf 3244315)) (node (node (lf 981871590655615122) (lf 8486340043499488362550) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516145) (lf 138000118644778) (lf 516145) (lf 516145)) (lf 1876069) (lf 3424613))) (node (node (node (lf 1597575) (lf 7896161310237346398232) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 9150639019429028773972) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 999907975907491910) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 202317723713584)) (node (node (lf 647179) (lf 94569274638376) (lf 647179) (lf 647179)) (node (lf 11068316686594672459788) (lf 1130480481410842632) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 119311307530389) (lf 2105581)) (node (node (lf 7822230220957683957892) (lf 8264961099116549947444) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135252682399910) (lf 1130500273828397082) (lf 135252682399910) (lf 135252682399910)) (lf 9224371956933029609626) (lf 3162411)) (node (node (lf 86322065875085) (lf 8634058111277509328950) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1130534361105285182) (lf 14161633475) (lf 14161633475)) (lf 57731273252903) (lf 3359091))) (node (node (node (lf 13221568645) (lf 9150620972045170425880) (lf 13221568645) (lf 13221568645)) (node (lf 2751782921) (lf 9150621006130030886998) (lf 2751782921) (lf 2751782921)) (lf 6375989319) (lf 111830139851395718072385586)) (node (node (lf 2214731789) (lf 116559507521576) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 666609718516678668) (lf 7449468967) (lf 7449468967)) (lf 9076798002144061571270) (lf 3285391)) (node (node (lf 18143619751945) (lf 8265096207105371308084) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576115739) (lf 1130514567882424352) (lf 34638576115739) (lf 34638576115739)) (lf 123710025162959) (lf 3522881)) (node (node (lf 6375858207) (lf 8633995063081749282874) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 1130534363252768862) (lf 125908377247941) (lf 125908377247941)) (lf 66527500754985) (lf 3506557))) (node (node (node (lf 9740061028098951421958) (lf 94568469331996) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11342758024) (lf 8486529217773582450784) (lf 11342758024) (lf 11342758024)) (lf 1843405) (lf 2007253)) (node (node (lf 1543675923) (lf 8043591158634331406380) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 1130534357749841932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 66526963769369) (lf 3293453)) (node (node (lf 50029725442067) (lf 8634085131775761973300) (lf 50029725442067) (lf 50029725442067)) (node (lf 499741) (lf 1130500274633703462) (lf 499741) (lf 499741)) (lf 15101321377) (lf 3375445)) (node (node (lf 88521223381137) (lf 9150639005135377612858) (lf 88521223381137) (lf 88521223381137)) (node (lf 8486466157489704943750) (lf 8191020978444014092300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407411765419) (lf 15033491552)))) (node (node (node (node (lf 155659) (lf 8043591147639215128600) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 9150548947436481200212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 7969885243834116915238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507192090855)) (node (node (lf 112711552966797) (lf 9150548916650155622428) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053944579064422562) (lf 131957099724906) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14430134419) (lf 140754200461528)) (node (node (lf 99516339658901) (lf 9150566939844758159404) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025196665124454420) (lf 138001460477974) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 52232909905995) (lf 3522845)) (node (node (lf 1286173) (lf 7822338321638029361206) (lf 1286173) (lf 1286173)) (node (lf 401441) (lf 1130512369932877872) (lf 401441) (lf 401441)) (lf 13134604255219359170596) (lf 3342697))) (node (node (node (lf 873787397950718084) (lf 116558433779736) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 8634058128869695373398) (lf 127005875364007) (lf 127005875364007)) (lf 182524098199564) (lf 16175194289)) (node (node (lf 1302673) (lf 8412526037910170271784) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907596) (lf 1130491476527284232) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9003002017000365523092) (lf 1153058959936815324)) (node (node (lf 84023517546404981246148614) (lf 100067638165556) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 450613) (lf 1130514567479771162) (lf 450613) (lf 450613)) (lf 14832853197) (lf 3309867)) (node (node (lf 990878240020267148) (lf 9150593966940080570422) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 1130514570432561222) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526567) (lf 3408249))) (node (node (node (lf 73735) (lf 9150666008041444212760) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 131955757547606) (lf 26940786647049) (lf 26940786647049)) (lf 1695943) (lf 2023651)) (node (node (lf 3288604689) (lf 119858042454056) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 1130488178260787212) (lf 12819243183) (lf 12819243183)) (lf 1108007568621101254) (lf 3482023)) (node (node (lf 48930482233353) (lf 9150539922645040398388) (lf 48930482233353) (lf 48930482233353)) (node (lf 94905178115550791936065562) (lf 137999447556128) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1008928926708973726) (lf 3162439)) (node (node (lf 12819095707) (lf 9150548933142830039098) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 666609712141336588) (lf 1630279) (lf 1630279)) (lf 13282160193960349040680) (lf 1035911486239457304))) (node (node (node (lf 11342651529) (lf 8412526031313100505116) (lf 11342651529) (lf 11342651529)) (node (lf 32438747504683) (lf 9150621011627589025888) (lf 32438747504683) (lf 32438747504683)) (lf 15101173905) (lf 7986798679)) (node (node (lf 14161191059) (lf 9150395803058917769260) (lf 14161191059) (lf 14161191059)) (node (lf 97318390276241) (lf 1130491477332590612) (lf 97318390276241) (lf 97318390276241)) (lf 15101272279) (lf 3260687)) (node (node (lf 85231410240267290920763402) (lf 8486529193584326639668) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1130514568285077542) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 3490133)) (node (node (lf 1008894837821472912) (lf 9150539935839179931724) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1777863) (lf 999880487445118996) (lf 1777863) (lf 1777863)) (lf 9224435015574619766954) (lf 15704580202)))) (node (node (node (node (lf 548883) (lf 8855247886883911794712) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 8412724220483030745172) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 7969885257028256448574) (lf 120410416455883) (lf 120410416455883)) (lf 8855513644349823500462)) (node (node (lf 918828892453732493) (lf 123155772080156) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055131661) (lf 16845283350) (lf 26941055131661) (lf 26941055131661)) (lf 1744981) (lf 1007675)) (node (node (lf 117110136316053) (lf 9150611975841031946284) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309031) (lf 138003205521430) (lf 4228309031) (lf 4228309031)) (lf 12765696389844703002698) (lf 3277089)) (node (node (lf 15944730714125) (lf 8634031089679745056822) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 138000521297968) (lf 5033730115) (lf 5033730115)) (lf 1099008066820260036) (lf 3457387))) (node (node (node (lf 2483101701) (lf 8634058094784834912280) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 8486511197877514797142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 112713566560397) (lf 974947)) (node (node (lf 1433735) (lf 98967321215016) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 1130500272620437512) (lf 3288719403) (lf 3288719403)) (lf 52232775720983) (lf 141303889133792)) (node (node (lf 13745439023113) (lf 9150422829054728552500) (lf 13745439023113) (lf 13745439023113)) (node (lf 434217) (lf 1130534358689366042) (lf 434217) (lf 434217)) (lf 14832804045) (lf 3424565)) (node (node (lf 2214846487) (lf 8634112154473037873206) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 1130522267282505802) (lf 14295802051) (lf 14295802051)) (lf 1108016365720846502) (lf 3506553))) (node (node (node (lf 1122439) (lf 6862945485923151052828) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 8634103167064992415834) (lf 57727112224777) (lf 57727112224777)) (lf 14966972619) (lf 1859795)) (node (node (lf 1187981) (lf 9150638995239772962856) (lf 1187981) (lf 1187981)) (node (lf 16040452267) (lf 1130494775330652172) (lf 16040452267) (lf 16040452267)) (lf 66526426882133) (lf 3227913)) (node (node (lf 87971199090824) (lf 8855401024664405458996) (lf 87971199090824) (lf 87971199090824)) (node (lf 1126004372998013082) (lf 138000520839204) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1843297) (lf 3293511)) (node (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511622) (lf 6124985642184786214924) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 61030076801099) (lf 1035927978913873974))) (node (node (node (lf 352267) (lf 9150395794262824747036) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 131956428636256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1974417) (lf 16712130775)) (node (node (lf 29139004497941) (lf 9150404810258172526636) (lf 29139004497941) (lf 29139004497941)) (node (lf 797232803100295312) (lf 1130500273425743892) (lf 797232803100295312) (lf 797232803100295312)) (lf 14564384921) (lf 3162391)) (node (node (lf 87421711769747) (lf 9150620987438333214772) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309487) (lf 1130534359494672422) (lf 105015911309487) (lf 105015911309487)) (lf 15772459235) (lf 3490139)) (node (node (lf 2885984291) (lf 9150566957436944203852) (lf 2885984291) (lf 2885984291)) (node (lf 1613961) (lf 891817184522125334) (lf 1613961) (lf 1613961)) (lf 15906726061) (lf 6641584554839210524696)))) (node (node (node (node (lf 1335429) (lf 9150404799263056248856) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 8634103163766457532500) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981897982156300482) (lf 8191327250706466537534) (lf 981897982156300482) (lf 981897982156300482)) (lf 1974385)) (node (node (lf 385041) (lf 128653330300956) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 138001997799494) (lf 26941055082509) (lf 26941055082509)) (lf 102762974708232082422267924) (lf 208915397509180)) (node (node (lf 117110136283269) (lf 136350985551916) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680279) (lf 1130491477735243802) (lf 34638307680279) (lf 34638307680279)) (lf 121510733373595) (lf 3227943)) (node (node (lf 10478020865789331144716) (lf 9150548930943806783542) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13624713411) (lf 1130514569895690302) (lf 13624713411) (lf 13624713411)) (lf 57731273482279) (lf 3309935))) (node (node (node (lf 2483200005) (lf 9150593950447406153752) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 8486529212276024311894) (lf 57727112241189) (lf 57727112241189)) (lf 1695823) (lf 1007667)) (node (node (lf 1695919) (lf 102265856147496) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 1130522262853320712) (lf 3154468903) (lf 3154468903)) (lf 65427317907527) (lf 3219847)) (node (node (lf 48930482233367) (lf 8633995059783214399540) (lf 48930482233367) (lf 48930482233367)) (node (lf 335897) (lf 1130500274231050272) (lf 335897) (lf 335897)) (lf 53332690034775) (lf 3506491)) (node (node (lf 4228112411) (lf 128655075131446) (lf 4228112411) (lf 4228112411)) (node (lf 15369609413) (lf 118755511042136) (lf 15369609413) (lf 15369609413)) (lf 9076870067985174806694) (lf 3391869))) (node (node (node (lf 79790579942186610048679940) (lf 7527046286976412385308) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 9150639022727563657306) (lf 7046766601) (lf 7046766601)) (lf 16040845519) (lf 958549)) (node (node (lf 11879587985) (lf 6862999537914772619308) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 1130512367516958732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 66526426882073) (lf 3178765)) (node (node (lf 118757994471560) (lf 8634058110177997701172) (lf 118757994471560) (lf 118757994471560)) (node (lf 4094124077) (lf 138003608223780) (lf 4094124077) (lf 4094124077)) (lf 193520556818464) (lf 3260747)) (node (node (lf 87046200935750735069642768) (lf 9150611983537613340730) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503777987) (lf 7231790286609372577804) (lf 15503777987) (lf 15503777987)) (lf 13355992209000575549514) (lf 12483354682))) (node (node (node (lf 42334217805837) (lf 8633895967397272535068) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204227498147) (lf 126459138850916) (lf 129204227498147) (lf 129204227498147)) (lf 6107603027) (lf 16577650871)) (node (node (lf 83417800140907063963435012) (lf 112161729380396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 1130525562193559572) (lf 3691421747) (lf 3691421747)) (lf 14564368537) (lf 3293463)) (node (node (lf 120409073885339) (lf 9150666023434607001652) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844126878) (lf 1130512369530224682) (lf 105015844126878) (lf 105015844126878)) (lf 15504007363) (lf 3440993)) (node (node (lf 11476983971) (lf 9150611993433217990732) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1071965570347876374) (lf 1663051) (lf 1663051)) (lf 15906676941) (lf 9150341748868272947224))))) (node (node (node (node (node (lf 286725) (lf 7527082313574408159256) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 136353133035596) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 7305766428382346068006) (lf 58829979623499) (lf 58829979623499)) (lf 62129856929871)) (node (node (lf 112710479126669) (lf 8412670146501176623132) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053937981860438178) (lf 128658296356966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14295916691) (lf 140754200477940)) (node (node (lf 117108525670547) (lf 9150548925446248644652) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187605) (lf 137999849668630) (lf 3557187605) (lf 3557187605)) (lf 16711884953) (lf 3277083)) (node (node (lf 981886983952629915) (lf 8633913996089433210934) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516129) (lf 1130534359763107882) (lf 516129) (lf 516129)) (lf 57731139264549) (lf 3457381))) (node (node (node (lf 1335443) (lf 8265096191712208519192) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 128657088397396) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 8781650087062056714310) (lf 1679437) (lf 1679437)) (lf 202317723664432)) (node (node (lf 647199) (lf 7822230227550390878248) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 1130484879457419272) (lf 97318390292621) (lf 97318390292621)) (lf 9003002018649834406084) (lf 2105565)) (node (node (lf 7822230220957885309060) (lf 8486322028001467220020) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16510337207) (lf 1130507970409906202) (lf 16510337207) (lf 16510337207)) (lf 9224362949183415074970) (lf 3195179)) (node (node (lf 88521223348365) (lf 9150566945342316298294) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1130514570298343492) (lf 15235375299) (lf 15235375299)) (lf 61029808365607) (lf 3424627))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (node (lf 7046766631) (lf 126458199326806) (lf 7046766631) (lf 7046766631)) (lf 7449731143) (lf 2056437)) (node (node (lf 3288473613) (lf 8265105207707556298792) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 666609718919331852) (lf 7449600047) (lf 7449600047)) (lf 999917878962176198) (lf 3293443)) (node (node (lf 2214797333) (lf 8412670159695316156468) (lf 2214797333) (lf 2214797333)) (node (lf 34638576050203) (lf 1130522264463933472) (lf 34638576050203) (lf 34638576050203)) (lf 123710025162911) (lf 3547567)) (node (node (lf 10805829787) (lf 9150503897146556252218) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 138004682096744) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642341) (lf 3539325))) (node (node (node (lf 10268778629) (lf 6862999529118679597084) (lf 10268778629) (lf 10268778629)) (node (lf 96768366002312) (lf 8634103170363527299168) (lf 96768366002312) (lf 96768366002312)) (lf 1974477) (lf 2007221)) (node (node (lf 1812127763) (lf 8264952087519248678956) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 137998641578004) (lf 97318524526761) (lf 97318524526761)) (lf 14564384981) (lf 3162383)) (node (node (lf 50031738724379) (lf 8855446060660679245876) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 1130507971215212582) (lf 4094074925) (lf 4094074925)) (lf 15101272225) (lf 3391829)) (node (node (lf 123705863938201) (lf 128655343566906) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630405) (lf 666609717644263436) (lf 1630405) (lf 1630405)) (lf 9224444023324234498250) (lf 1117019160485757030)))) (node (node (node (node (lf 286731) (lf 8264952076524132401176) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 117661971955796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 8191246172719034187814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507192058063)) (node (node (lf 774704907479523460) (lf 119857237147676) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (lf 14698569923) (lf 2056315)) (node (node (lf 117108525703317) (lf 119858310889516) (lf 117108525703317) (lf 117108525703317)) (node (lf 1999029) (lf 138001863180310) (lf 1999029) (lf 1999029)) (lf 52232909905947) (lf 3178785)) (node (node (lf 18143888236565) (lf 8412634131997808754742) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441185969645944864) (lf 1130514568956166192) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 13134604253569890156580) (lf 3359083))) (node (node (node (lf 1089541) (lf 8265105198911463276568) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 9150566962934502342742) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1495237412451287052) (lf 1153054011731837104)) (node (node (lf 1433745) (lf 8486313014205142695976) (lf 1433745) (lf 1433745)) (node (lf 129753983303820) (lf 137997836386312) (lf 129753983303820) (lf 129753983303820)) (lf 9003002018649834291348) (lf 17249018097)) (node (node (lf 84023517546408279848181766) (lf 8043618184630142189620) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 450601) (lf 1130522264061280282) (lf 450601) (lf 450601)) (lf 14832853149) (lf 3457325)) (node (node (lf 990879889489035404) (lf 123157516910646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953868503918561476612) (lf 1130525565549002822) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 127008828350631) (lf 3424633))) (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 136353804124246) (lf 57727649128485) (lf 57727649128485)) (lf 1827023) (lf 2023635)) (node (node (lf 9731940489) (lf 9150593959243499175976) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 1130491476795719692) (lf 16040468655) (lf 16040468655)) (lf 1108007568553951430) (lf 3514795)) (node (node (lf 88520954912905) (lf 116560312827956) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911211163) (lf 1130534359092019232) (lf 105015911211163) (lf 105015911211163)) (lf 1008928926708908190) (lf 3211591)) (node (node (lf 14966579355) (lf 117660227125306) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512300269574) (lf 5682263784414951669772) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13282196222757368004648) (lf 1080956277062172683))) (node (node (node (lf 6198790635083801870468) (lf 8486313007608072929308) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827026571307) (lf 126458870415456) (lf 58827026571307) (lf 58827026571307)) (lf 16174915729) (lf 7986798647)) (node (node (lf 14161240211) (lf 98967589650476) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 137998641692692) (lf 132503030833321) (lf 132503030833321)) (lf 136904298930391) (lf 3293455)) (node (node (lf 85232590831888008332066826) (lf 8634103146174271488052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 1130522264866586662) (lf 4228341815) (lf 4228341815)) (lf 7181475939) (lf 3359067)) (node (node (lf 1008894837687255184) (lf 116561923440716) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1630345) (lf 8191075026037589147668) (lf 1630345) (lf 1630345)) (lf 16175177963) (lf 16644104312)))) (node (node (node (node (lf 548899) (lf 9150395792063801491480) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 9150593983432754987092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410282221763) (lf 8191246185913173721150) (lf 120410282221763) (lf 120410282221763)) (lf 1080995317913600174)) (node (node (lf 918828892453707908) (lf 9150611967044938924060) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 33538124898341) (lf 137999045009434) (lf 33538124898341) (lf 33538124898341)) (lf 46734814781461) (lf 2056427)) (node (node (lf 99516339626117) (lf 125355869110316) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309015) (lf 138003608223766) (lf 4228309015) (lf 4228309015)) (lf 12765696389844703002650) (lf 3178789)) (node (node (lf 18143888187405) (lf 116560447045686) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1130534360165761072) (lf 5033746499) (lf 5033746499)) (lf 134156258156740) (lf 3539307))) (node (node (node (lf 4630585349) (lf 9150566928849641881624) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 8634085150467459645526) (lf 1384489) (lf 1384489)) (lf 130305886871693) (lf 974931)) (node (node (lf 1695879) (lf 7896026211044618059816) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 1130507969201946632) (lf 3288719399) (lf 3288719399)) (lf 48934106488855) (lf 3162371)) (node (node (lf 1677910037) (lf 102266661453876) (lf 1677910037) (lf 1677910037)) (node (lf 434201) (lf 137999446999072) (lf 434201) (lf 434201)) (lf 14832803997) (lf 3506485)) (node (node (lf 4228128799) (lf 9150620988537844842550) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 1130525565817438282) (lf 15369543875) (lf 15369543875)) (lf 1071983720075411622) (lf 3187075))) (node (node (node (lf 1368199) (lf 9150341751067296202780) (lf 1368199) (lf 1368199)) (node (lf 3288670217) (lf 125358956118106) (lf 3288670217) (lf 3288670217)) (lf 16040714443) (lf 1126035163149254866)) (node (node (lf 10805715081) (lf 128654135607336) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1130496974353940492) (lf 12819226791) (lf 12819226791)) (lf 48934106603545) (lf 3260681)) (node (node (lf 972865490711117960) (lf 9150548929844295155764) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 137451504222362) (lf 138001460477988) (lf 137451504222362) (lf 137451504222362)) (lf 53332690018337) (lf 3342663)) (node (node (lf 2214830105) (lf 9150593969139103825978) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 6272559594774731063308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076801067) (lf 12214919222))) (node (node (node (lf 614411) (lf 98966515908636) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 136354475212896) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1080987069697327248) (lf 16712130743)) (node (node (lf 46731190542357) (lf 100067101294636) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855234388183685070992) (lf 1130507970007253012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15101272277) (lf 3211543)) (node (node (lf 102815008792731) (lf 126455917625396) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 1130500274902138922) (lf 105015911309471) (lf 105015911309471)) (lf 15369789635) (lf 3277151)) (node (node (lf 2886000675) (lf 119860458373196) (lf 2886000675) (lf 2886000675)) (node (lf 14564237449) (lf 972881979022753814) (lf 14564237449) (lf 14564237449)) (lf 16175177957) (lf 6862945483724127797272)))) (node (node (node (node (lf 1597573) (lf 100065759117336) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 9150611997831264501844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053955576194228418) (lf 1071961172301643838) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 62129856913457)) (node (node (lf 647185) (lf 136349911810076) (lf 647185) (lf 647185)) (node (lf 11068316686594672508964) (lf 138002266234954) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 12544308434414017740820) (lf 2105595)) (node (node (lf 7822122132367603810436) (lf 6863008549512073887796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34638307581975) (lf 137999044345882) (lf 34638307581975) (lf 34638307581975)) (lf 122610245001371) (lf 3260711)) (node (node (lf 10478020867438799912972) (lf 117659958689846) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14161584323) (lf 1130522266477199422) (lf 14161584323) (lf 14161584323)) (lf 61029942616135) (lf 3408241))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (node (lf 3288670247) (lf 8634103164865969160278) (lf 3288670247) (lf 3288670247)) (lf 5302214727) (lf 811091)) (node (node (lf 927837191354318982) (lf 112161460944936) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 1130525561388253192) (lf 4228243499) (lf 4228243499)) (lf 52232641372183) (lf 3227907)) (node (node (lf 1677910025) (lf 9150503893848021368884) (lf 1677910025) (lf 1677910025)) (node (lf 991273) (lf 1130507970812559392) (lf 991273) (lf 991273)) (lf 12913153249393756454942) (lf 3277119)) (node (node (lf 6375596059) (lf 131953610063926) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 1130534362850115672) (lf 15369674949) (lf 15369674949)) (lf 62129454243941) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 7822194192156302082076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318121824393) (lf 128657491050586) (lf 97318121824393) (lf 97318121824393)) (lf 1695949) (lf 958517)) (node (node (lf 1319057) (lf 7527082324569524437036) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 1130514566540247052) (lf 1450033) (lf 1450033)) (lf 66526963769429) (lf 3195149)) (node (node (lf 972865490711117960) (lf 9150566944242804670516) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094124061) (lf 16845176868) (lf 4094124061) (lf 4094124061)) (lf 193520556769312) (lf 3375437)) (node (node (lf 88521357631641) (lf 8634112156672061128762) (lf 88521357631641) (lf 88521357631641)) (node (lf 14430101703) (lf 7305577262904345001996) (lf 14430101703) (lf 14430101703)) (lf 13355992209000575549482) (lf 1035945568885194763))) (node (node (node (lf 80999653353768227677749252) (lf 9150404801462079504412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 9150639028225121796196) (lf 129205167038635) (lf 129205167038635)) (lf 6107619411) (lf 2039929)) (node (node (lf 86321931657363) (lf 8265096202707324796972) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 1130534358286712852) (lf 3959857203) (lf 3959857203)) (lf 136903762026649) (lf 3326231)) (node (node (lf 120407194820755) (lf 131953475846196) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015575691422) (lf 1130514568553513002) (lf 105015575691422) (lf 105015575691422)) (lf 15504007331) (lf 3490145)) (node (node (lf 15235080355) (lf 125358016593996) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 999917870841004054) (lf 50033081294923) (lf 50033081294923)) (lf 15906676909) (lf 92369177608216))))) (node (node (node (node (node (lf 548869) (lf 7822230218754297856024) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 8265105231896812109908) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979639883) (lf 855775195645329446) (lf 58829979639883) (lf 58829979639883)) (lf 62129856929839)) (node (node (lf 95118293049477) (lf 8634031075386093895708) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944579064430763) (lf 131956831289446) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14698602707) (lf 1153058410315284696)) (node (node (lf 117110136283283) (lf 117659287601196) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074901) (lf 138000118136854) (lf 4094074901) (lf 4094074901)) (lf 9150593986187843240088) (lf 3375389)) (node (node (lf 981886983818403986) (lf 9150422830154240180278) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228259873) (lf 1130507971886301232) (lf 4228259873) (lf 4228259873)) (lf 57731139018789) (lf 3506533))) (node (node (node (lf 1597587) (lf 8412670144302153367576) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 131955623329876) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 1071978764487688286) (lf 42336231399437) (lf 42336231399437)) (lf 16175194349)) (node (node (lf 647215) (lf 7896017203845363302440) (lf 647215) (lf 647215)) (node (lf 96768634470540) (lf 137997836271624) (lf 96768634470540) (lf 96768634470540)) (lf 9003002018649834406036) (lf 2007261)) (node (node (lf 84022336846697872777953286) (lf 8633895980591412068404) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16510279846) (lf 1130511268944838682) (lf 16510279846) (lf 16510279846)) (lf 15101305051) (lf 3244331)) (node (node (lf 990879889489084564) (lf 119858981978166) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 1130525565414785092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 65428391780391) (lf 3506547))) (node (node (node (lf 13221601413) (lf 9150638986443679940632) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 9150639020528540401750) (lf 57727112241161) (lf 57727112241161)) (lf 7449862223) (lf 2007251)) (node (node (lf 2214731785) (lf 8412679160297501147176) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1130484879725854732) (lf 11879702699) (lf 11879702699)) (lf 1108007568621101266) (lf 3318163)) (node (node (lf 48929945329673) (lf 8634031088580233429044) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 999887086461632544) (lf 32439015923739) (lf 32439015923739)) (lf 122610245099679) (lf 3178821)) (node (node (lf 12819112095) (lf 9150539925943575281722) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 5460866824533992112136) (lf 125907840311429) (lf 125907840311429)) (lf 66527500738601) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 7822230220953321111580) (lf 92919001391241) (lf 92919001391241)) (node (lf 11812544648) (lf 9150612004428334268512) (lf 11812544648) (lf 11812544648)) (lf 1679505) (lf 8121147495)) (node (node (lf 5570256915) (lf 8412526040109193527340) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849709) (lf 1130488178797658132) (lf 132503030849709) (lf 132503030849709)) (lf 136903762043093) (lf 3211535)) (node (node (lf 50031738740763) (lf 9150593965840568942644) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 1130511269750145062) (lf 4094074909) (lf 4094074909)) (lf 9445746397716005191840) (lf 3424597)) (node (node (lf 1008894837821505688) (lf 131953878499386) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14564253893) (lf 8781316788803793485836) (lf 14564253893) (lf 14564253893)) (lf 9224444023324234498218) (lf 15436144742)))) (node (node (node (node (lf 548875) (lf 8412526029114077249560) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 9150566961834990714964) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 999890383721447462) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1080995317913796814)) (node (node (lf 918820095555379332) (lf 8412724189696705167388) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055131685) (lf 136355548954736) (lf 26941055131685) (lf 26941055131685)) (lf 14698569875) (lf 1007723)) (node (node (lf 99516071190661) (lf 123156845821996) (lf 99516071190661) (lf 99516071190661)) (node (lf 16376045716) (lf 138001997414422) (lf 16376045716) (lf 16376045716)) (lf 52232909840411) (lf 3211553)) (node (node (lf 18143888236557) (lf 112162400469046) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1130522265537675312) (lf 1597507) (lf 1597507)) (lf 134156258156770) (lf 3391851))) (node (node (node (lf 872488965) (lf 9150548914451132366872) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 119861129461846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13758980293) (lf 974965)) (node (node (lf 1695889) (lf 8633886966795087544360) (lf 1695889) (lf 1695889)) (node (lf 129754184654988) (lf 1130494775062216712) (lf 129754184654988) (lf 129754184654988)) (lf 1761367) (lf 17249018081)) (node (node (lf 84023517546408279781031942) (lf 8633913994989921583156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 450585) (lf 1130525562596212762) (lf 450585) (lf 450585)) (lf 15101305045) (lf 3522861)) (node (node (lf 1302559) (lf 9150611981338590085174) (lf 1302559) (lf 1302559)) (node (lf 11953940561512599404548) (lf 138001997692998) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131407143297191) (lf 3449251))) (node (node (node (lf 319495) (lf 136349643374616) (lf 319495) (lf 319495)) (node (lf 2751766537) (lf 8634085152666482901082) (lf 2751766537) (lf 2751766537)) (lf 1958095) (lf 2056419)) (node (node (lf 10805715085) (lf 125355600674856) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 76974068629516) (lf 11745452199) (lf 11745452199)) (lf 1777753) (lf 3178761)) (node (node (lf 119307280490633) (lf 8265105214304626065460) (lf 119307280490633) (lf 119307280490633)) (node (lf 137451705688234) (lf 137999849668644) (lf 137451705688234) (lf 137451705688234)) (lf 1008928926440472734) (lf 3227975)) (node (node (lf 14966841503) (lf 8634058113476532584506) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 5903624713299868942348) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13282196226605860044840) (lf 12080701492))) (node (node (node (lf 106507) (lf 8633886960198017777692) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 9150639026026098540640) (lf 58827831877675) (lf 58827831877675)) (lf 1974497) (lf 7986667575)) (node (node (lf 115459056894099) (lf 8486322023603420708908) (lf 115459056894099) (lf 115459056894099)) (node (lf 132503030833297) (lf 1130494775867523092) (lf 132503030833297) (lf 132503030833297)) (lf 123709622509721) (lf 3326223)) (node (node (lf 85232590957989897477251082) (lf 9150611980239078457396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228309039) (lf 1130525563401519142) (lf 4228309039) (lf 4228309039)) (lf 7181492323) (lf 3391835)) (node (node (lf 1335331) (lf 9150548943038434689100) (lf 1335331) (lf 1335331)) (node (lf 14564253833) (lf 999887084514967574) (lf 14564253833) (lf 14564253833)) (lf 15906726117) (lf 8412417942723020161048)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966247473176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 123159530176596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206375243971) (lf 891817186803892286) (lf 129206375243971) (lf 129206375243971)) (lf 1080995317645164718)) (node (node (lf 139271) (lf 125354795368476) (lf 139271) (lf 139271)) (node (lf 24741897609229) (lf 138000118751274) (lf 24741897609229) (lf 24741897609229)) (lf 12544308436063486623812) (lf 2056411)) (node (node (lf 117108525670533) (lf 9150638997438796218412) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691307031) (lf 16845176854) (lf 3691307031) (lf 3691307031)) (lf 12765696388194831515674) (lf 3195173)) (node (node (lf 10478020867438799962132) (lf 8043744286519220420662) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5570617411) (lf 1130511271360757822) (lf 5570617411) (lf 5570617411)) (lf 1892455) (lf 3244399))) (node (node (node (lf 1409392645) (lf 119856968712216) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 9150593984532266614870) (lf 2751782949) (lf 2751782949)) (lf 13758931085) (lf 1007715)) (node (node (lf 1433759) (lf 8264961092519480180776) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 1130512367248523272) (lf 4228259887) (lf 4228259887)) (lf 52232641470535) (lf 3187075)) (node (node (lf 18143619768329) (lf 7822338320538517733428) (lf 18143619768329) (lf 18143619768329)) (node (lf 991285) (lf 1130494776672829472) (lf 991285) (lf 991285)) (lf 14832738461) (lf 3522869)) (node (node (lf 6375612447) (lf 126456051843126) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 138002266128458) (lf 117111747289283) (lf 117111747289283)) (lf 1108012517094375590) (lf 3219847))) (node (node (node (lf 1630343) (lf 6641602571436743295004) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 8634112174264247173210) (lf 7046832169) (lf 7046832169)) (lf 14966972615) (lf 991349)) (node (node (lf 11879456905) (lf 131952670539816) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1130500272888872972) (lf 16040452263) (lf 16040452263)) (lf 66526963769431) (lf 3293449)) (node (node (lf 118757994471572) (lf 117659824472116) (lf 118757994471572) (lf 118757994471572)) (node (lf 499771) (lf 138001997414436) (lf 499771) (lf 499771)) (lf 193520556818520) (lf 3195211)) (node (node (lf 6509830173) (lf 123157785346106) (lf 6509830173) (lf 6509830173)) (node (lf 13893165251) (lf 6493920523659648335884) (lf 13893165251) (lf 13893165251)) (lf 61030076604459) (lf 12214255627))) (node (node (node (lf 1155085) (lf 8043600157037493141532) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 8634112179761805312100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1728595) (lf 16577781975)) (node (node (lf 46732801155093) (lf 8043618180232095678508) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961229026328720) (lf 1130512368053829652) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 123709622493337) (lf 3227927)) (node (node (lf 102814874558611) (lf 9150639001836842729524) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192430) (lf 1130507971483648042) (lf 105015844192430) (lf 105015844192430)) (lf 15369789603) (lf 3318163)) (node (node (lf 3422871587) (lf 9150593979034708475980) (lf 3422871587) (lf 3422871587)) (node (lf 1777801) (lf 999903577189629974) (lf 1777801) (lf 1777801)) (lf 16175177933) (lf 8264898033328603856920)))) (node (node (node (node (lf 1204359) (lf 9150503878454858579992) (lf 1204359) (lf 1204359)) (node (lf 100616656707747) (lf 125358553464916) (lf 100616656707747) (lf 100616656707747)) (node (lf 1053962173398221003) (lf 972886378143219782) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 202317723713640)) (node (node (lf 253963) (lf 6641602578033813061672) (lf 253963) (lf 253963)) (node (lf 11068316686594672508940) (lf 138003608412254) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 12544308436063486509076) (lf 2056429)) (node (node (lf 7822230220957885309074) (lf 7896026217641687826484) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65425170161703) (lf 1130494776270176282) (lf 65425170161703) (lf 65425170161703)) (lf 9224371956933029675210) (lf 3309863)) (node (node (lf 88521223397525) (lf 8265123229802647207990) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1130525565012131902) (lf 15235326147) (lf 15235326147)) (lf 61029942616103) (lf 3457393))) (node (node (node (lf 9463472261) (lf 9150611964845915668504) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 9150611998930776129622) (lf 26940786663433) (lf 26940786663433)) (lf 6375989323) (lf 811059)) (node (node (lf 1187857) (lf 7896161319033439420456) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 137997836943368) (lf 7449468971) (lf 7449468971)) (lf 65427317907479) (lf 3252619)) (node (node (lf 48929945346057) (lf 112162266251316) (lf 48929945346057) (lf 48929945346057)) (node (lf 991257) (lf 1130511269347491872) (lf 991257) (lf 991257)) (lf 12913148743045081579550) (lf 3350935)) (node (node (lf 4228112407) (lf 136351656640566) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 122054045925470) (lf 14295801989) (lf 14295801989)) (lf 66527500755045) (lf 3441021))) (node (node (node (lf 9740061023700435124228) (lf 8412490002516081475612) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768366002312) (lf 131956025983066) (lf 96768366002312) (lf 96768366002312)) (lf 1843407) (lf 2040053)) (node (node (lf 1450129) (lf 7822230229749414133804) (lf 1450129) (lf 1450129)) (node (lf 3288703017) (lf 1130525561656688652) (lf 3288703017) (lf 3288703017)) (lf 53332287332377) (lf 3244301)) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (node (lf 499765) (lf 138004682096676) (lf 499765) (lf 499765)) (lf 15101321433) (lf 3457357)) (node (node (lf 123705863954589) (lf 126456320278586) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503843527) (lf 7453151215494289850380) (lf 15503843527) (lf 15503843527)) (lf 13355992209000575352874) (lf 1053962166686400519))) (node (node (node (lf 81000833945388945089052676) (lf 100066027552796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082649251) (lf 128658162139236) (lf 102816082649251) (lf 102816082649251)) (lf 14430150867) (lf 8121032793)) (node (node (lf 99516071190675) (lf 9150539918246993887276) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 137999044263958) (lf 3959873587) (lf 3959873587)) (lf 16711950553) (lf 3162395)) (node (node (lf 120409073868947) (lf 136351522422836) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 1130522265135022122) (lf 860289795624386718) (lf 860289795624386718)) (lf 15772442819) (lf 3514795)) (node (node (lf 15235113123) (lf 126457528238156) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 118754235842582) (lf 58829174317131) (lf 58829174317131)) (lf 15906480301) (lf 6641602569237720039448))))))
set_option maxRecDepth 524288 in
private def p28529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdea04bc7b50de50026004869f05aa09ac1548055007a1a843278649015606bc0e781cb038e1bd403982bf15da025c11a822f193a00fc036808d034e03f401583db0b612bb65a98b03163a2cd45ad80cb088e294c09c8c9694a7062c0c6808d008a2bb204bc03d05aa09ac37a82bf00e6071c0e581cf035e02ac34f82a90d2e1a543278645012e2cec5918b091722111c6418ab3007e02442188437171a164c5c485d70a1e294c2c38b92992f013465e4c83809a00cc06381371213016c05486ff992e1b3a04bc03d05aa09ac37a81f3038e072c0e781af01721a7c154828f012e1a641bb83110dfd025e34b8695012e032c35d8ca916851bfe15f80730d2e1a541c58b1b16022d24072804d088e1aec0548b430dd2316435f8b410dee12f409746f5838e072c0e781af0d322dd45908b0717022ce415c807101ca013422380cb01521ba435f86f719a20dda004c69f05aa09ac154803d0d2e1a5400d8025005232e437f8ccf015602e40d781cf038e02440468423084a062c37a8025197201cc15f8c83001209245918b91171a0394223850f0bae103c65d816c8d770afc03986970d2a11042eb890904e61c9435d86e70152032c58d850f169100265a98b1d166a2d6c5ac80e50196002264ec249049e2aca641cb0904922c0a37fc6990dfe087c1bb46f58dea2c1a37fc01b0d3e0b5413582a9007a1a644518c9d0dfe2c1c6728091084a320c66d4ce58d3202ac1bd4cdb80521a5c34a8423004a32e416a826b164206e400d8055011a02f40c581cf038e1bd264ec69511a91bfe34c826f11751bd659c8b7516422e045be80cb057201c40728009888e143c004426b8d321a5437a403d8d3e1a6434a826b195a0b5401e82a90deb07ec145403d8d320ddc13586ff16be0a945c281f306222c640268cc7169a327409c8cdb024e1bd435d86b900e6338c672803d00662ea41f98ac099cb1a5c34a8017071e10845dc8393072a2ea41f28bb099c707cc039843708622ea45dc803d0726005a670c59707a9337e34c8cdd83960dea66dc0e101ca32e45994cd985a20dea66bc1c7064e0dfa66ac2b5009e1a6405486e90d7e0ddc38d83110429334e188837699a30c4409c8126995b1a646564caf995e1c62667c699198533360dc8126999706846604cc987be16c2655c7b50e311d6e029806c8dff09ac34f82ad15c609ac3828cc7169a030c64e82cb00de0a3434c86970d2a0a2c5af8025005200e465c8b33031e01f436d86b70dfe0dec05c81cf08462f0c58c8bb901ca143c0b647058d3e0aba135cc9f170a09ac6638b9519560a3c5af46c38f6a1d2a004c16d0e021c1435d86c30dce1d6c05480090815331e0e38cc58d320b2c1bd426b9956327c5c28073169a327466280ab039e072c5e18b191666324409c8c9501ca09ac06180c715c62b0401f8091084a10c421b8bb91752143c1c9816d081632ee38287990eb509ae02680730d321a5465d80a904d609b44f24cbb81ca013465d4ca7994e1bb2662cb4d071633141658b94998b1a641bd4cc385aa0dea660c6990d2e0612646c64900aa0c9c6464cbf8d6e1b3c02d4cbd81ca02a465dc6e50dce1ba435b86bb0d7e1c3438086f703b605b429d81289973072c6444cb78da6018a65ac6f90f321c72659c12700b632c63798caf8f6a1b3a655ccab0d2e2432655c69919560dec16a8cad990e0dda655c6970d2a194432481cf03962f0c58c8b330a1e2ee462c8bb1099a12f44834ca98862107a653c215194b1b1c38f4ca385aa0c9a3c7c7bd0f1d328638f80a90d8e1bb264fc6990d2a0b441434c9d83662c6264dc1f5042932660548731192f1ed43724c95831606340c78afd15c6324e022808c99231a5c34a8443087e323e5d88c591771323634c80b101660dfa645c69d0c921914342479f8c421b2e365879e99131a6434b8188990f192419343798d320dde1bc80b706ed321634c869505b21864641c0b906f5320633183b90a66129263fc1fd0ca931f632f84f90d051b3636687b298f701ac132410b821631be332830e8d13197c27886888ab71a6c2ad8c6f0f7531e633a8c7498ef197c356868298eb197c3444c738cbe11fc2738c7298e3042c6384c738232129a638c65f061d31be3de877898db078c08681a698d7198c23f84e90a6a04342534c698cc6044c18747a588f612623b6c7a50c851c2638487678f5e1d9a383c76d0f8e1c1a633c65f0ce21a12632c76318c71f1c3b64c618cbe1a0a1a8c69906a11cce3d7873298bf0b3c1424c5d8f5a1ebc3bd4c5b85a20a1262cc4510742108a345c6af0d150d5634c835498af1e6437c4c55816a00aa629c69b0f061ebc3df4c5188b602f2627c0eb092131363258653098d07b6338868883cf07b405581e6989713fc3454c498cbe1a2a623c0b703d1311634a869913c9132e06d82f6898b132c32684c498872ae42878abc8a9719942ca441b8736106a2a4c54b017215222b1c1c90ac611342a6441b885e112420d4c418a6e1aaa61fc691080a30f6289869b0eda30ee3e387b898731eac3c0c7bd0f0130de348829d186b1a6c39687a10f8130ce34884050a2d30c607580ed034d30be22f84710179181e2418485005518163028607015130b61708624985707ec1678232916f1a4429d847d0a2522d6198833d116e135c45a4c2985c20a72340c6570d01) (q (ReplayFast.packedGroup 6 0x4ec580814b154d04ee09f813b15552d165898b45026e2aea51ac4b30aaa28d2493c395079923c631586148d9b1b343b547ad8aaa12cc29c84c70ace28d23b7c7bd0edd1e961bc8695065a26ea3b2c7af0f590de634a837911a91ce63de876486f30de413587390f4a249c47889b993722cf254cc423173526e61c58b8691e3249c585804d170e1a5c34a8699038a06240c28ccb004a009c074818b15b22bd403780c5006e01f436e87b70dce23c414580bb05620b4c2118ba317361104054856303822e7a478c6450c921a7c34a82ab064a0c3c478832b11d1264e1458b76924f192440cc3250ec71d8c62247a584d62c8c39c838316491ce61358cdf190e2c8a135c6990e7235cc66e87390d320ddc39c8649064e1a646b9837b039e2cbc57f81af198e2c6c12e8c8504d62c74554803d16421bd422382bf19051d8e1b68d368e7319241928c450d2a1ce41b689ba8e7319241928c451afa1a5c34a89a315320d5c32286490d1a1a741868b55124e0c241818337066a0d244dc88190e721a1c27e87c7099e264c3b187a49afb1914324869d0d2a0cac198830d1b1135e62d985b708b218521bcc379188920466bf8b2486f31a641bc8d7319ba1914327869f0d2a360458e43799af235f41bc88110622361c6c6c3171615362e5cd84411745361634a86991b0920461888d8716ca2d541888d8716160a3432286950d320c346c58c89016e07141438b3d16ee04e41478297170e2b6412e8d7502a62bd418488109b17191418683111b0e192434e869501d22bd418483311b131a144bb4d878d3235cc0e5837e86f335f4592831106f136161448287004a02dc6444d83806a017a6c0c30d12f2163c1048a7e9aff0e0c5914d7d86da0dac6bc4d7b838a332a6bcc6490d2a0c944dd4d758d2e1a646ba4d778d2e1a64017803115b22bd46bac0e90346061a66fccdf1ae70b641658d08958f0b641bd48a3826e04cc5758ccb158d095e64382571145359e59085d71655095e16e8d67001208f412b8b709acf1a6416c8d6706f5310e6218aa89ae31a5c2b14d67990e071c451825707162d2a643c69906ee359c6434d6f8c9e192434a8d6d8b6e18626b5c44f017935a615982b516c1359e16e8d09190b1a641bb8225190935860208d609a93110c21f8d489acb092c5a74d1b819a346a649c0ab1925358e6b18d65158e06345654d65832a063c5734d6395d62c6c0c98acc9ac3014c06c806c9a7b34f457f81b1160134e63da872285370a6c69c8ad49abf03340364d5d8abe13226adc6970d2a2df462c8b7a99ab07d466a4d598d2e1a5420f8d41084a00bc03f4d57809e326c10d85a916f535563d4871a9aa72c1c5788ab11aa304cc0934d4f81920314551429b85360a4c5a84d4d8f521b4a55bc6970d2a2ae462c8ab69a6b013c11f8d349a971a5c34a8441088a35265b58c5916d1351e02680a919ce04ba6a2c697095e12f42a88b6e9a871f1c39c49b3862e26ca6a0c6970d2a316420f843115b534fe06580c9155534f60d981b9163534ee2598a2a9a730a3c5684d378d2a26ea69ac03100b5335e34c864919ad34ce5b585a91755326664c82e29a632e245694d2f8b52167c5d74d2d8d2e1a5458f8b2b0b5231645944d2b96d234a62ce8b709877190c34d8c3b0f45349e3db87249a4b0fb455c4ce599ca1c6a691c04f1a1534860d8818f015201fc68fc6e50f6a1b6a68ec0470121346e01f808c99531a644ef4b89889232a2364c441088a2eaa363c75501521b2437746b78e321c7c35b86c70d9e1d4c5c446bf8d7e346637480a89a2f02a437286e90d6e1afc367874f17132e2402f4d1581520f3c3748d138f521d3a688c71f0eee1d4a687c04f00a22da2686c1ef0515342e0fa821699531a5c34a8ca89a1300246564d05872a12f41ea4cfd8b3e2e4a67ac5a9079d33ce012828a99df0b441454ceb99962cea674c6970d2a11042228cd1971a31645c546bb8ac62cea004c69905aa33f401e8cf319de002416a869919f61c1416a869906ee0dec18881cf03961aec67a8ad68d770afc03982351a0a0a4c0628ceb19a2111c02680a90dca1ba435b86bf0e621bdc17186bb0c3a33a2680cc59175933ce0048705193e00f456a8d0119e533f60d7837a99df00243828c9f05aa00f434c8cef15aa33ec6794cf98dee049a679cb75018a01bc15c82d50d322ce41bd81af039e072c5838b8119e62c82677c03d00121c1416a80550d3201cc15f8cfd1a020ddc1bd8311015606bc0e781cb1a0a33ac22380c50526334402682bf00e602a437486bf0dee33bc09386bb01ca2cba677c131026a04e45758cf919dd1aee02686970d2a049c096801101ca12f435d8d07965231645954d05959a2b2456f8acb0196013409c84471a0703946674d0185aa1a6467d4cff80b6000c0934cfd807a002416a869915ae33d467dc1c706f533e6020806c99ef112405e4cf5857e01cc16a869916760dec06181af039e072c5848b91164633ce09c8447031e325a678cce7015133be0268b1b15560394064813d199f333c0544ced8f521bda675c38b169133a658b81391695339e37b8ce58f521ba266dc38b163533461c58b00999f1bac62b8126997b12f45154cbb84aa2aa265ccc9d165e070457f4c9d837206f458a4b89800e0f3a576c5d716211bd603880731641002616a86990012) (ReplayFast.packedGroup 6 0x62c5b5807506de1edc36e807d15a6364c1c38b6286df1b9c1b780a89b7702846db8d4919fe071459b813703962d946bd81af009601cc15e8c869b6f00bc0188ad31aea2bba6d8c04b1b4300d402e4d498d2e1a546a440a399fe071405c80b70d2e1a5434c8ae71b42028c21f8447088632446ad86190c2a16bc5d58b410846350409b862b004e00bc5c581870526062c6c44da199fe07140e5804b1b421d2c3da86cf1b6200cc6db8b3d018e04dc02d8253174136e61628b849b6f0c5467f4db58bae36ce4788b4c9b6333fc0e5831516a936be34e869f0c5a16bc5c58b41070e2e626d6c315173536ae232841e9b430c4467f81cb0096368418a8ce09b5302e402586970d2a2d6462c842316ae0e3c25e83cc99c302e405b80b10d2e1a545cd8c5908462e64014838f097a33841194da7897a27326d0cae719fe057c18781cb1b42175c6d2c31516ed36861888cff0396012c6d08da51b4e165c6828da90b5e0c545cc4da9862a2e8a6d3c0b9016e1a5430c8b5e9b4b01d45738cff038a072c0d780b9016e1a546d3861900ea2b9c02585971a0a16bc5cc8b411b4a2dea6d3cba3169a2e146d2c2bd1905368605b80b1009608d411885971a0a34345af8253178934362d78b5704a62eba67fc1cb161607145a9c38516011b8e2cb822e841f02ac05b86090c360be2050c1c5039a072c0d780b7009602841078b0116162c5406382c11b3a1b8c6d080a90dd21ea438d8da3016e1a5434c8c9b042a343458346e38396083c58581c516020e1c584420f838a016410786e3146b031c69f8b3a8dc7083c3718713847e08e45a946e3814207140e681af0172012c34b86990e260b043eb8a35026e2bac5a48d7501d22b340c3806f031632cc38f87770dc532ce05b86950d32326c10a8d0d16711f5e0258b5d0eee1c7c10a8011000a32ca107c0a1038a07340d780b700961a5434c84030e260b043eb820f169204dc5ae87770e3e326c10a8d0d17012d7602586d70df633fa3ebc4030e260b0405081c5035e02dc02580c701822b346ba8d9315d62ce409980e3193632d4093420f88061c4c16080a1035e02e405b804b0d2a083c3cc86eb0e3a085410d800d0b2e02a430c8605888e3242107c4030e260b0405081cb0c92083c194815f061e07140d780b9016e012c34a8b5d028622e43eb8da505da18544de8b4d0c061814672cce50435369634c89891b0a23d41378b3896bb02840e58649041e0ca410847138142072c324820f065207140e6804b0d2e35dc59e8b9f018e04dc02d86d50f32050c4d344038472091c5ae42118d2e269a0cacb4318b22d020a1c7130df206bc02586970d3204dc093812d01c214ec0c3818b03b502860e58143063a02841238ba0828707140e58b011616050c1c38d9a8287073458a8d9d03962c2c16081c51602031c0af830f035e02e405b804b0d2e1a5434c8da101521b943da86db02862b240178195146a2b940748187031601fc03e8425051a107c6c28b11160e175c4788b18832b050c564802f039a2c546ce81cb16160b040e28b01018e06bc02580b71b4202a437387b70d721b943da86cf0db6057c18780ab0d2e1a6402d8235042206540c3818b00fa0a341794195838a2c0405c86970d2a009c07080e90846005c5728b110806065403f4143839a2c546ce81cb16160b040e28b01018e06bc02580b71b4202a437287b50d9e35d457280310286016c6d1c23916053686039806f160e367e6c98ac89b3b1a5c34a843f08862c4462c8b0e814307140e580b700961a5c34a8699063a35dc59e80c7026e016c36786d10f6a1edc37286f30dba367405082b505762e1c5bb8d851b260a2c1468ad9004a01f40c581869b3b072c0e28b3d026e031c0e68b9f035e012c34b86951b3a2bd40718129097a2e6462c8b9b00ea10fc0544d9d8396071459e80c7039a2e7c0d780b900961a5c34c8d7501d22b640c3806f031602a421f84431ab22e6a6cdcb87063a2c22676c0e5037201cc1a2831d02d6361c67687029b332ccc1a28b849b2f108c5c64d958dde0f4c3aac73f0ea9364e34a8699054a0a1a68fcd1f015135ee06380c1166e35ec5694d9196ea0d145c34a35826628d25a2c13b168935e632786490d2a35e26c7c34502d5362602580c100fa01746a686de9b0f03940934d81868a09c2664c47d0a761452306c60d0c9e19246644d618d421a5c34c82c905e602ac0688185191203a40d64147828e04fc5724d3785920bca66dc69f0d2a1a6415782ad19770b1c1454ae78d2a1a6439546e38dda1b8c054843f088635645a148a38d2e1a640c286a1191203a40d6807711462b9451ac14316010c3e18787a50c921a6419283270396330a1bcc4cf0acd0c3e1bc8a35164632ec66d830f15ce0de411a8d6099b728d4591830f15ce0de466d814d1975336e51a8cdb164528d61878ae70f4a0de411a86491a6e014c02080d700da053c51a83248f5b1a84324869d0d2a19443d64d379a6e2aa26bfc6f90f321d441e94d7d8e9e0f3a51acb2d0d42192434e86950d32194466382cb16360dec0e78aff165e131c2b38a349a6f34dc5984d738eee1b8a69bc25b06f10c3e1bc833301e21914187869512f11cae0fd82cf05151b1639580170eee1b1266fc2c90459337634d87ab0f7a1eea643c0a90dff1bfc02e4c85803200fc0d681868277))) (q (q (ReplayFast.packedGroup 6 0x2d9c5698035031e01fa43fc31f0e230c6461d42118bae273a050c711014201bc0d780b700962bfc5828b1500e208446ce887f160e2c0c11c8d3f16320b0c6d18ca1019203046cf8b089b47167c58b4d3f814201bc57f8711162a02e434a80b7160a2c0c11c8d9d042201c40d7804b0c3218542cb8d7b19420ad469f4ca19942085a43fc0a10e222c546ce8b05042201bc57f8071035e02e405b804b0d2a0aec43f8b190c3218542cb8da3042e1c7c3bb86ed015235ee0648d3f8c562c2243fc0a1160a0aec3888b151b3a01bc57f86970d2a21fc5888cd78a1e32ce2eb8a5c90ff084405c804b0d2e1a5462c8423161e0e3c2d483cf0ea61ddc38f8243042d1c4605081cf161607245a94211816e1a5434c81ef03ea0a2c58341a5827a1f5a0cac6970d2a110422281948143028403780b7034a15941088b2519ae2c6a2b2c1c9039e2cf2108c711048602dc05081a504221c44324856506520c5c4c980e5035e012c34b869510fe085438f87770df604bc25e8b9918b22e6c28789a690ff02e405b8695056a0b0c6e28b868acb1c4405080b9016e1a5434c8cd706ee0c442b282b5058636cc59d4565809603940d7805919661c7c3bb86fb1b0e04bc5a284bd07d62d02108cb9f19ae2d220d2c711014201bc0d780b70c921a7c34a869906d60b0418e8329042215946488d3f03a235ec6dd8b9101921f5c0998afb13120d140b28b8110fe0a1c0d282ae9b7735ec18e86991b7626226e1c13d1b0d36ee03882c1016e012c34a8699068a05945c0828b050e364c0f7828d15be0854060802f1ae701f46b9871e9af7091c5e04d3f863a0b040d7804b00b207246bd8b451a7e361a6dac28d04e135ee0e480e5035e012c34b855f0a9212bc0978d3f8df21e6438e8cb3048e2d2a648cb2f03922c6a2b2c31d04220dac037853903a232440378d3f096614ec5968565135934fe29c86490ca234fa648c36b00de14e40e882110c921944648816510fe077c4d6853b1a7f267426383eb0999324634c89888e23028403780b9016e1a5c32486950d32194458f8b3719ae07241948b6516de1ad42878b6b18b2108c5b484cd005212f41458b61068a273235ac6970d3208441b689d284db0394038870f02d5028634c826d06220ddc648831d0142264c0378b2501ca01c40e981d1026e031c0d780b900961a5c34a8d3f00ba1b3c3da86b50de6005c094838f095e108c2a48b9b0aa61c4269fc0ab005a00bc01a8ad919fe2e5a388c06f164a01c406381af0096017436786d30f6a1ea435a8711002e076c1c98d3f172d264e05b86950d3207bc0fa89929a7f02ac0c6818f15ea2b640228cff886e023a050c137018e06bc0c58cff03b61c443d486d3014133fe0e9806f0d320c441bb831d164a03940e88137035e012c34b85530a9212bc09486f30f6a1b3c050c6a103a601bc0d4818b0d320c441bb831d164a074429c8137018e012c02e8063006608fc0508d9a8e1f1a5c38187010f521edc37b870f025233b60ed84af0aa61522648c69904da0c441bb831516c909b609b80c700de06bc025826d163e361c37987b50d9e2d3c201c033049e016a136c06f08062c7409b80c700de06bc05c80b700961a5411c81f10fae2d74161877716661c7c13646e1826e031c11f82b50fad100e0258137035e361c37c87990e3a1bcc3da86cf018e02e405b869508061f5c02d82c3000a00cc5af826d8432050e2cb8618814718645ca40a1816e364c5ad8b51039e33b45aa406f817202dc34b86490d2a1a640e581cd038a028467f80a300de0ca46bd8b6516de2cdc6db8dbb16c23614145828d004a00a40c3842303162dac03a838704222d8c0a18d930f322b4c370807c80df02e405b86970d2a2b9c6e1806f04da10fc22384431922186430a85af19f336ac5d5406f80e601bc03a8ad5146b2e245be426d95ce028c67f81c5039606bc025826d16ee2ce406381371a7e02a43748a350f52000c67c4d3f95ce02e405b8695058a0adc5c28aeb91e22dd251accff038a2b9c59c8137018e072c5bb8dc3014606bc05580b700961a5c34c86e50dd21ed43d486db0d9e1bdc02d8127046a03841c3818716ea062c1798aeb051a01f2136ccff027a28d40518cff039606bc025826d000635dc09382bd19e109b651a8dc3014633fc0e581af017202dc058804b0d2e1a5434c826d030e009401380e10846049c37986f90f6a1e6436786eb0ea2016c0548235057a0afc1178b9b1746165c2d78d05173128d60e28059018e34fc0608db5167509b60e2805904da28d40e5826d1b8e062c6e180a302be0c3c0d7804b01521bac57587991b121cf4149826f06e22e1a6e3c2bd05662e1a136cdc3039606bc05c80b700961a541368db515d602a415e82bf1b8b23c45d14aeb814633fc0e281cb035e012c34b86490dd21bac3d487990dee049c0718aeb02860c944d34aeb959a35d45754db582be0c3c0e280b9016e1a540638acd171236d45a1426d8316057c18781c5035e012c0608d89051a09b405486e50f6a1b3c02d82351ac1370e0e281cd03962e7c6e0c3851691028e67f81cd0396028c18a8b9e9b7f02e405b8695087a11045d68bc31b7b16bc30c436f9786175c5da40a3814207140e581af017202dc02586970d2a1a640518d7b16ca2cdc6a48db71b762d846c2828b051a009401481870846) (ReplayFast.packedGroup 6 0x4746d0834500de028457386f51bca06bc0258dd3092602a437387b70e021b943da86cf014602ac05b82f3046a017c001802f006605ac59a8a5315a1064e6e9811d1b420d1403780a115ce1bd46f281af0096124c05486e70f6e1d5c3928701015607240c98db9174e2c545e18bb5072603942eb816b04ea10340c5828d084a01ec0498ade832707246e9811d1b420d1403780a115ce1bd46f281af0096124c05486e70f6e1c041b78049008e36e458a8afb15be03940c9816a86df07246e9811d1b420d1403780a115ce1bd46f281af0096124c05486e70f6e1c9444681ef04ee379c1b7488d8392374c08e8da1068a36e46e9811d1b420d140d7806f01422b9c37a8de50096124c05486e70f6e1c04058888d005603840b5818b19fe1ba43d486f70eae1c946f48bb515be0e546f5488d9ba604746d0806f01422b9c37a8de5035e012c24980a90dd21ea437b83cb0c9e1a5434c8651003a0e3c1d3888d068a379c6f48baf039236f45da4baf868a1a5434c8baf1b7a2c425d7c34500de028457386f5035e012c05486e90f521bdc37387b70eae1c9438080e502d6062c67f8baf159a2d0c6f5c5d704ea01ec2064baf835e012c5d74de9835e012c5e181c9169a2ebc58c4de7868a36e632885390c920f2c26686970d32274c4e6850f097a2c426d0c0a115ce01bc6cfc30f1ace2cca6b1c5d7082133fe0558cfe911b193c1e5811d0ca20e9c00e806f01422b9c37a8de5035e012c6e9849301521bac3cc87750dd21ea437b80ab0d2e1a3434a8699170a2c8454b8b7d097e2ce43718437011e062c1368b810a1e297429f89d30ba6367a136c06f01422b9c59081af009609b2371c0a115ce2ce40378b21035e012c3508ad50352063c3718b8104db2c1c09b8d8706da09b2371c6970a1e223225fc1af03922c1c5c084bd0a1e14fa249c2bd1b7104766f28dd300de028457386f5035e02e405b80b100961a5c34a83fb083e108c2178b89084a04745c28b79058a0eb4054411d871e007401380291bca01bc0508ae70dea06bc05b80b100960af4054811d075a2c9c1a285390796192434c8651099a369c58643ad8dd21ea43a786e50f6a1b3c1c78029009600d402f83cf046a1b8a08ec06f01422b9c37a8de5035e012c15e80a90dd21ea43a786e50f6a1b3c05b80b1023a07245d384bf006a165c02f8235045d047603780a115ce1bd46f281af00960af405486e50f6a1d1c36786db0d4206a46d08b3f159a00d41d6807f00ba124c6b181310239368615e8de500de028457386f5009636845868ac915fe00d46904da180de028457386f51bca06bc02582bd01521ba43d486f70dca1ed43678137169636845934de59ba60f2c0508ae700de06bc025844508861b245998b85007a2f0c5c48ba303922b8c1a28b4d1632063c6f1c13704d9374e6e980a29b571a544784d7f88462df259dc13d02511b1e2b28b9f038e2d22051c0a100de06bc05c80b700961a543638b2301462e1c0e381cf00122cec5848b910c32365c09b80e50b2e2e2c22184bd1afe04a2051c0a10d8e02e405b86970d2a028c6748b950c2a365c5c5843d1b562e32051c0a115ce1b1c5ba806f16460d1405c80b70d2e1a5434c80a3171631645c68d97172a36f62eb89e49b2f1a546de4cf9857a0d14009801502e2102413b40a380de028457386f50d8e2dd415e81af009602a437487a90e9e02e434b86951726028c1e7838f072a365a051c0b9016e1a542cb859d0145335e1c28b3a975f04dc5a5c0e5062a049a363c06f01422b9c37a81af017202dc02586970d2a335c30c86150b2e16bc30d86c7056e2d2c0e48cf901521ba43d4874f175e36545e08b171a0a12f45db83d5071e108a6cac2591a2d2ebe03780a115ce1bd415b81af009602a437387b70e0202e45948bad16f62c3c5d7834501ca09640b88c990a1e0a4c6a08baa99f302e434b86951b2a2eb421f8cf89b2b02e434b8695088610f46d58bb496971b1c15b80b90d2a02dc66b8615014218642d78597071601bc57386f5035e1a5c5a58b4104b2345c21e8dab1685345e0258d168d8f335c05080b9016e1a5430c85af0b2e0e2c0378ae70dea06bc02585650d8e2ce45a08b490566110c58080a9097a3652363c38b0aca335c05080b9016e1a5430c85af0b2e01bc57386f5035e012c0e38b0b1bb22e645cf84bd08861b1c1e9432188820c8266bc04b00de02841c5800915ce37641c18cd6897f02e402586970d2a2ed462c8423175a0e3c1e743218d2e1a540ca84471bc50c6e190831b187512e6072850f0ba605c429f8343097e12e461d4de3888a07246804de198b22ed266bcae70dea1a5c34a8565164a2e8c5bb8b9f1616039466b8ce1835e374405486e90f521d3c34b86951736338462c8311173212f46a34a9981422b9c5bb806f0dea02e402586970d2a00cc0f9801704e60e3c2eb8a989bbf04dc6c346c98d922ec421e8bb89bbb2e245cd4ddb8096018a6eccdc7056e2dda683c6970d2a10fc2218d069baf03243158b3a9bab0e1c5c64dd381721a5405b88f09ba31a5c34a843f08862e6c6e7cc59173137366e682c3058a2d926e6cb7305822e8a6e5cb8915c534066808bb49b930e1c59c4dc58a1e2e326ddc0a91b671b943da86cf00bd368e1f58b7e9b3f0d0c1a084bb096e30ea6cec69716fa143c52c4d3f80e2)) (q (ReplayFast.packedGroup 6 0x2b9c5bb8b7b1b2e124a0b4c1910dc6073c073806f01422b9c37a81af017202dc02586970d2a02a437387b70e021c943698c591b2e09b40b4816b0022039413b8aed163105a6371819104da1ba43d486f70dca1ed438681cf035e1a5c0b4834519da2cf2136c6e90f521bdc0e780a115ce2ddc1368b388da72c3c5bd8b9901ca363a0c8c1650322029c20686d306430c845a646d381422b9c0738565014e05940c5806f0dea02e4055804b031a063c55084411a822c4457c8add026e324c5ac828d006607cc13887270f521b4c02e4aa1831e029c0b181650d2a1a644468c9515c6101c1fe828d138609d45af8ce30e4e1af63d486bc8acb356c2208b84881b039c03780a115ce1bd405c80b700961a5430c8d9716822c3c5bd813703261c9c3d48d0d196d064637181cf01422b9c58681910407124c6da41918dc6073c58681650316039c03780a115ce1bd40d780ab00961a5c34a80a90dca1b9c37487b50f6e1ea436787010e4a1d5c37b8c97032631640c88b4d0aca2d0c67c85d7081a09d4212807b051a024c566419182c605940c581cf01ce01bc0508ae70dea06bc025868d032206340c78203026e04746c3847d154233842ea85d717362a7418d4ce1826e01bc0508ae70dea012c13b800500b92a86188868d15422e8c44687630bb20c6a101c20315c9064e0c58b41031a063c57b8adb1926064c5ab4c9780de028457386f5035e012c05486e90f521bdc59c8b07026e36946c34b0d81ce01bc0508ae70dea06bc05c80b70d2a18646cb8b41161e2dec5cc82bd1a1a320c5ab46e381ce028c03780a115ce1bd40d7804b0d3212fc5d781d11ba600f415f80a90dd21ea437b86e3162a33fc5a446e38dc6028457380e7097e01bc0e88dd3007a0afc0518baf0dea06bc34b86950a1e325c62c8b43161a2c4264bc0e700de028457386f5035e2d045878b0d826e325a371c06f01422b9c37a80a301ce2ebc0d7804b097e07446e9803d057e02a437387b70e4a1a5c34a818b02ca1b8c5868bac8dc705940c5806f01422b9c37a80a301ce2ebc0d7804b097e07446e9803d057e02a437487a90e9e1b9c3db87250d2e1a542878ce118b22d0c588818d031e2be456e8c93051a1b8a670c50f01722d045d58c8f831e35025d7c0b9016e1a5c34a8dab0c0a2eb46df8de0961b2d2462c818d031e2ed457d8adf0bae324c1468274911b1a5c34a8c8e8e8f1a5c34a8b99173e31642878b9a897f356c2878b8081cf01bc0508ae70dea06bc0258dd31bca039c5998b21097e0afc05441618bae2e6a073c697175e058434c89d3175e058407381af00961d1c44681cf0aca378c585488d975e37946e9806f01422b9c37a81af0096074401e888d01520afc6d48a9981ca2c1a446c747175e22340728b0c8e8f2ebc6f28dd302c61d1c0e78da915312ebe0738dd30796028457386970c921a5432881d3038e07243638b771746338458584cd097a2e6c2eb850f145505860b080e71bca374c03780a115ce1bd40d7804b1bd237ac0548de707961a5c3248651099a07445d7803c9bd701bc0508ae70dea06bc02586e50dce1ed43db86cf0e0205b400180e51602052402e4de982c2039c6f28dd300de028457386f5035e012c0b4888d015236a46f3c1cf1b6b2ddc15f8ba29b530284573806f035e02e402586970d2a074401e82bf16722c1c5c084bd0a1e04745be86f908461e641c787510799223607381af0d2e1b9437487b50f521c3437b888d039e1594676cb0b026e33b408e488d8dd21ea437b80e700de06bc025869903a222345868cff826e334e6698d86961b379405080b9016e02c434b8695162a143c5888423075a0e6c5864ce180de028457386f51bca06bc02580e71ba62e8c5bb82bf015202e405b80b10d2e1a5421183ad07362e5a0b0c0e71ba60f2c03780a115ce1bd402586970c921a54328816502c233fc0e981c703921b1c58584cd16ee2e8c25e82bf1456175c6704cff8e8e073c6e98747007a0f2c0508ae70d2e192432884cd15322ebe15f8b3b960e2e0425e8a2e953302840738de500de2b9c37a81af009602a437286e90f6a1ea436786f7111a100c08e84bd16b6294e1278c828807012c0a48403160522360d7804b0d8e2c0425e8b3a8e8f062c0738de51ba601bc0508ae70dea06bc0258b7717462cf415f818d031e02a457a8ad90dce324c3db8b55051a1ae43928a988dc701bc0508ae70dea09c413a81f316be2d6c2eb8da8897f37946e980a100de02e405b80b10d2e1a546d08423075a0e6c5934411884a107a205c13300b90ebe099812884072c1c5648b031926064e0f98db4823b012c09b812881cf01bc0508ae70dea37940d7804b1ba6124c05486eb0f321dd437487a90dee1b9c3db87570e021a5c3468699023a36840c98b85152e2df41ca84bf16721b8c101826d1702143c20889d302da14fc2e983430682039c1b7c4bb1875080e1ca86e70f6e1d5c35c86e50f6a1d1c3678de500de028457386f50156012c0c5818d15e22d44022803319fe023c5bc842508160ebc02f81630406005a0c9cdd3023a368403780a115ce1bd46f281af0096124c05486e70f6e1c941a2836f04e20a340c9436f9ba601bc0508ae70dea37940d7804b092602a437287b50d9e0f2c05b80b103de00141b7823500bd0dbe32786490b6208ba0c9c1931ba6) (ReplayFast.packedGroup 6 0x39e22183cb0a1e01c402586970d2a113c0518b7d167209b420f80c7005e109469082b1056e2baa051c44f0c9e192434a8ae705a635b2050cb5900df02a411c80331b65017634a80b7017201bc02e80c9018202845918acb171223c46d040a180ba030406480a1017202dc34b86950d32028c0e381c901ce35040b78193064212e45cf8bb517860d1410844b982de1a5c34c89d3064202dc05c80a100ba0324073819302de03046a080a30392071c34b86490d2a19441a28b0b17462e6c2eb84b9098e34ec5ce44b98146071c0738321068a0fac5cc43218142039c0b780a303922b9c34b8b7b160e2e041908a2f0966368a190c0a101ce2b9c05181c916f61924328831b87d6131a0c9c6950c2a365c3158b8a82df017406080b901ce350405181c9038e028457386490d3219443a384bf06360d140b78bb50326131c5d984b31399064e07380b900ba03046a0816f07d62eaa0b7c0e70146072405b80b90142017406480c102de0c8457384bf038e1d1c32485d7103105be34a816f0c29039e05181c9038e017406080a115ce1a5c34c819301ce12e464981608a7b2f0c25e8b1882c3194432483cb099a1a5c34a8b9f16162e8c56c84bd1712058451544b98ca219241e584cd0d2e2cea073c6510146072432483cb099a071c02e80c101422b9c136831b07260d1429e80e7097114f629e86c597122b7a29ec6991b4d12e66dc8bb481cf0284573805d0182028c0e4826d038e0e4c1a2831b01ca064c04d806f0dea0e542878bc30bae039c5ad4393973e2b642878ddc86371b8c5c48ac884db2e0456a850f1469064e32880a3039219241e584cd038e017406480a115ce02e405b86970d2a1a6430a8d7b032618ac6c88b91097a27220c9c05d019202e434a80b70c2a028c0e480c102df18ac56b8b91171237120b4c62b16e9028e02e80c1018e028457380590d2e1a5459c8acd17122d0c0518b4d0bae05bc5a0816906d61b1c580850f027a20cc1f5815a82d3017406380c1159a2e245a180a115ce2ce40518b4d0bae1a5c34a8699167a05a41a28393139e2cfc2008437138505be02e80c701822b345c48b4301422b9c59c80a3169a175c34b86490d2a19441e5839502d20dac0e786c7160213342878cbc82d3017406380c1159a2e245a180a115ce2ce40518b4d0bae026c03786f5167a0d1458080e5166a039e025803303e61b1413b40a380ba031c05c80b70d2a375c30a405d814201bc05c80b70d2e1a54073805d165231646cb8da080bb039c051806f01422b9c37a81af017202dc025816900ba071c0e48aa1175e02a437386eb0f6e1e6438087250eae1dd41368d97032605b40b78a9883271a5434b826d18b20c6c0c9853d01ca05c41a2840399662e6a0c9cb1903262e8a18dc6970d1a1a5454b8b771ab62c1c5c08b8501ca05c452e835d097109b65878b7b1732064e072818d868a05c202ec16901ce01bc0508ae70dea06bc05c80b700961a5c34a8699031a073c550831b00ba1b4c62c819302de1c043db86e70dde02a20b7c16d02de03941a28b0a832702dc05c80a101ce073c550806f15ce1bd40d7804b0aca09b4054405d863606340e7816901ce02e434b86950d32100c02e819318b21bbe6498d8a83272d0464786c880bb100c18d80b701720284073818d039e2a840b4806f15ce1bd40d780ab00961a5c34a80a90dca1b9c3da87b70d9e1c0439287570dde064c62c853d01ca05c41a28b3d173604dc02e8d628a7b2c2c588840d99f2358a0c9cb99068a064a201c31b016e02e405080e7031a073c5508ae70aca325a18dc0b701720284073818d039e2a845738d9716f61b4c5cc8345081906360508ae7031a374c05b80b901ce2a8401e82bf16722c1c09b81af00961a645a88033049e016c36787b50de6334a0c6cdd30142028c0738baf02d201bc57386f5035e012c054818d007a1a5434b853d18b20c6c03780a115ce1bd40d7804b01521b9c3db87570dca1ed4367816908062c045a1813d196e358a201c6950d2e316403780a115ce1bd40d7804b01521b9c3db87570dca1ed43678169080604dc65b8d6314a62d6265bc04b00bb001c02e453d81ce01bc0508ae70dea06bc5a08b0f14a62d5a18dc06f01422b9c37a81af16722c1c5298b50831b1bac3cc87750dce1edc3ab87250e021bd40d786970d2a06340b7816d00260c6c1a28b99174631646b18b9a86371bac3cc877516f62ce45c0853d0aaa368a0c6c1af01561a5c34a818b06361bbc64a8b99167a31640c6818f17362bd456c85d7008a103c212808e992b1a5c34c8c93868a274a377cb4d174632541a2828d02e20044138431b96722e040eb853c83231bbc054416981ce028c03780a115ce1bd40d780b9016e012c34b869502d2071c0e48747154212fc5d7834501521b9c37587b70f321c0439e8dd30322316419086e3063603940b5431b868a1a345768bb5153a143462283710baa0d8c18d4aed868a1c3e34a86991b791b8e58a850f16210c865e1850f1119064657384bf068a2c3c18a837082d3039c05081af017202dc34b86950dc6073c0c88aa102d22bb43698c591b2e362c1a28b0d0e1e0c82586cb1908822c42387c04b1bc51b4e0e780e700de028457386f5035e012c5a08b0f0da6039409b870e95db2b9c5bd8d970ac92a8655082bd057e2e646cb8ba29543)))) (q (q (ReplayFast.packedGroup 6 0x1a5434b80a118b201fc30281bd00e2012c5c28b6116ee0b0c13687db0d7e090a136c07f170a2d84161808316ee0b2c2d042438e360b0c02e869906fe0c441218d568107028403f8605037a01c402586970d2a0c8405d82b1083e108c212839b01062b9c1648b7916ea00d4064826d015201dc37287b50db60a6c040408381421a5c34a83210176108c01482b10d320dbc163828901060eb65c48a5281070a3403f86490d2a1a5c0508c590c9e16ec211839b083e143430281bd00e2012c34c865101521b943da86cf075a2e2404189e513be180c4f3846913ae14ec26689cc810701c402580a90dca1ed436d86950d2e107c212868d02ca0d0c1a080831ab22b4c5488ad70b5208fc0fc43ad80962dcc5ca8ba9047e360a1b7c07f170a0dbc060826c8643028403f8605037a01c402586970d2a1f6c190805515ce12fc24980a9083611245bc83ad08451f6e02e86950d3202fc060826d0516008467b432180fe0dac6e686950d2e028430281bd00e2012c34c80a90dca1ed436d832106de10c61458029084311242114399805e02021b7c07f0c0a01c40de836b1b9a012c05486e90f521d3c32486950d2e028462c864f0b7614343468699097e2a5c5b085a913be0d0c1a0804b0da60f4c1cc836e864301c434b86950d322e14143828b051a00a42108b5f084a10c4019808115c50286287807f0c0a06f403880a106422df45158b9b05aa0b2c3ed8b3a9457143c0508a2b05922e9a515c50f06422df41a2887f96d60c4c1b586490d320c8c4c4432181420ac403f850f0c0a06f4038804b05a22b9c1638b9b16d62e3406480a90dd61e6439e83210bab0c4c1b8432180fe181403881bd01420ac4025850f058e2e340648ae716d608fc5dc82d117362a74286868d06860d040fc831f8b3e2eda0fcc0a90dd21ea438d8ca1043607e418f8c3a814301fc2878bb90a1a18140de807100ba012c34c80a116fa0afc550832117360dfc18887db01521b9c37486eb0f6e1ea43cc87250dee1c6c39e887f0ba91f6e06380c914562d0a190cb7d0d320d143ed80bd01be0c82550c07f0a1e2ee40508b7d057e18140de80710096193c32486950d32112c55080a9018e03245a18b8d198e2e6c1a289e5167e112c5d586990c1a2edc2ce89de954301fc2878bb901422df415f81bd00ba012c34c86e90f521bdc38d8b5b17360dfc1888aa116d621fe43f800896b71bb43bb879b17720afc302834516b52e9e1c18b8c96b7112c5d58bb916b6186c304859d176d2d6e34a869913ca193c3248b3f93ce180c2d889de814301fc2878bb90c0a06f403880a1019203045c68d9315b92cee5b58b8d166b08fc66a4aeb8b4e169461d487f998e1b8c6ef8b428bab0afc02e869916d617545cd837f06222a822eacb6b03ea0afc54e81bd00e21a341a2827104ee0dc41b085d510fd02860258ae716d60b0c0504aa18096090c64d459b86262daa03fc07100ba012c34b869500fe166c550845501ce108c5c0839b174e00d45c48adf018205bc15882cd05ae2e445b7829303ea08fc138805f1a9a1c9a0b7c4550d2e1a54211802302de1852550c59b00fe01c40258bb515420ac416682d705b20b4c5c88b6f173e2e0406481f5047e06ec5758bad166a101c6224b35809602a437287b507ca1b3c6c18ba695d710f465085a317812a86227859b176a01fc038805d0d2a18543158b9102ce2f045c08c9d0566096406486950c32165c02589c9175a365c5b781f51a16328438d84070f521c9c13b49c9819210f46ca46d380960f3a037c04b15ce2dbc160806f16b5166e03881bd0da60ac416682d705b2166c3a38b8716ca28d45d0459b8da60b4c16b82cd056202ec286850f037a01fc03886970d2a166c62c841f1712108c1c785a114a6119402586950c1e165c54c8b69171608fc4e44a998096110c35f872294a703240608ad68e47012c6be45a18a1e06f4038804b04da2dd46ad8b61018200bc221823f1b75166e16982d7059a0ac4025868d153a2df45c68b6b019207d411f8bb7146a2eac1f28ba5006a017c36787b50e321c8c685821504e216842cd8319052230ea51ac0c90886168c6ca49c983ea1a5434c860f0b2e085c38d87a913ce1c9c17082708da7143c02e86950d32272422786150da620ce34b8695106528ae6638b8c9393143c02e86970d2a113c30a86ef1067108c011816e8ddf017422786950c2a18ac19080bd00aa015c6b741678d2a1a64145802102cd0c865c680dd04230e1c5a1416f8d2e1a54190841e82cf1a7c34a8699050e05bc05e407f80fe059c05982d904222e7a0b3c05d0d32059c1bd8b9e82cf1a5434c834504222e04010828a80ff05940b38071009601fc37782b1059a0b64169839316ee37445c380c1005e0a4c68f807c8ddf113c02e86970d2a1854377841f084611b440cc02301791bbe03f850f00ba1a64369c37b173501fe28786970d2a1a641a2807f0042008c05980b5051635fa108c05d0d3e1a5434c834517020b4c143844f042112e60fa8243194e02a2190c46d017901fe287805d0d3e1a5434c834500fe12fc169828701ce2eac22582118c2a02f4315816f81a60aba073c6990d2a0b4c14580290d2e1154211407f868a143c0b2816700e2017402586970d2a0f2c22180e701ba113c0518b7d04da107c060802f017a109403f82b11a3d) (q (ReplayFast.packedGroup 6 0x1b3c02581ef042a0c7414d8b028b43012c6cd8b8f161204fc096420b97161a5c1c385631681059e02e86950d320a1c145828d03de082c22b816684171ba43d4871b0dca1ed438a82c500961a3454d8b8b16ae08fc019820b042e085417d835f15d5058e16280710376012c05486e90f521c6c1e5816316d634cc5c6823f04360c74588416380e2012c05481630b422d8a362c551095e0f322d0c6e50f6a1b3c0258b4f0066092c02f4163872a012c05486e90f521d3c02e86970b410286038804b0152002402e86950d320b1c1c9828705160a3401081ef01421afc0b18baa8d7f115c2d3c0df0179058e37387b70d721b943da86db00e2012c5ab8adb0066058a050c071009602a437387b70d721b943da86db0b4e00cc2ea8b6b15a60e5405045d5809616a411c8ca08b4f1b9c3db86b90dca1ed436d807100962d645688395005e0286050807c8b4b0b1403881bb009602a437487a90e9e017434b8b7d16c216945bd845706de2c1a2d2c05d00961a5c1ca85a18b520f54257844d0aa11046004808306d619245c28bb915ce104420384bf86521d8a208cb8515ce0dac6e681bb00e2012c0b480a886df1544072831d095e351a0b4c6e90f521c6c5c28ae716e60dac6e6804b16be08e40f88215063a2c62041c1bb00e2012c34a845b01062b9c16b8d970c2a2dec25f836f0e9e1ea437480a9056e05a2041c69700ba116c2a881bb010612e420884bf098210045b08b7f16ea2c1c09f823f0a1b0c743eb44bf8426028c5bd4213879610f410944b9856e0b045b1441180ba020c34b845b0aa212bc0dd807108022d840378b0688030b4c0b3436f8d2e017422d8551095e012c49383cb0427028c5be408388b601fe34a82cd11e101be072831d1a8d002634b869500fe020c1098c59175a01bc2088321173e00240d88b49198e3422004cbc3057e1114038805d00961a6405486e90f521bdc1b78b6f05aa00241bf8cc706222d246ef8b1486df0afc2228071009607d41b785a908023282190c41100e206ec190441181821b12190cbc3057e1a5434b8c59175a111402580a90dca1ed436d832117222e2422482db15bd0c8634a869718b22f0c5d68445057e012c05486e90f521c6c2088bc3057e2eb40258b6f03ea16a410e831d162901be03f808317861a5434b821318b22eb42228071170212e41908b9f037601ba25cc0831702084c06487db058e2e42200c23f1721084e03f80831786017432786490d2a1a645da8213017e031c06480c116922e4456f8cc7173e0e4c5c085d7068a1f6420082c9017a112c5d685b1178210c62ce89dc88032f0c5b784010b3e2f02200c64f0c921a5434c85b313b90e662d489dc87270b1c6c9421380fe020c5e18bb5088201c40af805d00961a641098b9f06422e0415f839316de0b54004837f198e0c445a481491972340c371439380fe020c5e1832117020afc684836f80e2017402586990596331c1bf8b49062206c425c432180ba1a6466c421380fe020c5e1821315ce2bb45c0421380fe020c5e1844100e206ec02582c501521b9c3db872516de084c5c085d7068a07d413b421381062dbc03f8bc3088201c40dd804b058a02a42888213172208fc190861d17810c8616280a90dd21ea438d8a9f0d1a1a5434c8c9907020a3414481ef194208542d385a50e21084e37387b70d721b943da86db010601c402586950d320b1c6c9828705162b7c14681ef005e058e1cc807d080202860b18016810701fc02e80a10106084c1b7832101820e4c16a824300110c86041807f0142084c1b7826d057e18140de807100961a5c34a80a90dca1ed436d843100122e1c190839285b70a4c16d44318142084c208c05d075b0b24121436f837a01c41a2841105920eb434b8695082202ec211838f05920af41348c590c0a012c34f869901520dbc37486ed0f521ddc3a7879b17120aac47c84310c121b4c1708b8a88631a6434f869513ca1a74301862d13cd104602a86950d2e0174224841f06e3119c05e436f87062e52190c29308920b6e2088398853700cc02f42138106028403f829b04260b6c060839305960eb216dc07f0142020c14d821304da1a5c34a80bb08460e6c1c782b118b218140de8071009602a437286e90f6a1ea4367874f05b60b2c1b78a990b522d8c5b3803504aa017a16dc07f04da012c3a38cf516c9084e34b869501760ac43248c590c9e16ec1348605037a01c4025869906d60d1416d8213015203046a08dcb13be16a469842138562192432785bb037a1a5434c86eb0f321cf4190837113be279430189e705d222ec1098d2a86431bac3cc873d0baa2dca14dc0a100ba0a6c12183ac8537020c03f829b04da0afc34a86970142316430281bd00e2017402580a90dca1ba43da87a90db60c841b78b890836112420f8423084a008c1c780bd0e4603742d48d3f166d0dbe5cc8b69166a2e2a190c0a100ba090e34b869504850a6e03f86490d2a1a5c0508c590c9e16ec04181bd00e2017434c83450536277c4f2860313ce1124419429b853603046e5429b96e60af4302804b01521bac3cc873d0ba9090e22480df1032108a041c05d0d32020c1218ae719862dda121c07f010609b430281bd00e2090c14d82b105a20b1c3a38b65170e16a4064823f1a2d0a6e12180a10d2e1a5434c843084db00f45d142438106) (ReplayFast.packedGroup 6 0x113c10180a90dce1edc3ab834106872ddc136824315262e6a1a0c071009605a605480090d2e1a6464986eb0f321dd40ed82c915ce002402e86970d1a1a5434c8169152e14fc12189d314ba12ec25b8b7d06860d042e98c3a831b154443f854c82cf1ba43d4874f0dce1edc3ab870103b62b9c004807100ba012c34b83210aa212bc1d683cd02ce004c0c64321801201c45e18b8106422ed4549c3951ac52a4634b869913a5059e37487a90e9e2b9c0b38b7c837b06ec0de8b9e9457002464a49e78d320b2c4f0c05d06f5076e02e8cc503b523c667280a888230aec64d41db80121a5c34a89dd03b610ec03f8d8b0822373a0edc9dd00e20174025869711e22e7c39e844d036201fc2a88dcd095e02a437487a916161bdc0ed48f193ba037c004805d0d2e1a540de89e100fe09b42088b9900ae31645cd80bd058e23c2208c26d08222d924f0c9dd16ca01c402584490896113c5cd8b991b9a09b41ca85a91a2907e634b843b00ba153434a81f90d91277600485118c920ca435a446b8d2e01742a884af009611ac28849d781be249a4e1cb731a522962208c6970c9e19241e58410924f0b1c05e48f9809602a437287b50d9e017c0028ca085df1a5434c828705de02f2478ccb316ed20ce023808e90332d9409d826c8e272d841c98ad28dc3168c5e2446b87960f341e9838f072a12fc6998bb8882316ec09dc5a914b1028656c839316ed002602e8009014204ec05f80c701921cf423582cb089a07da09dc05d0d3204ec661871302762b9c370841101421a5c34a8b99170e31642348dd91b162062389c13b00ba1044386c0df0d7504ee656813a83b7039408e413b8276180437080a10d2e1a545cc883318b2362a09dc0a104da1f6400480a108221a5c02e85510a9a01fc3708553095e01c402c869516ca2e645c387130e7a316420085631ad204ec0d88b9b16162ddc40c840701ca07d408e86f30df21ed43cc870d0e52076c0b2827690ff13ac26448339b9a206637080090d2e01742088551095e0284038804b173213045858b9d01ca06e409f87db8152339c09447d980ba1a64563473d8d2e1c42391c3cb1add1c5632786490d2a0ac46b647138abe2e72388c56316791b861e5800900ba104437046ed82be34f2370c6970a9a154432486511ab91b4e1658242897f1a5c34a842283ef323405e40a18012017434b86490d2a1a641b580a1017e031c06480c108d60e041a284bf089a1aec6a0856316862d0459b805703ee0ca45808b4d0d8b0c742d2c5d7130912fe00480a1018e03042d280c908d60e041a280bf00ba104435d8b89097d1aee02a82c90179169634b8563159912fe1e586970c9e192434a869902c616ec2b18b43169a2cdc2eb839888d71a5c35d43818d2e158c59c839315990a6e5c2839315c5058e32786490d2a0e02050c163014109d616b816e82c71a5c34a829b0011028605083450012017434b8163032609d45d5805710fe158c5a18387171a0b2435f446985ae365a1fec31d131109d600480a102c6064c34b805d087615341a282bd037601c434a869908820ff420389c30fb212fc2d285110df211a4235879913c202f439482c904ea0b845ca45a585ae169225fc36b0c9212fa2d2c69508d218520fbc64f0c921a5416686190d7e16da0c9c697079610f436485630dde2d0c1668dd482c7028415e81bb001201c402e804b0d2e02a437487a90dee058c0c98aed1756115c588855101ca12bc2608129027e2eca0c9c16301420af403881bb009602a437487a90dee0dac00483970a2207dc34a82d70c2a18640c98d711b5d144634b805d072e1544257804b17622c6426080e5025204fc5de419385920b740c941f78d2e002402e83970a9a154425780a1057a01c40dd804b01521ba43d486f70d2a07dc0fa806f163214442b285a188de183a2b2c04b0b2e1c4c6504511859a1442037c1bb00e201ba288c39700ba36ac5d880570d7d0e5e22b845b1761058e05082bd00e206ec02580a90dd21ea43a786e70f6e0d14004853900ba1a5c346816315da2a742088551095e0f34392870100e2004c00a839702d609c41b48c3c8823113400441638822058c5dc82d70ddd104620880a1057a01c40dd804b01521ba43d4871b02c62dac5c6823f0626326a208c4110592058c3778bb888230f2c004864f0c921a540b18bb908b60e061668d6c82c7028415e80710376012c05486e90f521d3c37387b70e4a1c040048cf902c5028600480a106df1a5c34a829b88a60174105c54d03f3118c20f40a18376002402e86970106104405084450d9211042b2805715ce2c342b18d4b063a2d0c3708b8d058e1afa050c411058a06ec004807100ba012c34b80a90dd21ea43a786f701422b9c5be816716f6115c583855101ca12bc2608129027e2dfa0b3c39502c7113402e804b0d2e1b12050c411058a01c40dd804b01521ba43d486f70012017434b85a50142058c0fb81671756115c1b78b1082cf00240dd82c500e2012c05486e90f521bdc0fb851102cd07de02e804b0d2e2da422b8b050aa2039425784c1025204fc5b64167858a012c05486e90f521c6c37b86e50f6a1cc41b5805d0d2e192434686950d32059c05d8551095e082c26083290b4208fc14d8289051a0b8c1c087630c06328410d81f7063a2a4c0fc429b8dd21ea438d86e50f6a))) (q (q (ReplayFast.packedGroup 6 0xc740548ce71aa5103e5888af900e600c40998c86881b0c9466f4403837e2c6458883ff8bae2c1a1d6c31d1aa10e0614d8b1086ff2d346658ae286df2e142d48b6086872d84583829b863a26da105c4bd075d07e63248325046507de1608b6083b7168c59841939982062400f80e9017a034406d81ac82df1b0c367407f889e01fa09dc00900ba1a5c34a8699164a04ec5bb41678012017434b86950d322cac5be813b99e60622041c1bf03862c52004c05d010602fc09d80091a120b6422781f6801304ec04180c1018e027404c80bf001201c402e804b0d320b2c66386d306fe2d0c56683110726323405e8b390896113c5a0803d15261d643d486f71b862c0209dc083019200240b381db02ce0174004813b0d2e193c324869502de01541648243032609b42d38b9b08960d0c2eb8ba10b62167452b41939456059a0b7c1670012020c060813b0d2e1a544ee8ad904da2e2420141678012020c064813b0d2e059c5ca8b7515ce2d8c0b78cfd14b105be04180c902ce04ec5ba8ae70ba5059e02e80090106030409d80c70c9e192414d83810142277402a8ae705922e0412185a708960eb45c185b10b3a367209dc44f00fe020c06484ba8107059c0418d090fb2020a051cb8d087e2e42041c0090d2e1a640418c93014604ec30286970d2a362c5cf8c5903f104ee04180a30876017409d805508d20b5c0b78193173210f45cd41938d2a10ec30a805d02de002434b8699068a1bbc4e783ff017a11b44e0413b9536028c052843b00ba012c02c8697032627746e88b65173e2e6411f85510e7a158c26084af16162d14072811d0de61ed4367805b006a04ea0c9ca9b0106028c21d805d0d2e1a5421e844303262e7c1058b9a8327028c221843d02ce00241a2840d06de064a206c2690d2e1a7c34c8bb517120aac56f829311ed020e05181670d2e1a54041860502da0b6c2228441081a158c0fc819518b20e1c5cd440d8d2e1a5468042db8d2e09b4109cbc30ac605c61c38b4c82db33a45ca40838146059c02e816d16ee05c46ad83fb087e020c5c041718886084c1b78b8082db10ec20040a382ce028c68487d9014710340b3800900e2012c34b86950362028c5738dd901521b9c3db87010e4a1d5c0b8853f05b632541368b9918b22e6c2eb8d63081e004c00a842502da09cc0c5828d05262b64069809285b714fc0b881b100e2012c206816701462b9c6ec80a90dce1edc3ab86e50f6a1b6c00486970d2a1bb41368a9317362e2422482db15b11bb6515853f881a028c573838316ed05c60d88071009610340b380a315ce376405486e70f6e1c94380869505ae14fc0b8844f0c3211a42cb8b991b2a2e820b8c2d700aa0024038805d0d2a0d140b8801104e20a4c227816f0c3202f4377859701a62b8423489c915b514fe16b8ae70d2a113c30c84690b2e2dec6ca8b8282770f945cb40a3827606c4038804b0146373405486e50f6a1b3c206853f0e29174e32786490b6514fe051816700121a7434f853f0dda2dca29fc1b101463734206823f00e2012c05486e50f6a1b3c54b413b836201c402580a31b9a02a437487a90e36103409d853f068a2d94136823f0b52342a29fc009152111ae069808c82771924051864f079616ec004869702762062190c289051a326209dc0090146192432783cb0b761a5c4e180a30362373419086490c9e0f2c2dd80090d2e04ec038804b01521ba43d486f70e9e10342358bc3146a2f12190c0a30c92193c1e585bb036201c40258dcd01521b9c3db8757081a1a5434c80bb089a112419085d305150c865c283210b523672051c1b1081a059c038804b014614fc6e380a90dca1ed43678a2b0e2b2e645b2823f07ca360c5cb453f889e059c02e853f08022dda29fc1b1089e10340b382b70ee906c60dd81b10e7a06f2051c0a302ce371c206800900e2012c05486e70f6e1c04392853f16ca0d140b8801104e20a3c5a7453f8dd21ea438d804b047e326c68583110b461ad45d040a38796103422780a30e2a2ddc0dd853e8ba707bc4f0440d82ce103468487d9081b059c004807100962e1c0dd8a9b172a0b1405486e70f6e1c0439287570ba62a6454e8ae7081a2dd254ecb9500121a7434f86ed8c5a1a5c34a8a5d0c9e192452f86030b6629622e9c167170e06ec54d80090dda2b9c2e94a9b82ce12ee227800900ba1a5c34c84010975174e2e98b7495331a5c34a8cd0952f017c00289e180e2012c05486e90f521c6c004823f042a0c4435a47758a7e017420046ed8796192432785bb0d2e2d8c09d8b948ba701c402581671b8e02a437387b70e0209a40048d9102e20394584453f80e2012c05486e90f521c6c37387b70e021b943da86cf00122d845bb823f00be000c002817106da085225dcd9113a512de5c884bd1611076e64a8b8682cf01740ed80550592059c21d85a682cf059c3768cc71ae206f20b3c1db0592017434c837b02ce076c1648ae700aa002402e85a7075b05a464a834388962e621a0c44f08962ec20b4c44b16f5059e0ed82c902ce1a644f0416783b60b24573800900e20174025834100fe080c05486e70f6e1d5c1a1816700e2012c0ed8ae7068201fc10181688683076c573807100960d04227820301520eb42268b9e875b1b9c3db8757089e076c573844d06410d060ed82c915ce0024038805d0096) (ReplayFast.packedGroup 6 0x12f43ee414b847e0f2c324864f0b76012c29f85a919520db44784147971a366c58484b700ea351a051c6950d3202ec1458166813f0f2c36480090d2e2ccc5958b1f029616a403a8009164608fc064804b062623c2031c00900ba1a5c34c844f00c6027c02a82d708d22ca46608189017a03a4285409f80c6113c09d805d0d2e1a640b48cc10312062c00f80e90baa0b4c051809f037e06d4041840b16122b945838b010aa213040188ccb16262b240a382931b11028e09d844f00c605a402e8cc1063e1a5c34c8189003e03a42ea82d301c212e402580a30aa212bc18c8b61160a2bbc5b58073026604a437c87990dd60c6c0544319889e1a5c02e80a30a9a1a542d0844f0d2e01740518551095e04ec031816919820c7c34c8189003e03a42ea82d301c212e40258597063208fc2008d0b00e607d438f85650eee1bec18d8b11063a04ba18dc6490652002418784070d690c6609d8d9b16122bcc5c98133048e1f5a051c13b089e018c0b4805d19820c7c34b86990312007c07485d505a612e402580a316c62d846db8b0515de2dbc03981331a9202a45b886e504b232fa051c13b089e018c0b4805d19820c7c34b86990312007c07485d505a6038401384b9014608fc20085d906360c6458885a715f1176658785a715ed0c6e324865106360f8a18cc1f500e6012c2cb85651a1610fc38f8b1515f61ddc18e813316b9028e09d8b8d1716366c58480a300ea351c18c84af07c5175602e80bd0a171a842ea440195e2169c583431996ea028c0fa856482d312e4004805d0d2e2c8c5958b29163e032411f81690aa2130457f8b2d037e0c7409f87d682d3002402e8401164207d418785d900ea2c8c11f80c9152a012c34b868d0d2a1a640418b2f1a0e328405485650dd2183c3d4861b0e36326464d829104de19b418c89d30a1630ea031c44f00ba1a8434b869900c633040c4801f01d205a416b80bd0bab037406981ac82d3113c1e58063081604ec18f86970d3201740c480e909721c8c1698169171a174e5b58b1115f208fc2d3c31d02661f5a205c05d0d2e192432881bf036a020c58085510a9a1584264431f80ba031c0648ceb14a505a61ca843d00ea12e434b869900ba062407480e1009602a437286e70dd21ed43db87a90d9e1ae437b871b02d20c7c1a0cb0515de35141d7431f8d2e1a6402e818901d2038402581f5002e00c45798ae5047e0c7464d41698d2e1a6402e818901d22dd45788b0702d22d82031c44f0276002434b869516462cac15b807500c60b5c30c8597166227240a5c1b50106158c58d4063872a10f409d80091646032402e8697163e08fc18f85510a9a018c2758b2c80c71a5c02e8551095e002402583cd0e961ed4367856300c6052c58d431f80122c7c03a82b701062cbc51a8b3085cf08d4188822c8487371c6ec8b74847300c42054169826634d209dc009061e017434b86950d3201fc0b48b2504da0624013813b0bae064e2108b9a827705a409d82c716ed05a603f805d02d208e457382c90326090a11cc1690012017434b86950d320d0411c8c5908462ca4013818884730d0403f8dcd02d20024187805d00961a5c3248699047206240c9832901c203a416382e70aa212bc17785a70bae2dac5888af903ea0c74099812b0df21e6438e831f0439169e5be8b07037e0dfa177c04b16322e145b981bf063a12ec37c87990e3a326c1238bc485cf0b1c34b869900ba062407480e100120c3c025808305de0dfc6ad8b6b16222be40fa831d02662624093826f0df223d43cc82e70e3a26f4301821c86ff1a5c34c805d031203a40708009061e012c03a84410bae2d845788b0702660c7409386f90f321bac05480c701822ce46658ad485df020c34b869900ba062407480e100962e145e184bb00e6181437c87990dd60dfc054423980120c3c02e804b0d2a1a645948b33163e2cac0fc805700ea11041c982c7050e0bbc35f8b1d159602f404181f1047203041758ca10c06235a1a0c1690d2e01741a085510a9a0f2c324865110fd0d06324807f0c9e0f2c2dd8dcd02d2002402e804b0d2e1a54041834107f6108c013838f19122ccc6968445079e1fa43a787a90dd202a40608b8915950d06324807f0c9e0f2c2dd8dcd02d20024187805d0ca21b241a0819306521334163834300e614fc2eb8d33176a169c588453f8d2e1a6402e818901c2020c58c853d16e60c746a3837f818e03041bf43418c92193c1e585bb001201745998b1f03f2037c2d482c70fce02f20c9c6a10d2e1a640c941f98012367a0b4c009061e017405d853f15ce07e40b4834083f302ec05a807f15ce090c34b869900ba062401281f90c9e19241e585b084870024187805d1666090c6b3453f8012113405d830f00ba1a5c34a86990a7e0d042e98189004a0a2c0b4c1690bae090c2258baa8ba7112c594453f81760174121853e8b4f12f4522453f8012020c03f8dcd01760c3c02e86970c921a5434c853f03120ca401280e101d20a2c0b380c701820d0c1bf85d71686332c56e43438c92193c1e585bb06de0d0a29fc43b0176002418786950d322ccc58f8b2b1ace01d41c9828b163a2b2c0f780c10ba9059e21d8009061e012c0b3807301521ba43d486f70976175c5b58b11075a2be225dc04b16322bf41d68b7282cf10ec05d804b00b2059c5b08b0700ea)) (q (ReplayFast.packedGroup 6 0x2e40b1806e828f0ca41c0413b863a05a41a28b0681cf1a5434c80e7068a1692041c00915620d1409d402d8d2a1a6401682c7051600840b6808300fe2ccc58f8b250c9e19242dd8b290b520ca414d8afe81071a640168695058e0a2c010816d005a09a40a380a116aa00e45b2804f00fe362c1368b9b00e2373434c8695058e0a2c0f78b99072a16a458580e50372005c35c87b70dce1d340548d050186020a0a3c699005a1a54163828b0042051c0b6c0df02cf112c05e41478d3200b434a82c7051600840998649065201fc32785bb028e2dac5888bb91a660a6a0a3c07f0c920ca4037c14700de1ad20a3c6490c9e16ec34b814716e62da45b78b710a1e16744d041478ca219242668697028e26844cb8d2f0a7a2ec20a3c50f178634bc4db413381be023622680bc81031af436f405d9a3e0202016c02d0362059c592402d80ba1bd4324832900fe367c0998147005a2e6c5b2826d1616175c18b808c82d700241f68ab4811b03940fa804f07961a5c34a89a30e8e115c2a884af025e1be43cc871d043a167c5d0402d8c920ca434c8345005a2dac1fe8b10805b1924194805d07960d1409d80d7005a01e6189816c80df143c371831d16dd00b61a286970d2a1a643e88981130a101c287814b0bae10240728b7317860e5c0fa8551095e01bc09786f90dee1e643d486c10e521c0c00b827102d600b403c828d031602345714147826601fc32483290c9e1a542dd814717362d945cc826d161616a42eb89b2828f192403f864f0b7604cc6cf83290d320d140a38b6b16222ee4699831d1305051e099807f1b3e19241948345028e192432785bb02d205b618a8b0482d31a5434c831d161e2c640a58398828f192432785bb0d2a1a644c289830bae2dcc3708bb08277002434a8699155e2a9c3628ac0826701fc324832900122ac45bb8b61160e0c741f680e78c9e19245bd85bb06de26da070c4590179027e06b80bc80c7143c288405d80ba0af415d8b6480bb07dc5bb40319af21842004c0310012342434c805d158e0022018c9e70013002402e86970d2a1a640188b250312009c0c9800900622c2c59286970d3201740c480e915ea04cc070801f004a04ec18f8d77061e01d40318b6515ce2ddc12185d704da0b5c051809f038206cc3888b9e813f012c04f80a8814710ec21e84691731027e02586e50dd21ed43d486cf0dee016c173812680c700c45858063038206cc041c73d173d018e09d8031170e00245858b250d2e1a6402e818901d22bd4099831f1a6a1b3c3da86f30dca0ad403a80e1009602a4094843b087e12bc2a88b9e806304ec02e86970d2a00c462c806315ce090c13a80830d2a1a5c62c800900ba1a64051809f1651028e34a869700ba1a6404f800900ba012c34b8b2315fe1bd459980c9088a02a437487a90e9e112425f838f079a12bc25e8551165d018e34a86970062316403180838106114c2054063827612e434a8697006231641fd800900ba1a640318a9916522da40648189047e03a42ec4063827600c434a869700ba1a64031809f8312009c21040638972018c1fd800900962ccc5918b1f1a5a1114064823f11f21adc006821680c71a5434b8c5900120174025845501ce12fc013839b19122c9c5918b29163e2c8401a80c9047e017c36787b50e32076c685403180120c3c031814715ce100c031814715ce07e434b869900ba0624074813b063e002418780a30926027c0258169111a2c4457c8b7d006204cc039816d015218145da8563070e06520b6c04b0dfd05a6031814715ce07e434b869900ba0624074813b063e002418780a30926012c03a8169015210fc220821282d300241878ae70296012c37287b50d9e05a42eb823915e105a637287b50d9e012c11c8afc828f1a5c0a381bf036a020c2b18b00828f04ec031809f1b9a051c34b869900ba0624074831f02d2174c54c416980c6373409d814702d206340b6843f08820b6a0c6cd8500ea1a5c34c805d031203a4070831f009602a437286e90f6a1ea436786f7097606341058db7160a2bbc0998d6500b5082e03a804b01521ba43d4871b0dca1ed4398828d00120c3c11f82e30c06328410d81f1063a2c0a0c6c04b16122bcc1d68b6282d31a5c34c805d031203a4070837f05dd051e0048b3303f22c8c5958b1f00ea11040a38167837e2bfa0a3c23f01920024187804b0d2a1a6405486e90f521c6c57f831d11e2085430181ef0641027e031813b00120c3c04f8ae703f20c7c20181f90d2e1a6402e818901d2124c1e586c90096051c0b3840f16f9059e34b869900ba0624070849307960024187804b0c92194403a814b01521ba43d486f7089a15442a684af099215844518128828f07e434b869900ba062407480e107961b24004830f0096051c03a80a90dd21ea437b814b02ce175c29e83af15f9059e0258af104162e020a5c3ff1631051e0258b7d16222be45da8073026612f43ed40a3971a2dd42eb8b94813f0f2c04f8083089a102a04fc13b00c6373404f86970d3201740c480e901c20094324831f07961944051818d00c6373409d809f063e1a5c34c805d0312009407080e901460f2c364804b02ce02a437487a90dee0d04031813b1b9a027c0b386970d3201740c480e1063e0f2c364814b028d059e32886490796133432785bb00ea2ee45888bb51a66) (ReplayFast.packedGroup 6 0x1a5c324869900ba07140c48025081901760168ae700aa005c0af86490d3e0c946b087a519be0ab4018801b1aea357c01dc3f702ad00c60168ae7006100b600b86970d3200b40e28189004a00ec34a8699197500ee00b802d02be192419487a5007601745cd403b8d2e1a640e28189004a332c0af87a50d42193c324869f006201e403f83f307da10e42d9808100de336c5ac8bb915ba34cc14b88ee807300ec35a403180122ae455885d700fe2b02016c0170072057c32483290f4a00b45858b9b16ca2cf40d9807500da08d45aa8ba103e201741348d85058e028417680c3006237341368d8b0b3e3282036c009156a039c06b8053167a2d94585864906521a8432286970d3a1a5434c865100da03ec1c982c7051600946448187039a06b45cf814f173a1a1c2b384c7062e22d42aa89aa81f7057c32483290f4a01765bb85d700fe09b2016c0170c920ca435086450d2e1a5434c802d01ce017418680fb07260b1c1458025030e04c40d640fb802e1924194802d00fe03ea098c06b0d42191432883f302420fdc25240fb82be1e941f6818d0102175c0b4405d802e1924194802d01ae057c3d280fb04d20b1c35a82f908ca017207dc0170c920ca4016805301ae039c036864f0ca208041f983ed07ee055c1d380e90055039e02086a10d2e1a64642408186862dea037c6b5029610144c7831d16c2175c5b940318d2a00c202ec05d080a2d4c18a898e80bb2dac2cd806f176d00ee202898e807301340278b04805b057c3d280090d2e2abc55c8aab154e013c1608075036a0c7403f8ac10882175c5588d8507260a345568aa3018600e402e8405134d005e0168811005a005c573807f1b3d00b600b8ae70c8a1a5c324869d0d3e00b401d8b9b16ee02045c3868516aa0aa4186828f01ce143c6b88b9e81cf238c19b890a8103002455a80d515ce015432286490d3a1a7c12e813b16aa0ab401f806d02a205345ce8687061a2bd41848ba104a219fc458403b805a191434b86490d3a00ec0738685174e158c322830d068a0e0c5c8850f0101039e00b8ae700760e0c5ba403b837600b400b8ae70dea0154324869f01b601fc101803b01f6097409d828d055a00fc0368131064a337c0f78d810e4e1ea437b814701ce2c446d6804d1b0d051e0dd8b19009a2d2a09dc25d01b634da07dc34500122ae43878ac0807700b406d801715ce015400486450d2e192434c8ab104ba2d4409d803f00da2c1c098814d009a03946d28d87061a0c9457886f300760c243da891d12421bc40b280fa8277005c016800915ce2ac412e80db05921a7c15682f281031a5c34c89d1066e24b2016c02d02c226e2016c1610276005c0b0802d01020d143878171172902065738080805b005c0b0802d0d2a0b5c031844f0c2a058c34b86490ca2051a0b1c2d7089e036402a81d10179058600b8ae70012191432786490d3e1a5403f8161156a2e6c5bb826d0bae0fb45cc85b1174216741f98b550b1e2e5c2c38a7682c301fc00b8ae70012191432786490d3e1a640b08ab916fa2ee41a283ed175616c45db859d07e62d642c78ba50b0e27620b0c07f02c2005c34b86490ca2058c1f6816b028f0fdc2378146831f0f84264416b81ae097416482f882c72b9c0048ac115da2ac20b0c01715ce1bd434b8695037a058c5cd8b77167a2e7c21f850f00fe09b410185d70fbe05ac5cc8a930eae1edc37380a9018605820b1c163031b0e145a14163802e2b9c6e0850f192a058a0b4c3851699058e1c28b3880c71164234401780c6005c40840638d2e018c5cd81630ac62e7c32483230a1e2d940048ab50c8a1a5c34e83f7173a1a1c5d0867f1b1a26920b1c063002e26e20a3c4c90a9104ee1088b8c80c7005c5d3801702760e0c34b856300c504ee1c1801719ad020e1f9843880c7018c5c8402d801200b455940819b922dd2016c3871555005e00486490d2a1a64328802d016e06bc00b8b2516562aa458f8075009e0b0403f8d9f16660e4c1438441163a2b2c1468039010201740618c910a720fdc1948aff165a131c18e84b3133902060048aa9084e0fcc5934017810205ac00b4081802e0024692807f1b9a005c01686a10c920ca404081c901060e4c0d483ed00e2002434b8695155e2a9c5608aab155a2a8c027831d088200e40c780c310f63484202887681071924194807f002e0fb404140e78bae1d8a040c6490652005c1f680090d2e2abc5538c43063a269a037c6950d322df45ac828704760bb445c401780e200b40d780b91a1e058c3648dcd00de2e6c5b2826d1732264c1ca85a91616039404085d701422d5401c80170d721edc373874d0152341406186c681032c2c324832916ca02e40b1826d173216a432785bb0d2a26ca037c649005a02e40b1864f0b7601bc5b58bb91a66051a037c02d0172058c6e686490c9e16ec3648d0f00e206bc05b86a10d2a1a64194806f039205a4073826907260a1c14581a9051a07bc09d818d16d22c1459b8713169e0e54072818f0072030c00b808100f9063618e8b0f16022c0c56485a901862c5c11d8ca0827704ec6958d2f02771a5c34c89831342059443c40e78c92193c2dd86950d32039c09d8b6916c22dc41a285d7086105a6324864f0b761a8434b869916e62c645d8831d178a168c4c189a11b3205941c981a910f101be3248329005a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bde07881aa833709ac189819a8deb15b41a146f389be11ec1c746f188f213541c746ef8f3e08ca376c23305b60d3a375c2e707f9145621e85148ac315841fe46e984661b2c31146cd8d9a0e3a373c58904611b962ee836e8dc7195c34087ab0f0208f431b83428dc30b3c0fd81ba824f32c409346df83fe195236ec65503fe0d5236dc76f0ef21562369c54f015611d20e1c2c103863462364c10f18dd04fe09f812c8d8f0344152809081b7036c362c1c701791b0e06d81c901791b06243858a8d7f15b41e946bd97c204fc5e546b997f22fec2cf8bf08d6f16bc0de46b5861e090a350c2d101791a6e2f881d081c7038c0728bcc8d1b19e432a468b815e02b430a42b3856607cc14782728d0f11142ce83ce8d0b06cc678812c8d070d7c49a46518ad60d0a322c47909a20e3a321c6750c371ab40984125890e065208fc1250032047a30cc14d0c27194c0b14605890232022f5c2d106f917a6240814c8bcf05343268c608bcb0c843c845e18d5a1aaa2efc0d30121177617982428bb719cc63045d98a5212040d245d58e721e041a7863d06dd174e23c873906dd100611c82bd0801133633d84cc8b4f1ac435543ff84660b9c1ff45a58786058a2d0c67b0649166e13e83548b2b14ac20c81708b2714b42c545918cf613cc263458f8ef2155a2c6c67b09d2131a2c5c17b032916263b3838e8acb0c4c13545638aee15d40154561857a08e22a8c4dd071e03c40d681d30ab914fe240817086f3074c1bc453d99ba1a02292c27d01cd0d2e17e834a8333075c0cc45238ada0ffa290c47b0701147e02787531a26329468c800d042d145e29581868a2b0e540b7c3cf02de017a289c1c901ba0232288c0350192096402f450f8a6206b2285c03f011d13c6166862b089e184a260c5ff087112fe18a81268303121c293854102e103b60c0818501da05c2109c2bb03ea0d1418e821280db160403644bb85960bda25cccaf042d00de18e8037196a085213bc03300c1084e1098276896f17c40c944ad8ae6058a255c35506f512960e784a48953139423f8c80894f0e441e6449d88b61272252c2d918a1127e18b8210893b0b6430b421384261c9a24dc44b0061126618f826a892f0eec0b1439d873e0e7432a449380b632c4108446985b20df2220c6ad189110c61778242842735541094427826e0842208c21b081f34441e7420f888e083a206c04f1941102e26787ac8813014435b44078366320a0b6c05702d904760d9811c8807197c625405f8096017a02dc04b00b50186025806088031a3c2ef43ff8d1e17821fec68f0bb90f8e34785da87ab1a4428943d38cb2163210ac04f042909ce039827287a301441e843cf80a20f3a1e6c05107990ebe02883d4875b01441e94219809e086210ec04f0439085e02782168437013c10d412f809a04ba094c04d025104ae026812a825b01340964127809a049a185c65d06150e6632d849a872f196c24f43938cb612721c7c65b093109de039827687031a4428b437f8d2214521a5c69306950d26349834886df196c24b435386c230a21a7c6590b110d0e32c858a8073197c01c43418f5e1db2190c7af0f0508f63de823c863f1d143a1431b8e8a1cda18cc7450e5d0c4e3a2870a861f1dfc3be430d8efe1dca179c77f0ed50bbe3bf876085cf1e843c942e38f421d7a16dc7a10f0908b63e3822c857b1f1c3c642b78e7e1e2a14dc7770f3509d63bb878884e31edc3a4426d8f6e1c5a135c7c50d35090e3e1869a847b1eec34d42398f721a6a119c7c10d3508c63df869a845f1e9c321422d8f46190a109c04f08210846072804d1999082e29a8c6c84071a4466441f98a6a31ca0fbc65f0d1507b632f81ec83df19842c741db80aa08b20e8c6950bcd06f602a82328377015411741b180aa08c20d2c663094d065634b852083271a542f5418d8d2e148a0c3c6970a4905c634b851e82d719842ca41698cc216420b1c6610b25058633184ac829f198c254414d8cc612920a5c6630955051e34a85e882771a542f241318cbe1a1207dc69906a5039e34c834e8013002455b40c58ce231da061c665061902a602a8c2a8147002455e40a180122aea041c009156502060048ab080ff0024555407d80122a9a03cc009154501be0048abe80db15fc01540638d661aaa02ec7a10e5900e627886730d0500de0dd804f063a361a018c05707c5007e11f801e805b15342a784870a49007e06481a4802f00b400b8ba71735005e00b815f0c920c943d2802d00121a5c34c807500da07146658cc10312062c0cf8025003e00c45858ab5170e2b6457a804d01aa031401b803915ce2ddc2eb829304da01f416b806301461b7c05e823317321ea422d85970e9e34145cf4039802e01b40e28ccb00622b64660819f15ea00dc585804d005a2e1c34b8699031200940c580750c920c9434e869f0d2a2d9418b823d00722ddc14582d304da18b45d0861d137900e615a80c519360a4c6b94031802e00b403681c51996057c32483250f4a01bc018805d062a00e2037c383161101b601689b9005a0e0c66b405d8d421a7c041403180ea0714660819f0316332c004869715662a9c6a78aa3154a0adc02681bf006e00c403e86dd0f6e1b9c054843f0ac62af2018c009051a0a4c6c28ab0805b005c0af802d00ba08d4135825d006101760168055002e) (q (ReplayFast.packedGroup 6 0xcdc428419990320662555c2ed055106661b1868f0cb609ac189831f03ae0d8c1aa80e702be0dac0cc838d00ee0b741554869866e21a254fc33712f12996069808e947b1a3c32d893f12e20eac2184a1b885a25ae03b82ac9033206423283a583de0e943d748af867a22bc176850b84ce142c157490b8d62149c54f487b891e05fc0ca47358e6a0c6c179826b0c720e4a42fc96d134225aa2c4c68f0b11206642f826908ca2aa455283fb1216206443d87e7144921ee32e8a1b134228641ff87bd0ad218044c9887a9217217c1af885f08ca2a941fd890b1556133c2204a3b9476268451e84d114c928ee53184d114752aae1348aab0fce226c3f380f914020eac1cb876905c610a2555ca7f04d2225c497c68f0cba03e42c445dd8bba0e5a485c85f07f609a4485485f84d2119455283fb10be24ba3a5c3ab0e95217e42f897895530e84228841c954f0cf445948f792de23dc3f38976954b14b40bd819506aa191c24783a304f22a7c20e86b1015e02e462a8087035606a408481ea919b0ccc46649a5865626924e1c9c312992a8e1ba80e690ab0ccc42a4aa18d1e15b41a1cc5306851cde347856d0e6d2a7e34c86aa93c7278c44c816514b52a760eb81d510712a6e082802a953315a40b14a97866a20fa54ac0b906f92a4e62e86808fbf0d7c3ef4a918cae19644b7458f8ede163a452c33d114929de19988d894af0b9c2914a53866a213a423c335108d28d6631835f04711226244802a90bb197442e8a8292430cc44904a2b81ba077405e4a15838e0d423d9c1e30241108e2248163074a108a2a8c5370f561ecc39c830f0aa123be32d88ee8f8b0d7c3e249e787262786179878693bb0e941cd81628fbb0b1c3ee49d983fe07ba4e7c679064522d61af88b490db0d8c43649c986be23da4e1c3371451270633b85b093730eec39149238662248a47bc36310e518f647b89788b130ffc118863d0b1115962b2819c93670bcc1c949a38ad616f437649a18ade0ffa4cbc3750649264e33885b090bf196c45a885e91730ccc19588b8931300ac2458654930b11ec2908c6506dd260e19b8a74930322a419e89669217197447b835f1215251e195899a91a70ccc19b88d290a30cf442845e18cbe1782497c81910211efe3df897686970d641a540b3804202cc145492d85f61c4a24cc35f09320e3248ec6810cd2255a485c7d311c523de19b8a8c91e30c9c1be487186c621c2477c85f12f1238e19b8a82916b0d8c43a48b18cae196c4a548a3838a02f2446c35f111a0cdc533488d8cba1f4a342c04d0d090ffe34783fe910b133c63a487f83ae1ad243dc337143921e619b8a2290ef15943eb485f8fa625c22f2c5e5068521761af87d2904f1eac340482382ae0fd40a9481986be0d8c4334811928a251c3f3c6590fa51f7e1b1886e8fbb0b4c31647db87d616d23ecc4d710451f5e0eb81968fa71a3c2b683fe8337196c1b380f903351f46349868f125d1f1e26e84d112a91f161b1835710c91f0e198892a8f8307140f447bf867a22ba3dec68f08011eee34789788387013c0e146d3889a1b4a01bc2c1006d007e15a801e8e770cfc39d40db8596036a25fc1bf097d1ed629687b48f0714a43c1451d839a1472328c5bd0ca11ade16b86b68d8314b436044038d5e100a276c6af09d9162e3d487b901210a2620f841d00520e8c2c582888f73006c00e87b7850a02ec20e47b582f606323d7c44908391eb60bd83548f5302b40578285005210723d3c02903791e9610482a08f0705ec3c147a384660b8c215429f85c230d414f46f181ee1bc23d0c4e50299179e27c85e6898b13cc26245b98ae617bc0f74409862e1f4a1e8c1370b7108de1c883d082df05bc204421583e208dc10a479f88b6073c2a6479b87561afa3ccc36706d223aa3c9c52f03491e36335866915111e2e33c85710b611e2605380a5042a32d4096450b819a142a3c2c85b10be0eac42e4783890206523bfc57d00551df60fd8c5e8a3b114c28e854c8c2317c42bf84170275183e30780bb0c21135626a84d909b628523bbc35f05f630ea39ec5a90e791dd629b81ac8ee711ec1b746b58d6a15723b8c1c10edb12f4094476b82c6194c0a5476383ea10323b0c2bb1a451d7e3a88d1318ae346400581288eb315c40f747578ca6192c264474f8ad60d3a2dcc2c10a1916d62dc864b0b6905be00a800502dd1d2e23c836e816b02d405880570a9e153424384c88e931d246078c0d0b3a30423a4c7491846167c61247498b4616a4613474780aa19d419347458ae216da204c409042d1d0e32982008e7f07c439ec2c3042d008e00e80230052181c0a7412f83720394097473b86760cd4458473784660b9c1f147318e760c341bf40f585ce1dc2079c0f501e61fbc07b888481e703cc07c882681eb203c43580f512891cbe02a80bc8e1301ec1b487088e5b199c340449b89360fe2394c4f919011c9e2b6834e8d43071c35044958c7a12541e947258d5206a40d3804501211c8e2b881628e3f19ec2614431886210a238dc6030ade0f8a38cc3b5078200aa384c19d0e120e4a38bc23d0c720e3a25cc4b900bd1c5603582668e2719b42b78c3a8e2315ac32c8c3a8bb71ad42ac44ff89fe3182276c4ed0bb508be117870f85e60dba385c06b02b11c0e20288b68e0313ec0d246ff821a06aa37cc06b02b5) (ReplayFast.packedGroup 6 0x108e2fd842291070b5c30a48638cea0a22399c4fd10c51bde3488a5c8543197411882330e66017418582a100ee1bda43dc0f110f3074c0d348758ce631d2320c6910c8121be1708622850b14b43d681250bf60a12433c07b159d218e086816090c317d40b54835866a20d231fc7330c7e0c2a42fc36510c10a2614480e690b719e42be865490330df41a848118412246a2ddc6530c9a16ea405c33d114d06660cc80e906a91f9e1b088e48fbb23b44b488170faf0d8421947c186aa316c1a847bf81762a523decc390d01108e1e184228b7708a42dd453d8cae14f23dcc36b01f51ede2bb81ee8f670cac4c8470f8e1e1e1a3d7c47914591ea61b1836110ad1e8e1d589848f0b263c49689fe8e6b234c3df471f8d323102372c33f10151ac619f88168d4f057c13483548c8311ec1ff4589875617522a9c225139d149e1828c3a88030d84121419986aa2a8c0c140c5818a11940c5c449083d03160cc8a25018a17e42fb85530332062c444419b897a2f8a0c5c52708020d9c347865d018a06641fd8589031617dc4f585f70d460c4c0cd45898bf22402293c337080306644a643798d1e0a5a0cec2690a45066606285f70bf20fec2a98379113617dc2fa85f914fe067448c8a0106ce03e40cc419d8f7606721bcc3fb0d1e149c2c4836506f20a5c06285f50bf217dc2a9889706f2149c20085888c7709d43a9440180f60d94347865b07f61e8a1bcc0c50bf217dc2a983790bee220a1bcc5270b1203142fb85f50bf21a8c4fe80f906ca1a3c32d8379048608c417987330801162606285f90bee154c29385f90b1218ec43183ab06ce1a3c32d83fb086118ee2fb85f911f516262fa85f91229149e29380c50bf223b22a9c6a9024a1eb2293c3fb018a17dc2fa83610d1e24fc14b89708a370cd4415443383b21ad2142c52b10f6104c0bd87ad032a194c1a8816305a210cc1e382850352021401086a0885b19e4193442b890e1c7a1ffc65b0dc90b8e32d82e304850e9603b82a2810b02140d487b303550b8e17986f0818b119406242898efa0c8a0cdc32b1315066603d82e2818b03143d6819b1112066c51283a5033606641fd83ff0cba0a221ffc68f11be24dc4a2836900f619643d143a3866e2532144c68f06ce090c17789ed085624020cdc0c50f5a066c44d83a5033203143d6819b10ea0a241b2868f07f6220c14b88968513196c1fd885b0f0a0d7c14442978756196c12182310fa60bbc190842d052e1e6a0cdc3a50332066c1d180f906ce0fec48c8a0100f629fc171c65b04120eac39a842d06160b8c31d823287470fec3dd88e906d20e94448419b874a0e8c0628199066e0ffc32d868f06ce090c17780f907f6066c28d842b80f610aa28dc65b06f31a3c135831b140a27f41bc83138cea04c20cdc65b06ce09ac18980f90d621ab41aa815f033601ec3eb89f687ff0d9c1fd88fb122a196c1ff451989a6137451844018cb60824550830b0c8219fc1c743ff87560a221d1c3a503320fec32d8971127e0eac144836911d90a263478430831701ec3d141258efa0a240bd80bb017206541a8864d11e103160cc87b710321a6406283a307fe0494443852d0bc221e2092c3370cba1df41348aa907f6049447f836103150ffe0cc88670a5a112414443a3818a06643db88190746289432e877d04d22aa41fd83fe87470fec0cc82690f6e206406283a287ff1a3c1b387e71342100450c86010b690e8e46f836910210e4e190879a86f323ec4c7820905f60c2a0cec8e906d22242062c1990f6e20642c5877d04d22aa41fd8125018a0de432d819d06be2a340c5c7d307fe1ef444a85690ade1804296817b031629e20cec19d12ed0de606281990f6e20642c5877d04d20cdc55483fb033a21bc296817b0f5d067632d819d06c2239c46e88570756148c296817b03561e440ca80f10ece11dc1c9419d8f7a0ffc3e986010ad221ac42f852d02f6062e2dd864d032903160cc851b024a1e643db87b90316048c40c826915520fec45780c5151904963568449083a00a43ee8284818b0d8c32d826915520fec3e980c5024a149c44683ff0f7a26842b486011326298a092c0f906c609a434c83fb0bc2196c3e98a6707461ac41bc8588818b0fec13483630cb61f4c34780f903ae049435385190746154c4d0858904d6133c18980c5033a01ec488455386c61f4c34c832b131a0ffc33a85690ca90e8e347891313f609ac03d8313033904960eb855307f609a41b1865b0fa603e40c5858b0f521df434c81250f8217845e7891300f627ea092c3fb06c6196c3e98aa9032a04943268653074624bc51d841d08aa16ea457c18b0cb61eec47b88910fa61ef41ff885f0c0215a44c9451b83321edc40c851a8f5f06541d187ae8a370fec134851a9123196c44847b7804a009c3db489191d225b449d83ab00f6090c177842c90331ee44ee841d13b2315228dc363066e23ba0ccc699103206642f0851b06a906660cc89c290d30cac4d548558b7e1cb20ccc63d03321194552881907f62154347865b10d2242c330887506be090c1778337112a22041d58a1a90d321a444848558d1e119440c836310aa242c1aa866102be22bc4b5819a915f0fec51e485583322064555885193020cdc466419988ca06645468337154a22ba0ccc81908ca2a940cc8aab10a2215443948519556))) (q (q (ReplayFast.packedGroup 6 0xb60c5802d02f60a1614288890bd605ec187867511a6256a016c35f0b321acc1e386f7005a1974187818b0c8208f411c879d057a1a244b6872308f61c4c19589b68e27197411c82bd0e260bec392471384720af43898725937a24b44c746898dee062c121830d047a1e74392815f0d121c8e52f8a59121a180c43746898cea1a2439146b3861e1ab46338699061e233429b83c70316190c3594723840627c44c08a0c8d671c8c0af86b30eef0cac4d346b38cba1bdc121830d0d6611ec4c087848d670cac4ca43c7805a0c3c2cc83c68cdb0e3c43d85da8b330c3c33886b2878f25dc0c586f70cba0f1c11e879d144a24645458a8514ba26ec170866d08f6189431185990eed0f1e0c58675078e28945008a5d110a27aa1e3c5fb078e0eec0b187eb126d25de35686f70cba090c391830d02be00e452e8203149125b64f68a111442289c496c4050e3517ae1aa85eb06a123de170862091d7006c01281208fc70f040b44497891e1f0400d8120805b125c32e830f03161904538890f0d1e1c8c53982e1065626b4392835112b614b4142836b005a074c24c47258cea1f044ad802911ee1a8c01c47178c0629b2320c5fb077605aa24bc17b12da057c32e818b06be125c121830d14e2190450b46b391a61d62320c9f9130229422c5c6730d1112ae3568038892f05ec1e385fb0fc624dc0f744238bf6125a187c18b0e2e108c475896711620d841874423925a062c309817b0846190438b852d0cc20a1429c88b10d321acc355802d03a61f743dd894d09ba176a016c8890d3206a439280ad015e0d44255858b005924b64b48717866e0d7c4c1865d061f108c0c586130c820a142ab86610d3214b435986ab02f6222429c830f0ab6074c39280ad1031155e3478a8c861f062c514817b0a7214b43e0801b131a03c42ab84d1149a121c33d830e8aaf155c3bc87390e2d19060bd872288a7114c20e428582f614b4142818c8c2719044af818b0c82262c4a58423127a259c30988b108f625dc20288eb06c2090c11c8233187e0c3415e86cb0a7614844aa815f125a1c8c4bd871b05c225cc31183e10c0227024cfc57113b9262e320818b12d2253426e818b08461904458894d0c261f7412182f3061a26e207bc0f70de51c8e2fa895a8c83108c19b8a6106be27fc3208a8d0cba29d4268872304860c344c5815f06aa09a4502840513422764526464193fe1974391824305e611ec1c780f10c820ea4186898b02be267a4ecc9d9151127fe0c58a2893f715c40b449eb88f61a4432e82430c820bcc18683a9071e03c407b899f02be26441018c33109214e452486b509e6074c26283ed02a927761f089c093b324b41f086770b6e1df41aa49c38bea1d62214c405085126e623d89930c820e3c0af83a901e2267e49687c102c6006c354898c9327148449f840512f1264623d837e931b069c0d580cf0121262e2908a05080a2a324c0c47b186525b6348868f149d25ae31a83fe92b724b40f7493b8cc215c434646f78d1e1bda49bc5770aea1f82497c35f06c223aa1e3c5370bf6007404483c7084124b62bb87c0824304843c149118cce28823fdc3330ff5242e226854e91ff114c2a748f7804a1244187427f8042080413f80bc8847108c23286b283170ef40c5420b8a6a04341058d1d035523761b088dc913714d42678161021a226c4b3895509b2205244fc56f0c060ff2309c6910d1e256a2f3c11918dd062e0c5853509f2179c0a686a30c2516964af853b12ad062e29a85a503151f761b088ec8ed70d8444f418b8ed604340c581190fb923c619f880c8fbb25fc3ee889b903625a23eec7bb12fe195c3ee481b89c6135c404476b8a6a1dac0a547838f060d440e381a68fc300ac0bb87c08f430cdc195833510351e0e0d381ab019e07aa391c6910d1e296a273c53b187d10862108438831714d40c584810f0605ec0c384531112153c3d083c308670e6c20e430f8cc21a642bb865483171c8c1de83370a6a062c1878a6109ce28bc399883709b22974347865d121a0d9421947338a6a1cca187c535061e133c0a6876b8ca605a2187c535061e0d9448c891b11f6139c202858f120d0c3e3f086910cba14d434c8243061e226c348865d04660b9c29a88ef11e210143b586a311ee139c525871b18ce291247bca4d18d61ad40ec884e8ed714d433086ab0ed61ad2478ca0509ce27c2477c6910472318c29a853b116e080c2ed840502be074c0d381d9021a208244dca8d09ce292429d85568fc31a4432e85350d3223341af8a05151a08e42028c63116e29342d2c47f0f41062e0c585350bf610e43f0835f0b4a1a442fd88610846197412186b5061e23bc29d876b8a6a1acc273876b021a076441847e1811217ec3f0889a8b1f14ec2c788b69137226c0b148ef8a6a17ec2ab85a5899e053432985a491d314d408684fb02c1239e33c82250ae216ca391c3bd14e2243c1b2868f14a2197429a8699066e29d44668a73111a27e4119840505ce1c6c53686710e46234e3518130919b17d42f048af8656267a453c67509f231d244dc5350ca615dc2ba8a9b0295224633a84fd89fa31d2446c5fb02d5153623b814c89cf11fc273814c8a3b0cdc434418b8316114c28e854d1113073c1a8471f8bf626e2211c6610bf61c7a0c5c7830846062a3dcc2690f71221e52f88b71495) (ReplayFast.packedGroup 6 0x318c14c41f98072030c042827f114e07e214cc3810d4e1f4a142c35f0fcd07e6487856d0d1e19641b08353046226b451c81f912d109fe13f8039121d09fe1718039010a030c29b84910cb21a642f083610d1e09fc14c840104720c3415e8353050a057c16842858cbe0a141aa867104d20d041fe4353915e2562171c0c30d1e00e41a988e511fa240c400835f05c50d4e32c840105e6285c51c89690de220f2168c5210bee08244b4429993520cac4b2427f8f66250a0c5c0890ee90216042865f090e05ec3398592810b0214090c4810829021609083010a5a05ec01c8699082a062c329848f078e17841a883550f821fac134877d05a2021414c881904fe104c3da845b08ae16ec1a083fd121e29cc536879104120c8432843418e2e29ca14cc17b082a0d54134852d02420c041e3803906be077444481a9031a01dc1fd85230f2a0c643d2890e824300e40908c7112d104860bd8121082907e623e81a785f619bc1a040398b1600e205ac1d90cb6176a01cc0b5005a069c01c81f914aa0a644fe8a7f148225c423e853b0cba30fa14cc02d016a069c01c8a5518e227f453f8a410b1e21020fcc02d00720d8448a40398532069c1a98039016a162c0fc83e285bf082416f41f98cb21bdc218823918c607e448c8703120d07e632c86f70472318c0fc897915161ab4195831313750b7e16f829c83f310141bc88b7110e28344ab86ad065607e44ce443186be1f721f1c6130cb21bdc11982db0472318c32f893f07c627c450088fb0412080c19586bf02be263c1d486750e660a1214cc03906a6069c05a86590dee297c52e890d12be27d43568361041208cc16d832b0f36269c50881f98cea31f201cc353034e02d437b8431007219cc638849903f212ac42641f983f20a642f28918853319641b082310ece12ac14c4297880a0a5a24cc61b140500e6638865907c612644248803007220c224cc65903b2126429d84d90bb615641b0877912321dbc38144999492241c202836106f2179c50643e393e223ec410853b07c510c66388353016a10c21f1c36107c510c652f88370d5a0c4c19789a686a7069c05a86f7018613f42c5865906a623ec48c89070db623b21a9c65905c20d8413582390632318c1a9843112f2292410482030d4e30da218c2e10cb20d8411c8c63080a22dc218837912ae0ea45068733065620c40ec849886a724fc4f8820904061a9c1a944fd816a030c4af832b09fa166236dc47d0a760d7c61f45e58bca24022c7c40509b2163a2f2c4df0339125e420833512e10a6663881f9109a125c51342918ada188414882990bca0ff22fbc3610cb209ac18c83530bae188a28dc51b1299069e2c581a6853f01dc14f4599906e030c151c33512bd069e0d3815f016a1bdc01682a3122a290452a836104060c34121865d018625c2151c2a318e219640d3815f016a1bdc2cc8907121a23b451a82028b3331c41b086590dee08e4631859912be080c4ab4599865613f41018491133913f64d384918cea141463a43e383b213642ed42a3834e19640af86990a6e178405a86f709fa030c248835f0dee08e4631832b05460b841f1849989320dac19a8863103913f6483890d10061364101853b03b21b6a1f1c1d9106e080c41842a394be080c52541a7834e0f8c05a802d18e21a6429b85e10dee197c4b88a81122a1974170832b136219d4431828506d6043443c8498834f19641f18c710d3214dc2f080b5034e0a8c1b583508543082415042a38d3214dc2f0865f054619d427e828485470d7c37b832b0cb226f447a82e1041208cc24c805d03a60a8c03b81a8834f1bdc3ee897912fa23b44ab82e1080208f417987410b3206ac0d3807703a60a7c3dc838c8b3303c408686451299124640b895709b219642d287dd0b32205a1f1c5370922030c1f145e18bee17821fec56d07f9124629b8783016a1f0401480250922128c43d45938d321b743e041218f82006c24784810a5a030c09040b5816a062e296817b0f820d541a8801b00420b440c581258a5a05ec092818c882b14b40bd8593030e222447f40b58a5a05ec32f86990fae14143f587850ce61b0424380b50a2e105436e87e08f0b1e143eb850510f7193463a486f8d1e314c39347eb821202240d5429f86c20a7a3ebc52d02f6030c1e383e38e520f8a1e3c481078d1e160bd85170b26104c444854e8dd708cc2b686ea8e4b0ee447443e391d61f021b8c45d06e103d607a83e281c3015c070468988f61a221c9c3930461067620283ab0ee626143b4815f05ce06741aa4723857a1c6a01cc47d0071184e1af88dc850b1a643e08355004a00a424886de8317177c28981a8805b030c016817b03160a12200c68f0801139e05c847480730d84273402d805a19f4309402d805a00e439180c312c51c8e01c8a8d0e4600b44bc472383161bdc6388a2512321c8c4244039805a00e439280c312b11c9601c8a61005a257c0c58c710dee284448688370e47196c26f87d68c470b84311879d06c208f201cc039005a1bce0618968892f125c37940398c8200e4309c0c30c2500e6016818b0072030c4a640398dee00b432d847b01861f7449f8239187e318c2d289930072057c351895a8e2717d40f746b38ece1a2624b838e8b3307642ed449781e231ba016c30100590f1e0bd852d092d0c3e4c680470355)) (q (ReplayFast.packedGroup 6 0x147e22883a10061103628f83cf001e005420641d58dfe224c0ea883c8dff07640eb87f088a70e6c22945178832145a375c6a303dd1b8e01580ff18dd152e32c86e30c6618c41a1439f8bea1edc2a581ef18de0e7c02480ff00550ff617383fc88271964375432d88260ccc196892a8deb26d41958972887b110c253408d81b2014c0e7808c850f0b3c05e4283887a0e541e641ff850e0a0c0ff813a837306e409446f18be615cc0f740c18f9e1bc402a832b064e1f52017c0c1005e124a378c6f10fda19d43e7832b0fa91bc619b87ce8407059410140638a6a018a36ec64b064d1b36366868087fb0ff413482a88ba7174c3d5454d8b5e153200fc317003d102e0e9840a886b022c21a43a58a5a0e9236dc35f0f511b062fe816a82f314b40bc46bf8bfa1eda2f4c5290bd11ac632e8a9085a319d4168403d8d2e1a545d8803d18b2005a107c2c5041d1abe32c85da809b013466746ad809a1d7a207c5a9081e1cf2290c52100591a9e17682668d1303746b5467389ee1e4a1c7c06b09e60562182c2310ece0e3c1ff830507522a6461d40cd819a024228ec51d124519c633d84c88cdb331c00b464783de18f632583248c47087c100461b84460dea309c1cf06f516de33c85b68b1f181c2c7802a8bef07140c445eb8aee1c4a2f3c02b02ee0d422f2c177098303f407743e38f1a0f8a1c0c381066e130212bc351038e17aa041c35711b501e6041825700f1148634c852088031a4c34789e485271a4434989d282f305e42004257993e095c149808084e7175c13945e18cba22c22ddc2a10b42169e16a81ba830f23fc0c345558aaa246a2ccc3450fe9105629684148b27122c0774415891e05e420a8453030d10562968415032a10740bc8c5480bb01743d78a0e8b1f04140bb80ee8ab30cdc4524555951a09bc4f44103820600aa2a6c2d70375151e19b880a8a6f06840a9445788ae0cdc53b45238a6a181c01581050349148629885a68a070cac4c3415f82be13fe19b86b089fb0cd445944d9906e14ec418438187021cec3fd44c18e760cf43f944ab81d6195224cc1c90a9d115e553897e886b14dc26044158a5a05c2209c8b911651006247819487c7199c52243c7886208f21d2c17b030d0e4e408897e87031cec40a437d815a02ac1be437985960df21a9c33711d90d063478a2486330eac50242d18d5e140c63042918cea1abc27f405d88f611f450540398b7a180c148402d8072017401682d105df0cdc4b842d182160af619f8840853b146414ac4d7141100e602e8039005a2a0a031c10d0e010176031805c83f30cd441d419d8af61dfa02ec03900ba29d2031c33700c504862698a38818b0ea42a64077876e052a031c6f300bb048403b819d018a135c27184dd00c601744bc406391c2237c63587fe80bb01dc06284e3099e018c0ce86590072017429a81f918d611fc0a6840109520ea41778429100907e626b86591036226c39283a9080224e41778428818b06744bc80c500ba31ac03b819d0d610316031819d00ba14242d286910cb2255c21885db11de0764392881680c7031402e8063033a01dc19b847f0cf6198c2c9817b18d61b92092c06b04c503160628121866e01da062c19d00ba04844af406380ee06740628077033a07e403140c5852a05ec14e86c080c701dc0ce829500721a640bd852d082a0d441aa85eb0c8e22240e3818d024a06a4062843500c507e6090829480ef07e403b8c6b007206740afca5312fd01de01c82bd033a25fc34881f900ee057c01c897f06be1a4432c823918c6080c526407786be14d432c8355123609a41358319066a1e9442780770dfd0af615e819d05a207e401c87a118d604844d242d1807225fa15ec1f90cc600e415e847f0cf6164c0bd8a60857b07e401c812114c10a762a385ea851320d44ae419d8bce01760fc865700720a7437b82bd09ba0b44218863d047a1eac42a82df05c60cdc0ce88ed12ea24fc33c846512fa0a2402e42e3866e257a16fc3370f850b4615e82d10216137437b865704621d9c344833f106d0a261b5828885a3042c1b0833f10050af61d1810b067e20aa14ec1f9053a030c54f429d83f20a7426e817b06aa09a429686570d1e030c21882310fa61d9c1fd81870f6a11dc29c866c853b030c1d141f9805a00e4541803914ea00e40fc891a84ff25fc19589be83f300e45468039057a030c13f86590aae0d8411887670472318c135831912fe298410480f703f2213c502829d02be14842fb8465151d0a76104835504d21df416f829d11b20b7463d427f8072246c01c827f15190a8633d832684ff05ec1aa826906a200e42ab82bd018600b4296817b12fe0d7c10482a110ba09fc17d83fb140a26fc28b87b506ea121c48542bd807228a214fc33712c10a6619b8944852f21a44b3405d8cb21a441b0823d0e820b8402e838c852b0cdc490405d8a6e0b8432c8361046601741188767047a1e7423d81d3052e0a54616429783a61004186847b0aaa26441ea862302be175c14f81a8852b0e3c1b780f10b0e0e943ba42918cb20a4411e823915421e7415e8621051e0ff2148c2910f3a1e043c786f5052a0ff213fc6590d1e0e4a042c4e109a620b201cc085007200b45344085810a00e453841f98d1e0a5a042c58b03f2021401c80c3050a1a3c32c8a51147227e423e8239080a) (ReplayFast.packedGroup 6 0x2f8a096c0b7037615345ee81db0622165c0d7826d17c6110c5e584bd02590a0e5f1826d839e09b20cdc043033509b60e48385179d07065e381af17a200cc0e0826d17b2071c0e581cf179e2f2c0718be3018e12cc02d8cb1025109b65e381c103f62f541b5826d179e07145e680fb0b3109b61b58384825b04b437e8755025d094e09e8bca84a311141f58bdc841f083c5eb412f897a0eb202fc235025e071c02f8bce841b08745e3412f97b204bc5e3813d178e2f641c28bcf041a093e0198bd0841b071407182350f5212fa02fc1cb179a01c410e8bc7041a017c5e8421d84ba066a106c20d17c900ee18880ab016e076c16781b117aa2f4403982bf043a017c01d8bc6843b0c545ec400f8d5a1a14039800f17aa0ebc2cb86e08427109c5e640e587ca2f6a026c0e500e206bc18a804c841b02e405580b1178e026c15f82c517aa2f6435081cb039e2f3c5e580e317c604dc5e8803304a6016c3678097023a1dc42598bdd03eb0fac5f0412b87ce2f6a02fc1c7039e2f3c2038be28077006c11080318eb6023401d402183f62f545e88021006216bc02f812b17b900c6257802900622f7425e84b517c62f840e783cc80631164018406583f6010e04680d704ba0b240dd804300761d6a021cbe5008627ec021858717a22f2c0468bcf04ba04e412880650ff107061278bd0837f02343ee4151811a0e2a0a0cbdf072a0f3a046c08d0505035618a8bca811b03545e883f317b60fb45ee81c117b2014c5e58315037e12d40a0808d0dfa2f5c3aa82c9087a144c5f1414397ca09445e8412f84ba083206ac28304da054411a8bd317ca035402983f317b6113c1f68bdd072204bc5ea86a105a62f642898be31796110c18e8410825f09b42278151046a014c09782cd043a2f5a097cbd303ea0aec134844f0d12144c0e381c517962f8c5ec8bcd042612cc18e812f0ba2050a136c3f317ce2f945e9859f02a208d45e885870e7e1c8415b826d05070fdc5f0426d8cfe17320a8cbd317ca03541368be702a21d6c5e8804304760fb4207415197ca167c161815117c22f2c122867f062e086c39082b707e6167c2c385cc84db2f4c1368bd705062f7422c821d81aa014c10e80bd05b21e22141cbe504820fdc5f082b50b460fcc5ed8bcb096a0c5c38b426d859a035431582f883832f9414780d505061d6c0a88be117960b540e3805304da19fc05e8bdd087612d428983f3094e2f8c26287510382315c0a083110362161c4fd81ed147d0a0e16a81c701aa014c11a825d17ae2f9413680bd17ba113c0298be70b3a187428983f708922f8c5f08bdf0cfe12c4141863b0b9d0a3e16a81c700a6010c5ed828f046a09745eb8be504da2f741c8868917ce18742e5428f85aa006c0ed8bcb062206ec2cb805301aa071c05e843b00862f6c1368bdd07220f3c289875107ee2f8c62b8be103820502136c05301aa071c16a8166828312d40a0812c843b071c3c4420d87062f5a097c21d196a04ba0d9c1b31795017e02f80d9178d017e0f985af17ba2f942cb80bf015e00cc129805f0a2a1b3c3688bdf1a72037c1368bd7051e0acc10685d10b0e0e6c217841c802b050409e8be107ee2f1a009c013002a04a465a82168abf1d443a98c57194a04a40088216813f014c04f4385870a2f622a7c2b505762f5c4eb8bd4879b113c2af854e87170e145e742a78b462f92125cbe503fa0fa40b48587119d09265ea8bd117ae0a9c147824d114108565e7819b87162f5a095c4a503350236124821517a6050412587510eaa315c36c812b025a000c04c81bf0382016c5ec8be3178e0b54046424b842a2f4c0a0879b178e032412586cf012e04ac0968013014a0f323cdc4a7088a110c5f38be305ae02343c4c38317b1129e25383f317b508560a082b5062e07c410a87890e3a1c8462b87550f3604aa2e5c59d0b0e1a1c31d85ca8ec7096c030445188a216d225cc0730ec50d26217834884b30fb45ee400d867e0962000c59f0f5e000400684b8803f007c5e547e7837e2f2a286cbcb0d7a14321c3c38717b11f863a986d70d0e001c02f47dd87162f3a341c3570d051ef63de8335067e24f23ebc8e312e11f5627986f88fa7277c1b689b68f9f099c0d847c38cf6131a3dec81f066e20123dcc4bd118d1ed622c854d0b5e00a401847b38092048a3d7c2c3048e23e23d4cc570f4b1b540304407888e101a3d0c36310fd1e6e00983cc8f2b0d540e580e68f2727341b6899c860b11e41824791877a27ea3c2c67d070103d620280f507a91cde32c873688fb0894132437f88fa0dfa2c3cbd10b0e2f6a3c1c10109d20562059c2ad055e02cc493477f8f7a1c9a047c2ad01a2023a3bec33f066e203a3bcc3dd09911dbe21b88328ddb15ac37641bd804a06f2174c2e90446099226cc4d91079187e301861e87fb0b741fe45d58baa209a3b3c3371019025602280948ebf17f43ac47418bfa07ba338c4190f69033623f8670807f00fc066458d88fe163239ec45b08651cee32d865d100d1cce29a814a8e2f086c68882368823168c16084108e07089413047018a660582207cbdb17a62f7422281f10722103a125c0330495096612c8dda88670b6430a40ed83960d34076424b8496016a1a4c44908650bfe17f834884272f645e58bcd17a6084c5ea42a5854a0802167c1fb059e076a37fc0d503d5)))) (q (q (q (ReplayFast.packedGroup 6 0x3c49380bd17aa017c3b08cab0d9e00545ee844502dd0056002803b178d003e1618005178e000405d843b000605bc0084003800a000c5e3400581b200145f380530002003c0268bd6801f00145f38053000235ac0028be7011a007c5e7400597ca00142ce8258800b2f941f683f3000a2f4c5e8823b081d001600a87e907da2f74222800f07e62f6c1c883cf0eaa0364028808d179e00043708bd5057e06cc0c8802117ae1aec16484610376001435f82f4802b18041f685b517ba11145f2800f07e62f6c1c883cf1a260364028808d179e014c0008bd113f60014032828717ae1184010861d049a1f340d982b91a3100165f2800f07e6161c5e883ed17ba11145ed8391079e1d3469380d900022f5412481f30d760b24224846117be0bd41468004801f0fb40df8bd7000202345e7800f013e0b2c1c2400f97ba08d40df8bd717a209745e9800117ca014c007804d17ce167c39f87210eaa02742248140801f06fc5eb825d17a6014c00a8be5000206fc5eb8035013e10ec12e8bd3046a02345e7801b17ce003c22d8bdd17c6168c0db840c80372f9400081bf17ae00d404f843b04ba2f4c0278bd1046a02345e7859f0e7e355402c8d19036e006a02ccbe517a6167c30080750fd211445ef4035837e2f5c12e8bd3046a2f940468bcf05620b3416582c717ce2f645ea859f036a12e42228258803f0b641c3401380021c32005c23f0042353435e8dda800f007c5e3400380422f5c000805900be05b45ee809d01362f2c1298003097a2f8c099805504b62f4c2d18317000e086a001c253179600845eb800100b2017c0b68bdd013a026404d800317c604cc226805517a600d42d180130abe0f3a001c253179600845eb800100b2017c0b68bdd013a000c005812f00aa168c5e940038ea21d5462b86d90ee2000c3b1405f978e2f2c0108bd705922f4c12382cd17ce167c1638bd50ec232ac367871d18ae0b2c5ec813d097e000c030400b800202fc0108bd700162f9c0b680bd17ba1124343839517bd016e000804d81be002a01bc2d50f1100d60008241048e2f5c04f8bc68063037406f8214803711345f1401585862f9c000844f0a9d00460b68bdc801f116400082cd013d002e1668d6a800f1c8465587550d9e0f3c0038060800b0afc139400180162f4c5f28245179600045e3800f17ca002c5e9831717a207c40028218801f1c843aa8be500022f1c0058bd307ee0fb41f98be117ba2f6c2d18237096a2f2a002c5a304b100065f2800b17a6091c00080c7179e07140e38bcb179a2f6418e8253006200dc62b80050f490006007800b17a6091c0d7800117ba168c20682c117b2004402d801a8003094c0004011838e2f3c09b8bca800300045ef807500162f4c123801517c6003c0088be1006a36c4095403580ea002c5e986cf1a9a025c0e18bd903962f2c24f8bcc8023002c5e98247002a2f8c6ed86cf1a9a025c0e18bd903962f2c5e684b301c606e2000c00b17a6091c00781af07d60f9435e8bdb1bb600d436886d704e209d40008be700220aec15a8bd517ae178c02684f080231af40058bd3009e06bc4848071179a072c0084001848e0b0c000404d87c2165c1f28bdb07d62f84554842508c61c7c2c385cd0a320ec2021c6df0515003e0058bd3048e027400a8be308862f7400786cf0077376c1f586bc802b002c5e981af039e07245e5803b17b100462868bd8801f32ac04b80a700162f4c0078597042e086c0088bcb063a2f640e381cf179e2f8c08e84b303e9003e04b8015001e2f6201dc3d1179d00560e381cb039e2f3c5e580e317c6047421f84af0a3e2f7a007c09d014e002c5e981af07d61432005c00f00162f3c0468253178d002e005820d0292003e0078097002a2f641c580d50061008606580c9179e02345e34015801e025c00a800b035e072c00d8bcb01c62f7402f812917ce008435b401b835e072c0e78bcb01c61db45f1400f80161b3c00d800f178d006e0a1827717a1005600a8bc70622050c5e8803300c21b3c04b801b17b20c4404b838b006307145e582111799006e0e381cb179e084c5e540158016003e046821d179d002e0a18bcb002a2f9c007803b0015003e00d8bdd0162003a00dc08d179e050c125819a801f06c4188808d179e00545f38bcb035e111400d804317ae032c15c828f001d006e055801b0061002e5e58143035e2f1c129804d018e002c5f08283027e016e62b86d51bb500565e5805b002a04b2058cbcb011a04e45e7405b9796050c055801b03fa016c3ad826d09e60fd40a88be502d2161c463405b97962f1c02d8bc71796074c09b800b17c205540e0405b827a01365e781c717b207245f181c5179a02dc02d81bb03b604b42cb831117ce084422382c50df6013414d80c9041d016e5e781c717b207145e68143017202dc0588ac3158a07ec5ea80fb068a1fd4515885306c61592005cbc70286031c09b800b17ce04b45e8803300b61b3c04b8385035e072c01080e30251002e5e38251049e04dc0a1803b018e06bc159805b0016049a159c2530096050c0d780c70076124c4848bcd058a072c5ec428397c212cc141428f82a22f8425a825882a30fbc5ee84bd17c6073c0a88bd884db02340ab41b1828602ac05b81b103b6006c125875b17ba2f2c046882302ae05442798bd917ca27ec0e785870f72) (ReplayFast.packedGroup 6 0x9643c24103820631ba13bc277100e136c4a0427789a61384404425b88e602f2028c4f300a213143ab84870b621e7c2d040bf83ca02fa10ac5bf150d06de12d85bf0b8a2a1c12c81b704b50786275806b02b6078410a8223054109d6275806b03ca056a139c541085508ae02883e10ca613142db85450456085207fc06b02661b2401580ff0e1509c6083802a84df0ecc05240738cf20b2c166807284db08a42db425d8ef6157212dca810b92233c54082590b8229ea12cc67904ab089419342538d5205320a4c5410291094617282eb0179093e0568c46849b14d42ec81a5090a083610681aa81a30aa415680d105f1030610f802a80630304018424b8182228a0cdc0c10335069e06081a682cf03040b340a58182029209fc0c1027d0266060809880b3030402c405b8182016a0cec0c1033909260608cf6800f030400342478182158a122c0c113110906060839e8077030401d423f8182179a11dc0c1145508de060858e845f0304291421d81820dc210dc0c10e31086606086a0842f030436140db8182036a05ec0c1017908560608c2e8057030401542138182181a108c47909a61aca06cc3ab01b218cc31a870f069d06d636583fd0c4104762b6840508f60eac0da874b023a1da41a38a56841f0d5c0e0418d8182145c2ca84190bda0d340a3846d09490046008834d0a2d00462f884190022051c2bc849c81db165433886530a56106400880ed031901b6060806c841b17dc0d641858d2230f2046c3b7011904561a681848207030408a8102827b04f45e442078c6218e4366420588f203220fecc390e9d07ee30188f683f3307460485a3183106c60d88bf683eb022c2ff82ae8183030c06041f3863e0e320f8c4bd1801076e0d88bf4839315ac2de834e83870a041aa41c18cb2268a0dfc3bd09f2318435186a50c3106e62d28968836f17142e388d6836b10143d141b389ea14bc0b040318c0e052a010c031004106c60d884bd0966304a0d8cc15096a306a0d7c6790649069e052814e83371a5c32a848f091a00aa0c8c49108ad063e0e381e883071a44376416f90960cd44bd416d843e097a0b3c57f0b0202920abc35910b105464598205040e23b20a4c487098d050e4ab84d3129905065448a8f0b7a2a0a09fc5fd02d61afc38c413b896212cc5f9413784f61604311413584f60802099c21f04c5006e27d801a80831964437402589e6056c020806b004a122c02885ba825f0eec03e412d804e0074091404182ae056c020812282571cc417f41298cf6328c2d04127867e201a07dc1f912cd034e06988ab066a1fe2069c33b0666203a066c77d107e0cd44b740a58202044401540a38a520292028c67700a1028601280fa800b037c00240778a6601da03cc70500f1020627480cc80ab0154143407f8cfa0f8a03ec5ef095900f6069876e8013193c32485b10d3e1a741f685b30c1a1a5434b8465083e11bc1f08549014618b4336807f0796002401e8ae70102175c1f580a1081601f208ec65b045d03ee00c841481d703a429b40398d1e00e2072c65d034d038e2fe8aaa81c3193419340d9875613742ea404d92d6013206ac2dd0c4901be2b5806f0b7a278401b40cf826a2fba065c48100c502c62b887450b620b5c05840c98cb61b9a063c3b3029902fe086815c8163116c30a40a787c219dc23f84c2814b17a41a4853e813f0b7c13f409d95122a3c3018a8c813719dc26440998d921b8a04bc52d02f62632049c19302760b4c30b408d8a660532042c281040101d617e8359061501ce00585b280e309bc1a5406f89a21d2a032c65b0bb90186067809280bf08c431b834e80b703ac244405987b219ec23f8663077e0fa40378783054231fc015405781d2060a022c04514c9014e19b896880a313cc0c7404f8a3a0a5a026c4dd0a79012e2f9827d055900ee3db871902d500de1d5834e806b15c43f140338c6a18c4373403189aa00c427084e3140d00c626a8a3709aa137c5054021804220ec41484d1105d008601080851049008626e87d8803f1934192401b87721c0200ac5c71189004e2f9827d0325004620c84b6801f046c637400d8be217fc016400b8c960c8a003c2d90d890016166862b05ed000e307861708aa064a000c031000e003c5ee8057000600345e982b5000a2f1c010804b0002112c0058be5017a0b4c5ea8073002634646a680108027002c0078bdd00ae112c00080bd05b21f9c5ec400b97ce003c5ee8007000600345e982b5000a2f1c1f5800b17ca1e5c30e859f0c11004628880e4801f003c003c0a5000d003e0068bd3054e000c15a8005178e08fc010816e800f000c0068bd3000a001a006c00d006e000a006c055000600145e3800119ee2f7c0078bdd04aa0032007c0550002059a006c05517ca0e540018021000a2f1c00080bd089e2f9c2ce861d0fc21a1c13a87550b9e1b64006400397ae2f940008003001e2f4c02a801308962f742ce804d17cd003e00180010b3e168c5f38bdd059a0382001c00300aa2f2c5e980110812000c0028bc700222f2c00087470fca04f433f87cb17c2003c0a9401180060154216800300aa00145e38bd31796000409e83170f92054c0ac800f8a0207a408580c0800700145e3825b0002003c5e9801305922f440018011000a2f1c019851508922f7a007c05b17ce00145e380010586)) (q (ReplayFast.packedGroup 6 0x24a047c08f055105060aa814081bf037c17b4033840e00ca139c0ab09cd09c606f826304ce0b2417b426f8cb20d0a136c6910d262742132c3ab030505560aa85c10b8a29ea12ec4e507660f641fc4187830e065212dca7514c214ec52642538a6610e2001c00303a1091603681d08483037423a41498cf613bc0a4423589d60262019c0330a7901561c7867b05420d5410f805500b6041a116c66909ae14f2115c0c305bd017e3d587650f02017a10ac4790aa1054e0a9894109ae250a062c68f0ada0d3c062822c80af09e41aa879500ad07d608b8105048d035606a81f483f724040fd8a208423180c0da41cb842609e43a1418183021b6a039c2c900e502fe27b80be81b3137406c40bb86b602ea08ac1cb0229028601380a080ef120c03b41ff8d1e1582026c4dd0099017e32c805e806718bc01941ef8d1e104a08ec11d0de906ee54e87ef03b2223a0dbc2af055a0b9414541af85ca0982024c049079106b616e8714834b0d7c3b5419d86be0d8446f4181805a020a0b9c35f102505ae0f285010df1055610a8a80821f043c42b835b10c9054e26e84d3129d053e1af886c8243072c23440c789f6069427d80c7014902e605c84dd0241051e1768714827b0fac1d341278f9e099208ec331066e249208dc10d0231020e1af8361010503fe06180fe823313ec0ac410f86d20d7446d410389f617a207fc33100120cdc495403d8bf20bb401e816a80e3059403840e98c720dba05dc36906ca2192051c19d0b65003e1de800e807f00fc0d6406785d6019c13340358dc202ea007c16902d6194c2ba85770d5202940a54009801216e419b8035001e1704051400f801e0cdc0744035806a003c0048679044a239c3a284590866154c01a40e9818625f204cc181155209ca01ac009013200d4053c3bd09ea040a010c213004100d60078035067a03a201ac2950132003c0048679021e1a7c2f7893b01fe029c11485710cc227ec01a8c6f073a066c627410f8eb2002207fc67907c21e2c3a2845f1105029e2b886790e8a16cc1ef80a6816327ec1f887590d521a8c4fd85b90ace0f9405840998132003c07f85c90b862a1a081c16902d6194c12940ff8132003c074c8d70b82234205dc1bb05920aa2057c0c3052902b605680bb08e9029e21989ce8133002404c8571001e1c7c3ac85ef08ea1a2c3c583e502d10266225844f0f1500be19b8126801f11bc0074021814a19ca007c00f00120ef4430400f801217d404c803b004e1edc0538103001e19f4176871502bd003e00485b9001217d43db803b004e029c08180e9001217d404c803b004e19f423280a701421524057850710c2008400c82350622003c1f9802f05d205cc12d402f97fa177c1f9813d005d03a605380090bea00ec01380190f6e19ec07486610d3200b42b9824481d317d401d85a10252122c30984cd07d61f0a057c0a7001202642fa803b00d603f4174815303ba096a01ec03d055d029e06184ff013201ac35380a6805f2fa45e48bfd005e300a053c0090132090436d806b0bea00ec3db816b03de16e413383a90c7a029c0578153099e03c407487c1080201941d14099801203fc2fa81ef0bea0262083c4f30ef103fe4e18008819303f40aa40b9942e135c50640998c960262053c5f5014e191a057c26702b6029e178818e81330c9c19287b70b4d014605780b903d100260db846f0011008e1b380f90191005e27d85d904de17a2004c009057a0024028801700460bba028c00914d2002415e800900a20a7450f809902160bba04cc0091482225c0eb833712e2084412e405180a2002415e405180a2005c04c81b680a3002415e8017036e01ac1748050801316fc00483370147030c4ba409b866e254204cc06b05d219ec4cb825a80f30cdc4ba402389f6044c07f83b30045014603584f302b633ec2d040178012005a022c9750672211200bc017119e170c53d40178b7e171c468401583fe051a007c4d9067206e2004c015054e31a415380150cf206dc00480990236041c0ce810f001e0f8423f84e50135003e237854880130a9c00a82590cf206dc007846508e6026408d8107023201143ad819d002e014405383f900121ed419340518cc60fac25185b10caa18ac03c40178236041c0ce83b307ca09b4138400f836e005433c846508c2003c30586290c4e028c0288017021f198c34b84810ca9005e331841f002e195425086aa80a3014400740a3836e003c305846108ca0a9c00a86630cf2028c20f801700a21954241809904e208a4193409998de0a9a028c6790b560ca2007c1b70cf200541538099045200242d8857b04e231ba004c679013208a400485ad001e014204cc5b30b6a194c2be857b04e21f6c1f2814e80a3198c109868c802b09ec1538665036e09640288015052e19e4232846108e606bc216829b04520264146860b0b561004637810f03360a3c115833d119622ec46a88bd023a233a146c2290cf20a342d8409984520f6c04c425b88c2096a00ac46f00290a9e12c82958cfa115a115c8c30b8e287a00ac0150456171c14a8a12845722fc26b88c0802b146426984dd0029014633c83e10456014214dc37306ea02f213dc0c304f50a5e334828f9482171c464428d8af60262138c11b04e10a1e299828384fe06940a683b7014909fe2998483042602941e2816084f7) (ReplayFast.packedGroup 6 0x55204cc3b902060262063c213018d02662ff8533077201ac27d814d011a194c13f821f0132097c152842082af1a44171415589f604341264151882e00aa0a4c2310c7e09ba0a1c3db02a904d6308869b050200aa009c013047d016602c8710821f305c2d48c06818314cc27d828280270a0407340118832004c2928653002102e61b1835f10d5014e061805300160bba057c21f0541014e06188b50186014a034c1fd0e59014e0298337127d0166181826e80a7030c034833700b202bc02984d712ad02be115800900d20cdc02c82bb015613ec4b48957177608b2055c3370155016615d83370cfa115c034822b001201ac3ea824f00a202ac040858d00b20f6410b816d026902ae00480b880d308ac05782bb066e31a4004867d0cae115c0648c6909ee25d4237897d00d2257c34880ab047a0ea43ce810f0c3e25e2034cc69002e040c10f83a9008201a44bc8085126902be05782bb04560cdc0a48009018625340a180c08293030c06481490012195c4a6895f04ca25d209fc0c302bd043e237806b0a5e05340d984710c9a194c24180a5043e026412f84bb064503fe331848110b6005a076c3370662247a075c1510a95035e104886681a3195c35a855d0c622a4a01bc56b054e03e401b40c9844a0492060c3ab058102e64b4894d01b224fa02fc05f129a0eac49f40b1977614f201bc639006d02162c08084811b120c04640ab8cb2060a02cc059010101a6349820e8023063400880ec809b1c9c3a78a848017002c3af803580161e44005822b018619f401a8069070100d6115800b00d2030c33e80350e6a1a3c055867901fe27ec05883a903020132058c9c303ca02c2055c00b13f6002c4e1803501861b6c11580ff075201a42ac80ab03ea0b02055c10f0b4101a64e18703044a239c13180d704f100d6158800b806a002c034815702d1025e19b88f080d30ef401ac0350d82030c27f803510c208ac057806b04c6099c11180de806b08ac061867d00d202ac267803507021d0432982770eae1f0c2d083dd07d2073c1288266806b02ac00580690bfa08ac06185b9006a025c06882a103e902ae03485fd0752002c06180ff015600bc02285b90076199c050868105821eac39c83970ee60c1c37240ab801601a42fe83a90456030c07f85b9006a025c2ac80d10542026c2a385d30d01025e2dc85fd00d61d0435f8653012e06dc01d80eb0981025e32985e5027d00d62fe87130bd6194c325821b09820c9c0bb872b01c600d2034c3a9001608ac06180ff0b720ed41e080b900d2060401681a703be133c0268097057200ba026c67d0ab201344284097856e02aa034c0c300d20ed41e084ff099e002c061822b03ca02ac04b81f4815701ac06480c104c5025e13a829480d30ea406180ff00d2020c0d4800b018601a404185b9034e0ea407f8097013614f204bc275056501a606183a901fe01a421881a880d302e42dc822b001602ac29883c101860ea407f81e50a0209c410d8247057e114c034809b0d021eac3d887390d96025c2ef850f01e2067204bc3a5012e11dc078839903f501a628081e50542056c2a1822700d21cba05cc0c30b720ea4005822b0cc217d429085eb034e020c23781df09fe1c4c32980b90b2216ec150828d0b41077e07f853d058224420d4c2c1005d067634087ab0e72081c1cb819d0a7902ae29880ab03be05d468e81a8857f079429886eb0acd0346068803484e305dc07e8c3101dd002e00582ba834f0cdc3e8400b801e002a09ac47f09d2069a04cc21f0269002e13880c3001603fc2dc809b01320a6e19b8142813322d429e82c30681002e13885b9045602642fe86c10782002c047409984e208ac06180ff058a133c04c829b0ab1026619b8098853717f43a0850b0eae0bac32383dd0535026606188b5018608ac2dc8271057e03fc16284dd12fa1eec4bc84cf0cae08cc17386f3013225d449f892d12bd0b1645a83a305870b041d486c08583195c07487ab0d0218c44b542bf8bd600f42dd40e98e7203a215ec35f10e109de19b827684e309c415dc0c309fd0ae626e84e10ecd0ad629e868f153d026e3348667013509c606182b5052a01ac1388714856b0ad42dc822b018603fc38988610bd60ea415c807f057607d4267806b0e2a056c31e805101b50aee36d86810f561ce429e863906de0d0215cc64b0ca613cc62680250b76041c09482170e290ad6061850108de0ad415c81f500d60adc0ad42b9818608ac2378025052a0ade035871504c60b2426542b58b72140406186db045603fc32b82b5046a01fc34087ab177608f215ac6f70a7a199c03c41f58ab2134c2a341578ca607d4399410f933e0f8439e84c48177043c05d836702ad0ace32b82430a7a0bcc31a836f0ab1002e39587410d7e33bc0054237850208da103c63906de081a074c0e904790346370822701a107ee51281fb144d0ac62f78758855b27544e384d113950aa632b86ee852f0a5c4fb42a787561bb2095c53b06da04aa14eca4714de1344511429789a227ba147ca0514522a24547806f14e90a361118612831322640c4887714dd08363488a60806f0eac4f3803683130d8c44c4091841a02440558188824f0fcc093428b8b3e16746024127815a037c0934065846601941ff82db092909ee1f88c7484f30b3417b42078d2228420aac3a107ae))) (q (q (ReplayFast.packedGroup 6 0x24fc0bd84050545012e06186828007028c01c80c30be602c4292859b04fa0dcc02f8003116a05dc0368087009502c60618683007102ae1af8038814700e40618430813705944ae409981320514067409997d604e45f6403f83420aaa01cc0170b16005c321803f000a030c04c83130d46096419a86590f7608cc4bc807300c616f401c8603036a23b204cc017007e31e427c84cf000a030c32c88490d1e15b412c806f9062211440b882b0cd6019201fc0170b16005c2018099002e190c00280c300be31e4267809b00c6133c03980690b7a0cd40ec895700de24fc01f854903722efc357409b80c621342b58659102e20f4418866b00de01944108691007e20da04cc017000a030c63c84f90a35024619a894c80e70cd44be4069866a25a2031c845066a25d202fc67504a901664aa8335105d014e421833512e500de046822f078a045c0b04025908e25e200bc13f000b00440618005002e0b4401040058186001400b806b04b211bc16880110b060504280846314522a2418c805301e225fc0ae80f903ca227200bc0c30022005c3218025028e24ba012c025006702bc3ea805b00a2036a012c017028e005c321801114ea004400280170186190c01b8033004a25fa019c643075611940088a04804b1964526891b09a2082403140178022005c061849100430d7c4bf40178922005c0028021018602bc02d80248043001400b8259018600440108069006e00cc4b38a6b146e16f423c866b00e615ac02c40338042004402f80730b7a030c008865904661b2c06a809100661e8443940918cb2090c179856b0b7a09bc00883090c8a2932034c0110186005c12c802100d201ce106803f0aad01a632c823106422a241c9865080cb11e42938204804711e4011889c80c7019431b86390e1e0f4a029c56b0cb20d3c37687870c7226ca010c011151d005e00284910042004400b4037802228a2010c011092209640618021006e014c2de81c90f021e741c4862480a70d7c4b9403786be25ea010c491000a008412c80c300a600dc05787d500b601060288240806f0044514865900be16f40e481c100821e1c349863905e60dbc0198297053a0ab401b827d113a1eb4106405f80222a22029c01109222a3a019c9670f8e252a010c00500e60044248806b004202bc3ea805b00a20364133402f89a228a2010c28f1499005e50283ab14510016002806b002e0444099802e802f13dc297867302c2120c1df80690041001600281470066001404c84fb18f2004402f81110202026c06189c904b203c4048809d002e014c0cc826903de2a32029c6590aae08e4631809d00a6018c39b409b815e02041ec802a80c7026c031409189f601ac2f9816701220ecc0a183f8813710145304091826e0292029c26d13c60622002c05309f601ac00d83b909520234002849a810b11ac129406393de27dc4e28881040627ca029c891002200cc035805f00a602bc12e80a480a7030c02f809500a6005c32c825b00d6030c36d84fb02b6074c2ad8a74802f01ac0998016800b0404088806b0cf2089423e80050145017e035811880a722744bf891b01ae2812019c06300d2084c1df88e8803f082400ac6590291004606184ff01860a5400a81e1003e004400a80530db600241c780f1066e253401984dd12d100ce01983a2803f007c00a405b8cf60e3c27980fd021200ac02d83d90991014e2548c6b00a50056061801500be0cf4004801103ea0cdc0d280ea807f17c420c845d0126194c28b8595039a242a00ac03f08c6002402f81530192026c008801503020ad200ac03f08ca00fc02f806b019200240088263044617c432c80850832005422e864b012502160a98055010a1eaa00ac5f10832117410e8617132e0052042c157078d017e008805f0db600fc004867d010a151c33484fb0162135c2318850810b00fc27d8287190201a610f80e080bf1c9401fc069001200fc008829b00aa1eac19b894d00be162446e40698216014a01fc0690022014c29781e5021a00fc05f406998d201a2003c24503261154003406980d219f40088009017a014c064810d0a6a23a403188510a8e0ea41df820b090a084c33484d70efe024411480850e6901ce035847d00e6037a034c67d0022002402980ab11d221442a380c70752135c03440ab80a6043429a88e900c6032c18783b3077e194c24282130122087c10082370059004606184ff052a096414a801102d602aa063c337067a22b2055c01108c6014a017c52f018d004633e8457002202ac017812908ba08ec3ea402f802202ac635802e81570a5402980110156009207fc223035d009622e802501b71c5406cc0db0b4102ae254805280230a540a3801101fe054c04d80090d021ec436580ab011603540aa401180221194029401181fe054c04d80090cb21a043d587b100a6036400885ff056a053c15e82110fbd004600888b5020d036600481ad01b103fe07f87250205041e0ab823c81ff026402940bd8d2e03fa02ac337123900be061867d005e09d40af402f8186002433e802f003f0e3c3ea8109033e07740f181290cf6015405e810706f6007a0aac33712ca254c10a894881b31f140a986810f621b2c29e8693066e1894498402f805e1ef406c809682a70cdc0a9410380d623a427d8063077e0ecc329822f043e080412f81cb0d8e) (ReplayFast.packedGroup 6 0x444060814d00ae11dc04283fb07aa0c3408980190d62090a01ec03d0c0900d601a881680bf12c40f840098012018402f81f880c7071c1bc4051849e01441258a1503d10186061895100020cac4cc405f8516043a012c3010049017601e83b9011a108202dc0c312be00043bb40598786223202ac725027d014e0cb870706fd00e61978038809f026c499404d82ee01b42f880e70242074201ac32b006900de29a80368097000419640478002027a022c001009d010e03a8001130d002e00588f2807b13e427d813e8017002c4d7403b8442049201ac0350073000419a80c3125500d6000881c8067142420d402f8002030c08e40098012076a012c00101da251c4aa40238a121522010c1170425006601c879910e5005e25884bd17fd004660584b317e1003e000822a801708240618928801304ec0d84005889e185a000c0c3000206440008010800717f42bb81628003000400182ed000a003c3a086c104ce0fd41f4875680070024001800504ea001400484ed02bd000e002800903c2002c00080030bfa001400485b9014e1b0401d8235023e0f042c985a1022a023a005c6410007001400484ed000607840664009802e002c00b80090cfa00140018021015e0e3c3ea805b053e02e400c81d3006613740684021802e000c3be40178002001400780170bfa00ec279806b00ce00d432340178002001400785fd0ebe00842c585b90d8200ec0b780170f7a00941d483bd078215bc30185e1004602841448429080a1c8c3ae40239392023c13481fe80431904007401981020f64052400f80061f5c2c58005801e001400087410aee1b042fc82ed055e011c2ba802b0b720984071872b0ca618f41a68643007a13040af400f800a190c017400580320014005c64100150016002800100420b4400c806b001e140437885e102d61d0438a815b0aae272416e863d03a609ac1b581f28043000400c85fd0ebe0014011806b001e1904378803b00161d0438a80670ad20b7431e8035099e2a3c2f08021148e2554521868f0c060d7c374403582b605640e380fd03d100862f08a2912fe1e342ab802100c900ce14c8a1c805f000c3eb40238922001200cc005000612443eb4005800a100c0af4017808a014a002c001002e018c3af85fd0032001400586c10de200ec1de8741014215a402e87bd00b205bc07d8053004a0a24301853b01e9006600080630cea09ec36040178002001403185fd0d8200ec1de811f0e82192c327865301fe1b041e086f10bfa19840478043064a0d3407740058c82018a000c001002e001401a401780060bbc000400588c60012000c001000a005c1688456802f0a441c040018002001414881e102bd000612c8001000a0a444bf4001800a0a44011801902d62934231806b0a02005c51484791236227450280f900f60004096849b07521c240e9815a80470014148815e8033006405380048033000c002840315050016002801908ad005e68d8061002d0066011803300be006404b80af0b4211cc0254019804600bc0198097001e09640048153050a006415a80190d021eac32b807d075203a450b4033800a00bc02f85f50f6e0134017802300120014019825900fe255c218815f09ae003c02a83a30f5611e439c836f075201f415a405f805e008c004833706a610c44be82590b720b8403c87bb12f2180c1544033866e008a017c02300060bba011c00514ea00bc0118005006617d43db804d88e616840af804b8faa016c0c74033805e0014001896f00662a5a017c00512fe008c32e8005009a17d4497815f001e09642dc8557149a28a43c684d10609008e011805f0faa02bc02d824f09961c52011c00512fe09640028a4d009a197402f800f000a24bc0348557009600b4017802280d316e4026405f800a057a025c09d151a15540258a88809b00140018a82809715bc0ff4023804628a200cc6690cce28ca002c4910cea000c00c80d302621a8c3ac80030032034c2c5867502621a7435185b903021a9463a84cf037e0014025865f00d200ea00cc58b0096018c453867518ea133c18986a50d46017c645865f007600642dc804d00d300b4200806903a630c432a856900de076440b406f8cba0cd4037406980e6253440b8069016901ce32e82430bb60bcc29c817909b2024407b82a28033006432f8083030205dc2b9812f09562632034c53902f206e2031c003092d012e025804d80d220f2025c0110b16018c33a804b06260c941ba8c790d4a1a8c453803b03aa0134247817f030d01362a4811f099e1b6c0f38073009a0262039c5490e7613645a385da80c7162c02586db18f2133c18986a30f6e1a9433a865f114e00ec00c806308020a4c2b9819a80c70754031865b01221cea031c0190bb614e4026848f033606540be863d0c361b72026c4d9066a06e2025c0030096258419a883880971b6c00181bb03ce229c08f80f315d2000c63c84cf0d6a196c32e89448007030c0014017812a0572001c0170006115a01cc79910bd005e24880c30006004600883330676205a008c4fd0ff90016002833b06662032002c7f7066a22a2001c011018600e400186430041000e00b8039000a030c001807302e5000e01c80a3000602ac12c80c312f2012c00288b5102e018c2de8603071218843ce87810f1e013444f871b075209a41fd843506aa)) (q (ReplayFast.packedGroup 5 0x2605682730da6092400140018236000402040058042003c00d8007004a01ac06180050a3e0f94225849b0482009c00e843502460562002c0070036008c00f8021001e002c014806b07f200ac056800502b200243d380488057007c010800f0036001c00b86a3002a0094014806b07f200cc01180dd0c96030c22e84370126183c01580b703ba056400481bd0f6500ae010800f002e1a8c00a864b012602ca014c01b003e005c35180250052003c1a880e7038a02a4131806b0dfd00a61bb837d0f7e08640318257007e0142012c01300420ada005c01f002a005c010800f0036192c35181630e82108c093400986ee00243e9879300161d22003c875000d00862208006803f31e4003401b83ee001a00cc505000d005e6248006802b31d4003401381860032008c0c30095003e0f68006801b00e401a400b801a003c00586b8801f167400b400d80be1ae42598c2080170044259859f183d001e0618046800705c402d4001800213e443d8728800304fc2318055000e00f402d8001077214cc25484fb0036044c0a680f108ee000c2fd85ff0be2003c05d86b10d22090c11c826b04620c346a1831b001a0064009800b06160bec021400b801608242c280e51209004e00a801f0026002c3378904803325a4439893304062552009c231064208e400a801f0016245c17d80c4801b29f44b7889513b601c44894003801e001c00d811300aa14cc1dc84fb029a11dc231803d000212a40068533077213ec0a680030036044c02a80070cba00f42318111010a0fec05d847700b612a402281850a760092001c533077213ec0a68477003603c4089846300aa001c01e805b000212a43e2800f001a000c00c8013130e19bc4e5401990fa19bc445401382ca0cac4cd89ab0a76075c029400d8f8a016c4b48873126624a44aa804f0255000e0038001001e140c01e805b000e015400d811301820ee400187d70f8a14cc27d814d08ee1a4417e845700761c440174007807a006423180210772003423385330002052c03b8653090a00a40188007011600b400981c3024204d2003c7750842004c1408006805314cc1dc846711d202240c581ab02ea07aa010c3b90032118c01e8105022e00a401b802100560134045802d082e01b409e404d803214cc1dc8463001a00f40148117020a094c0a8805c8053045c1dc800d0a660004014805708420a0402681c280af022c0d181c3005900662318001045604fc01e84a90002015c2f885ff0bf6016c34883b90a6613ec00d8113029a1ac400c847704622a0c4bf8a4d151a26fc2b680e480af00f4254805b0d220ee4299800f04b6016409f84fb0036) (ReplayFast.packedGroup 1 0x406180190019000600880130df2004c00a864d002e1a94003801b001e008403580dd00020014004845d0932000c28f842f07f1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28529 : (runProg 6 (evenMask 217) (s28529,get4 s28529 0) p28529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h75 h82 h89 h94 h96 h100 h104 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s28529 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4777,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z859 u82 82) u89 89),(R (R Z5749 u63 63) u127 127),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1876,(R Z7289 u75 75),Z1876,Z1876⟩,Z2825⟩,⟨⟨Z270,Z5010,Z270,Z270⟩,⟨Z1067,(R (R Z5861 u63 63) u127 127),Z1067,Z1067⟩,(R u121 Z2115 121),(R Z3092 u64 64)⟩,⟨⟨Z470,(R (R Z5276 u63 63) u127 127),Z470,Z470⟩,⟨Z1288,(R Z6176 u75 75),Z1288,Z1288⟩,(R u100 Z2286 100),Z3443⟩,⟨⟨(R Z646 u69 69),Z5423,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 Z1608 32),Z6484,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u121 Z2551 121),Z3776⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4858 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,(R (R Z5782 u63 63) u127 127),Z947,Z947⟩,⟨(R Z1922 u69 69),Z7829,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z309 7),Z5067,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1101 u54 54),Z5950,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2163,(R u126 Z3198 126)⟩,⟨⟨Z490,Z5319,Z490,Z490⟩,⟨Z1360,Z6248,Z1360,Z1360⟩,Z2344,Z3506⟩,⟨⟨Z680,Z5483,Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z6596 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2622,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4893 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R (R Z5806 u63 63) u127 127),Z977,Z977⟩,(R u7 Z1993 7),(R u57 Z2947 57)⟩,⟨⟨(R u7 Z335 7),Z5150,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z6028,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2220,Z3323⟩,⟨⟨(R u28 Z556 28),Z5373,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1450,Z6324,Z1450,Z1450⟩,Z2428,Z3615⟩,⟨⟨(R u7 Z723 7),Z5534,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),(R Z6704 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2671,Z3877⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4935,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R Z5837 u63 63) u127 127),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,(R u104 (R u100 Z2062 100) 104),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z387,Z5199,Z387,Z387⟩,⟨(R u32 Z1197 32),(R Z6096 u116 116),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2258,Z3376⟩,⟨⟨Z605,Z5397,Z605,Z605⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6404,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2487,Z3677⟩,⟨⟨Z791,Z5581,Z791,Z791⟩,⟨(R u100 Z1799 100),Z6897,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2744 u54 54),(R (R Z4646 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4790,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,Z5755,Z882,Z882⟩,⟨Z1888,Z7604,Z1888,Z1888⟩,(R Z2850 u63 63)⟩,⟨⟨Z291,(R (R Z5020 u63 63) u127 127),Z291,Z291⟩,⟨(R Z1074 u69 69),(R (R Z5868 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u121 Z2123 121),(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z477,Z5288,Z477,Z477⟩,⟨(R u28 Z1302 28),(R Z6192 u75 75),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2295,Z3454⟩,⟨⟨(R Z651 u69 69),(R (R Z5430 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6504,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R Z2581 u54 54),Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R (R Z5788 u63 63) u127 127),Z958,Z958⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),(R u104 Z2912 104)⟩,⟨⟨(R u7 Z317 7),Z5081,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5968,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2186,(R u126 Z3207 126)⟩,⟨⟨Z515,Z5325,Z515,Z515⟩,⟨(R (R Z1393 u75 75) u89 89),Z6268,(R (R Z1393 u75 75) u89 89),(R (R Z1393 u75 75) u89 89)⟩,(R u126 Z2380 126),Z3522⟩,⟨⟨(R Z702 u94 94),Z5491,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,Z6628,Z1712,Z1712⟩,Z2632,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4900 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z981 28),(R (R Z5813 u63 63) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u104 (R u71 Z2007 71) 104),(R u121 Z2954 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z5164 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z6036 u75 75),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2239 u75 75),Z3328⟩,⟨⟨(R u28 Z563 28),Z5379,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1470,Z6340,Z1470,Z1470⟩,(R Z2448 u127 127),Z3633⟩,⟨⟨(R u71 Z740 71),Z5551,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1763,Z6878,Z1763,Z1763⟩,Z2684,Z3990⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4945,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1023,(R (R Z5842 u63 63) u127 127),Z1023,Z1023⟩,(R u104 Z2070 104),(R u57 Z3021 57)⟩,⟨⟨(R u65 Z418 65),Z5204,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1215,Z6111,Z1215,Z1215⟩,Z2272,Z3385⟩,⟨⟨Z618,(R (R Z5402 u63 63) u127 127),Z618,Z618⟩,⟨(R u62 Z1520 62),Z6424,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2507,Z3712⟩,⟨⟨(R Z808 u96 96),(R (R Z5586 u63 63) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1848 100),Z7031,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2769,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,(R (R Z5767 u63 63) u127 127),Z919,Z919⟩,⟨Z1897,Z7631,Z1897,Z1897⟩,(R Z2873 u127 127)⟩,⟨⟨(R Z296 u69 69),Z5040,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1078,Z5878,Z1078,Z1078⟩,Z2131,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z481,Z5298,Z481,Z481⟩,⟨Z1341,(R Z6212 u75 75),Z1341,Z1341⟩,Z2313,Z3471⟩,⟨⟨Z655,Z5466,Z655,Z655⟩,⟨(R u1 Z1663 1),Z6524,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2610 u82 82) u116 116),Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4875 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z968,Z5796,Z968,Z968⟩,(R u104 Z1954 104),(R u57 Z2938 57)⟩,⟨⟨(R u71 Z327 71),Z5086,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z5984,Z1129,Z1129⟩,Z2194,(R u126 Z3304 126)⟩,⟨⟨Z546,Z5337,Z546,Z546⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z6288 u116 116),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u126 Z2390 126),Z3545⟩,⟨⟨(R u7 Z707 7),(R (R Z5498 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1738 u36 36),Z6652,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R Z2660 u116 116),Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4905,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z985 28),(R (R Z5822 u63 63) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,(R u71 Z2016 71),(R u121 Z2959 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5186 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z6048 u82 82),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2243,Z3352⟩,⟨⟨Z590,Z5385,Z590,Z590⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z6356 u82 82),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R Z2453 u127 127),Z3647⟩,⟨⟨(R Z754 u75 75),Z5564,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1789 u36 36),(R Z6887 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2719,Z4313⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4949,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R (R Z5849 u63 63) u127 127),Z1044,Z1044⟩,(R u104 (R u100 Z2074 100) 104),(R u121 Z3046 121)⟩,⟨⟨Z440,Z5218,Z440,Z440⟩,⟨Z1227,Z6124,Z1227,Z1227⟩,(R u100 Z2276 100),Z3412⟩,⟨⟨Z625,(R (R Z5407 u63 63) u127 127),Z625,Z625⟩,⟨(R Z1579 u63 63),(R Z6444 u116 116),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u121 Z2535 121),Z3738⟩,⟨⟨(R u1 Z814 1),(R (R Z5724 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z7220 u75 75),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u126 Z2806 126),(R (R Z4750 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4809,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z5774,Z941,Z941⟩,⟨Z1905,Z7781,Z1905,Z1905⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z304 7),Z5052,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1087,Z5918,Z1087,Z1087⟩,(R Z2159 u46 46),(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z485,(R (R Z5309 u63 63) u127 127),Z485,Z485⟩,⟨Z1352,(R Z6232 u75 75),Z1352,Z1352⟩,Z2326,Z3498⟩,⟨⟨(R Z676 u46 46),Z5476,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1675 1),Z6576,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2614,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R (R Z5801 u63 63) u127 127),Z973,Z973⟩,Z1975,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z5101 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z6008,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2202,Z3319⟩,⟨⟨(R u28 Z552 28),Z5364,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1410 28),Z6304,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2401,Z3589⟩,⟨⟨(R u7 Z716 7),Z5504,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1749 100),Z6672,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R Z2664 u116 116),Z3873⟩⟩,⟨⟨⟨Z141,Z4923,Z141,Z141⟩,⟨Z989,(R (R Z5831 u63 63) u127 127),Z989,Z989⟩,(R u71 Z2022 71),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5192 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1175 71),Z6068,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2249,Z3359⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5390,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u62 Z1507 62),(R Z6380 u82 82),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2477 u46 46) u64 64),Z3665⟩,⟨⟨(R u32 Z777 32),Z5572,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1793 100),Z6892,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2738,Z4406⟩⟩,⟨⟨⟨Z259,Z4961,Z259,Z259⟩,⟨Z1054,Z5855,Z1054,Z1054⟩,(R u57 Z2086 57),(R u121 Z3059 121)⟩,⟨⟨Z459,(R (R Z5234 u63 63) u127 127),Z459,Z459⟩,⟨(R Z1233 u96 96),Z6148,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u100 Z2282 100),Z3427⟩,⟨⟨Z632,(R (R Z5414 u63 63) u127 127),Z632,Z632⟩,⟨(R (R Z1602 u96 96) u127 127),Z6464,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u121 Z2544 121),Z3759⟩,⟨⟨(R u1 Z827 1),(R (R Z5737 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z7276 u75 75) u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u126 Z2813 126),Z4762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4783 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,(R (R Z5751 u63 63) u127 127),Z868,Z868⟩,⟨Z1877,Z7392,Z1877,Z1877⟩,Z2826⟩,⟨⟨Z271,(R (R Z5011 u63 63) u127 127),Z271,Z271⟩,⟨(R Z1070 u69 69),(R (R Z5862 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2117 121),(R Z3118 u116 116)⟩,⟨⟨Z472,Z5278,Z472,Z472⟩,⟨(R u28 Z1290 28),(R (R Z6180 u75 75) u82 82),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2287,Z3445⟩,⟨⟨(R Z647 u69 69),Z5426,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6488 u116 116),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2560,Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z948,Z5784,Z948,Z948⟩,⟨(R Z1923 u69 69),(R Z7830 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨⟨(R u7 Z310 7),(R (R Z5072 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1102 u54 54),Z5956,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2166,(R u126 Z3201 126)⟩,⟨⟨Z491,Z5320,Z491,Z491⟩,⟨(R (R Z1389 u89 89) u92 92),Z6252,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2345,Z3517⟩,⟨⟨Z683,Z5484,Z683,Z683⟩,⟨(R u65 Z1703 65),Z6600,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2623,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4896,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z978 28),Z5809,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u7 Z1995 7),(R u57 Z2948 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z5156 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z6029,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2236,Z3324⟩,⟨⟨Z557,Z5375,Z557,Z557⟩,⟨Z1459,Z6328,Z1459,Z1459⟩,Z2432,Z3619⟩,⟨⟨(R u7 Z725 7),Z5538,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z6708,Z1755,Z1755⟩,Z2675,Z3878⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4936 u63 63) u127 127),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z5838,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,(R u104 (R u100 Z2067 100) 104),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z389 1),Z5200,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,Z6100,Z1205,Z1205⟩,Z2261,Z3378⟩,⟨⟨Z606,Z5399,Z606,Z606⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6408,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R u104 Z2489 104),Z3707⟩,⟨⟨Z795,Z5582,Z795,Z795⟩,⟨Z1817,Z6898,Z1817,Z1817⟩,Z2761,(R (R Z4670 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4791,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,Z5759,Z885,Z885⟩,⟨Z1893,Z7614,Z1893,Z1893⟩,Z2852⟩,⟨⟨Z293,Z5027,Z293,Z293⟩,⟨(R Z1075 u69 69),(R (R Z5870 u63 63) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u121 Z2125 121),(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z478,Z5290,Z478,Z478⟩,⟨Z1313,(R Z6200 u75 75),Z1313,Z1313⟩,Z2306,Z3458⟩,⟨⟨Z652,Z5454,Z652,Z652⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6508,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2582 u54 54),Z3800⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4867 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z961,Z5792,Z961,Z961⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),(R u104 Z2914 104)⟩,⟨⟨(R u71 Z320 71),Z5082,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),Z5972,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2187,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z517,(R (R Z5326 u63 63) u127 127),Z517,Z517⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6272,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u126 Z2382 126),Z3524⟩,⟨⟨(R Z703 u94 94),Z5492,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,Z6632,Z1729,Z1729⟩,Z2652,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R (R Z5815 u63 63) u127 127),Z982,Z982⟩,(R u104 (R u71 Z2010 71) 104),(R u121 Z2955 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5171 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z6040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2240 u75 75),Z3335⟩,⟨⟨Z564,Z5380,Z564,Z564⟩,⟨Z1472,(R Z6344 u116 116),Z1472,Z1472⟩,(R Z2450 u127 127),Z3642⟩,⟨⟨(R u71 Z745 71),Z5557,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z6884 u75 75),Z1765,Z1765⟩,(R Z2689 u36 36),Z4030⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4946,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1025,Z5845,Z1025,Z1025⟩,(R u104 Z2071 104),(R u57 Z3032 57)⟩,⟨⟨(R u65 Z422 65),Z5206,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1220,Z6112,Z1220,Z1220⟩,(R u100 Z2273 100),Z3386⟩,⟨⟨Z620,Z5403,Z620,Z620⟩,⟨Z1553,Z6428,Z1553,Z1553⟩,(R u57 Z2509 57),Z3713⟩,⟨⟨(R Z809 u96 96),Z5715,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7050 u75 75),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z2770,(R (R Z4718 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4796,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z5768,Z926,Z926⟩,⟨Z1899,Z7778,Z1899,Z1899⟩,Z2874⟩,⟨⟨(R Z297 u69 69),(R (R Z5041 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1079,(R Z5886 u75 75),Z1079,Z1079⟩,Z2136,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z482,Z5301,Z482,Z482⟩,⟨(R u28 Z1346 28),(R Z6220 u75 75),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2316 u46 46),Z3472⟩,⟨⟨Z657,Z5469,Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z6528 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2611 u82 82),Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z5797,Z969,Z969⟩,Z1957,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z5087 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5988,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2196,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z548,Z5338,Z548,Z548⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6292,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u126 Z2391 126),Z3566⟩,⟨⟨(R u7 Z710 7),Z5499,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1740 100),Z6660,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2661 u116 116),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z5824,Z986,Z986⟩,(R u71 Z2018 71),(R u121 Z2961 121)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5188,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1171 71),Z6052,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2245,Z3353⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z5387,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R Z1497 u94 94),(R Z6360 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2454,Z3649⟩,⟨⟨Z758,(R (R Z5565 u63 63) u127 127),Z758,Z758⟩,⟨(R Z1790 u36 36),Z6888,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2731,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4950,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R Z5851 u63 63) u127 127),Z1046,Z1046⟩,(R u104 (R u100 Z2075 100) 104),(R u121 Z3047 121)⟩,⟨⟨Z452,Z5220,Z452,Z452⟩,⟨(R Z1229 u96 96),Z6128,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u100 Z2277 100),Z3422⟩,⟨⟨Z626,Z5410,Z626,Z626⟩,⟨Z1590,Z6448,Z1590,Z1590⟩,(R u121 Z2538 121),Z3739⟩,⟨⟨(R u1 Z817 1),Z5730,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z7258 u75 75),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u126 Z2807 126),Z4752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z5775,Z942,Z942⟩,⟨(R Z1919 u69 69),Z7791,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2878⟩,⟨⟨(R u7 Z305 7),(R (R Z5053 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,Z5926,Z1088,Z1088⟩,Z2160,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z486,(R (R Z5312 u63 63) u127 127),Z486,Z486⟩,⟨Z1353,Z6236,Z1353,Z1353⟩,Z2330,Z3501⟩,⟨⟨(R Z677 u46 46),Z5479,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1692 65),Z6580,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2617,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4887,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,Z5802,Z974,Z974⟩,Z1977,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z5114 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z6016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2206,Z3320⟩,⟨⟨Z553,Z5369,Z553,Z553⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6308,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2402,Z3595⟩,⟨⟨(R u7 Z719 7),(R (R Z5505 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1750 100),(R Z6695 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2665,Z3874⟩⟩,⟨⟨⟨Z162,Z4926,Z162,Z162⟩,⟨(R u28 Z990 28),Z5833,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u71 Z2023 71),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z368 71),Z5194,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1177,Z6076,Z1177,Z1177⟩,Z2252,Z3372⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z5393,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u62 Z1509 62),(R Z6392 u82 82),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3666⟩,⟨⟨Z780,Z5575,Z780,Z780⟩,⟨(R u100 Z1794 100),Z6893,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2740 u54 54),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z4962,Z267,Z267⟩,⟨Z1056,(R (R Z5856 u63 63) u127 127),Z1056,Z1056⟩,(R u57 Z2089 57),(R u121 Z3060 121)⟩,⟨⟨Z461,(R (R Z5267 u63 63) u127 127),Z461,Z461⟩,⟨(R u57 Z1239 57),Z6160,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u100 Z2283 100),Z3428⟩,⟨⟨Z635,Z5415,Z635,Z635⟩,⟨(R (R Z1603 u96 96) u127 127),Z6468,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u121 Z2547 121),Z3760⟩,⟨⟨(R u65 Z849 65),Z5741,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z7277 u75 75),Z1871,Z1871⟩,(R u126 Z2815 126),Z4766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4788,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z877,(R (R Z5752 u63 63) u127 127),Z877,Z877⟩,⟨Z1879,Z7598,Z1879,Z1879⟩,Z2828⟩,⟨⟨Z288,Z5015,Z288,Z288⟩,⟨(R Z1072 u69 69),(R (R Z5865 u63 63) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u121 Z2119 121),(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z473,Z5283,Z473,Z473⟩,⟨(R u28 Z1291 28),(R Z6184 u75 75),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u100 Z2288 100),Z3446⟩,⟨⟨(R Z649 u69 69),Z5427,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6492,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2564,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,(R (R Z5785 u63 63) u127 127),Z952,Z952⟩,⟨Z1924,Z7831,Z1924,Z1924⟩,(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨⟨(R u7 Z315 7),Z5078,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,Z5960,Z1105,Z1105⟩,Z2183,(R u126 Z3202 126)⟩,⟨⟨Z492,Z5322,Z492,Z492⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),Z6260,(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,Z2346,Z3519⟩,⟨⟨Z689,Z5486,Z689,Z689⟩,⟨(R u65 Z1704 65),Z6608,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2626,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4897 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z979 28),(R (R Z5810 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,(R u7 Z1996 7),(R u121 Z2950 121)⟩,⟨⟨(R u7 Z337 7),Z5158,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z6031,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2237 u75 75),Z3325⟩,⟨⟨(R u28 Z558 28),Z5376,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1461,Z6336,Z1461,Z1461⟩,Z2434,Z3620⟩,⟨⟨(R u71 Z733 71),Z5540,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,(R Z6712 u116 116),Z1756,Z1756⟩,Z2677,Z3879⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4938,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5839,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u104 (R u100 Z2068 100) 104),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z398 1),Z5201,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1209,(R Z6104 u75 75),Z1209,Z1209⟩,(R u100 Z2270 100),Z3382⟩,⟨⟨Z609,Z5400,Z609,Z609⟩,⟨(R u62 Z1518 62),Z6416,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u104 Z2498 104),Z3708⟩,⟨⟨Z797,(R (R Z5583 u63 63) u127 127),Z797,Z797⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6899 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2766,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4792,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R (R Z5760 u63 63) u127 127),Z887,Z887⟩,⟨Z1894,Z7615,Z1894,Z1894⟩,Z2857⟩,⟨⟨(R Z294 u69 69),(R (R Z5035 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1076,(R (R Z5871 u63 63) u127 127),Z1076,Z1076⟩,(R u121 Z2126 121),Z3124⟩,⟨⟨Z479,(R (R Z5291 u63 63) u127 127),Z479,Z479⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94),(R Z6204 u75 75),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94)⟩,Z2308,Z3469⟩,⟨⟨Z653,Z5458,Z653,Z653⟩,⟨(R (R u32 Z1630 32) u64 64),Z6512,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R Z2585 u54 54),Z3801⟩⟩,⟨⟨⟨Z35,Z4869,Z35,Z35⟩,⟨Z964,Z5794,Z964,Z964⟩,(R (R Z1949 u46 46) u54 54),(R Z2926 u116 116)⟩,⟨⟨(R u71 Z321 71),Z5083,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5976 u82 82),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2188,(R u126 Z3301 126)⟩,⟨⟨Z518,Z5332,Z518,Z518⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6280,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u126 Z2384 126),Z3531⟩,⟨⟨(R Z704 u94 94),(R (R Z5493 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1734 u36 36),Z6644,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2655,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4902 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,(R (R Z5816 u63 63) u127 127),Z983,Z983⟩,(R u104 (R u71 Z2012 71) 104),(R u121 Z2956 121)⟩,⟨⟨(R u71 Z361 71),Z5176,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z6044,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2241 u75 75),Z3337⟩,⟨⟨Z583,(R (R Z5381 u63 63) u127 127),Z583,Z583⟩,⟨Z1487,Z6348,Z1487,Z1487⟩,(R Z2451 u127 127),Z3644⟩,⟨⟨(R u71 Z746 71),(R (R Z5558 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u36 36),Z6885,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2690 u36 36),Z4179⟩⟩,⟨⟨⟨Z188,Z4947,Z188,Z188⟩,⟨Z1027,(R (R Z5846 u63 63) u127 127),Z1027,Z1027⟩,(R u104 Z2072 104),(R u57 Z3033 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5207 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1221,(R Z6116 u82 82),Z1221,Z1221⟩,Z2274,Z3388⟩,⟨⟨Z621,Z5404,Z621,Z621⟩,⟨(R u32 Z1554 32),Z6436,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u57 Z2512 57),Z3733⟩,⟨⟨(R Z810 u96 96),(R (R Z5716 u63 63) u127 127),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z7079,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u126 Z2800 126),(R (R Z4730 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4797,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,Z5772,Z938,Z938⟩,⟨Z1902,Z7779,Z1902,Z1902⟩,(R Z2875 u127 127)⟩,⟨⟨(R Z298 u69 69),Z5045,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1081,Z5890,Z1081,Z1081⟩,Z2145,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z483,(R (R Z5302 u63 63) u127 127),Z483,Z483⟩,⟨(R u28 Z1347 28),(R Z6224 u75 75),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2318 u46 46),Z3488⟩,⟨⟨Z663,(R (R Z5472 u63 63) u127 127),Z663,Z663⟩,⟨(R u1 Z1672 1),Z6532,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2612 u82 82) u116 116),Z3809⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z970,Z5798,Z970,Z970⟩,Z1960,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z329 71),Z5093,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5996,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2198,Z3317⟩,⟨⟨(R u28 Z549 28),(R (R Z5339 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z6296 u82 82),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u126 Z2393 126),Z3569⟩,⟨⟨(R u7 Z713 7),Z5501,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),Z6664,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2662 u116 116),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4919,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z5827 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u71 Z2019 71),(R u121 (R Z2964 u89 89) 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z5189 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z6056,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2246,Z3355⟩,⟨⟨(R Z594 u75 75),Z5388,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R (R Z1498 u89 89) u94 94),(R Z6368 u82 82),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,Z2461,Z3651⟩,⟨⟨(R u32 Z770 32),Z5570,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1791,Z6889,Z1791,Z1791⟩,Z2732,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4951 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,(R (R Z5852 u63 63) u127 127),Z1047,Z1047⟩,(R u104 Z2080 104),(R u121 Z3048 121)⟩,⟨⟨Z453,(R (R Z5221 u63 63) u127 127),Z453,Z453⟩,⟨Z1231,Z6136,Z1231,Z1231⟩,(R u100 Z2279 100),Z3424⟩,⟨⟨Z628,(R (R Z5411 u63 63) u127 127),Z628,Z628⟩,⟨Z1591,Z6452,Z1591,Z1591⟩,(R u121 Z2541 121),Z3754⟩,⟨⟨(R u1 Z823 1),(R (R Z5731 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1859 100),(R Z7261 u75 75),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 Z2809 126),Z4754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4812 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z5777,Z943,Z943⟩,⟨(R Z1920 u69 69),(R Z7796 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2885⟩,⟨⟨(R u7 Z306 7),(R (R Z5056 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1098 u54 54),Z5930,(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R Z2161 u46 46),(R u126 Z3195 126)⟩,⟨⟨Z488,Z5313,Z488,Z488⟩,⟨Z1358,(R Z6240 u82 82),Z1358,Z1358⟩,Z2336,Z3503⟩,⟨⟨(R Z678 u46 46),(R (R Z5480 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1694 65),Z6588,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2619,Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4888 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z975 28),Z5803,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u7 Z1990 7),(R u57 Z2945 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5147 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1143 7),Z6020,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2207,Z3321⟩,⟨⟨(R u28 Z554 28),Z5371,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6316,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R Z2425 u63 63),Z3610⟩,⟨⟨(R u7 Z720 7),(R (R Z5507 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1752 100),Z6700,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2667,Z3875⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4927,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1002,(R (R Z5834 u63 63) u127 127),Z1002,Z1002⟩,(R u104 (R u100 Z2057 100) 104),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5197,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1182,Z6080,Z1182,Z1182⟩,Z2254,Z3373⟩,⟨⟨(R Z598 u92 92),Z5395,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1510 62),(R (R Z6396 u82 82) u116 116),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3671⟩,⟨⟨Z785,Z5577,Z785,Z785⟩,⟨(R u100 Z1796 100),Z6894,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2741 u54 54),Z4603⟩⟩,⟨⟨⟨Z268,Z4964,Z268,Z268⟩,⟨Z1058,Z5858,Z1058,Z1058⟩,(R u57 Z2095 57),Z3071⟩,⟨⟨Z467,Z5270,Z467,Z467⟩,⟨(R u57 Z1242 57),Z6168,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2284,Z3430⟩,⟨⟨Z638,(R (R Z5416 u63 63) u127 127),Z638,Z638⟩,⟨(R (R Z1604 u96 96) u127 127),Z6472,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u121 Z2548 121),Z3762⟩,⟨⟨(R u65 Z853 65),(R (R Z5742 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,(R Z7287 u75 75),Z1873,Z1873⟩,(R u126 Z2816 126),(R (R Z4767 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z879,Z5754,Z879,Z879⟩,⟨Z1885,(R Z7603 u116 116),Z1885,Z1885⟩,Z2829⟩,⟨⟨Z290,Z5017,Z290,Z290⟩,⟨(R Z1073 u69 69),(R (R Z5867 u63 63) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u121 Z2121 121),(R Z3120 u92 92)⟩,⟨⟨Z476,(R (R Z5284 u63 63) u127 127),Z476,Z476⟩,⟨(R u28 Z1300 28),(R Z6188 u75 75),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2291,Z3451⟩,⟨⟨(R Z650 u69 69),Z5429,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 Z1614 32),Z6500,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2576,Z3782⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R (R Z5787 u63 63) u127 127),Z954,Z954⟩,⟨Z1931,(R Z7852 u116 116),Z1931,Z1931⟩,(R u104 Z2907 104)⟩,⟨⟨(R u7 Z316 7),Z5079,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5964 u75 75),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2185,(R u126 Z3205 126)⟩,⟨⟨Z514,Z5323,Z514,Z514⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),Z6264,(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,(R u126 Z2377 126),Z3521⟩,⟨⟨(R Z701 u94 94),(R (R Z5487 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,Z6620,Z1706,Z1706⟩,Z2631,Z3840⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4899,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,Z5812,Z980,Z980⟩,(R u7 Z1997 7),(R u121 Z2952 121)⟩,⟨⟨(R u7 Z339 7),Z5159,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z6032,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2238 u75 75),Z3326⟩,⟨⟨Z561,Z5378,Z561,Z561⟩,⟨Z1464,Z6339,Z1464,Z1464⟩,Z2440,Z3632⟩,⟨⟨(R u71 Z739 71),Z5549,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,Z6713,Z1757,Z1757⟩,Z2681,Z3881⟩⟩,⟨⟨⟨Z184,Z4942,Z184,Z184⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z5841,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,(R u104 (R u100 Z2069 100) 104),(R u57 Z3020 57)⟩,⟨⟨(R u1 Z405 1),Z5202,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1212,Z6108,Z1212,Z1212⟩,Z2271,Z3384⟩,⟨⟨Z615,Z5401,Z615,Z615⟩,⟨(R u62 Z1519 62),Z6420,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2503,Z3710⟩,⟨⟨(R Z807 u96 96),(R (R Z5585 u63 63) u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1846 100),Z6900,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2767,(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4793,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5766,Z917,Z917⟩,⟨Z1895,(R Z7630 u116 116),Z1895,Z1895⟩,(R Z2872 u127 127)⟩,⟨⟨(R Z295 u69 69),Z5036,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1077,(R (R Z5872 u63 63) u127 127),Z1077,Z1077⟩,(R u121 Z2128 121),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z480,(R (R Z5297 u63 63) u127 127),Z480,Z480⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z6208 u75 75),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,Z2310,Z3470⟩,⟨⟨Z654,(R (R Z5463 u63 63) u127 127),Z654,Z654⟩,⟨Z1659,Z6520,Z1659,Z1659⟩,(R (R Z2608 u82 82) u116 116),Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,(R (R Z5795 u63 63) u127 127),Z966,Z966⟩,(R u104 Z1951 104),(R u57 Z2933 57)⟩,⟨⟨(R u71 Z322 71),Z5084,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5980,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,Z2189,(R u126 Z3302 126)⟩,⟨⟨Z519,Z5336,Z519,Z519⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6284,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u126 Z2386 126),Z3534⟩,⟨⟨Z705,Z5497,Z705,Z705⟩,⟨(R Z1735 u36 36),(R Z6648 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2658,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4903 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z984 28),Z5819,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u104 (R u71 Z2013 71) 104),(R u121 Z2958 121)⟩,⟨⟨(R u71 Z362 71),(R (R Z5182 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z6047 u82 82),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2242,Z3351⟩,⟨⟨Z587,Z5383,Z587,Z587⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z6352 u82 82),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R Z2452 u127 127),Z3645⟩,⟨⟨(R u71 Z751 71),Z5562,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1788 u36 36),Z6886,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2691 u36 36),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4948,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5848,Z1032,Z1032⟩,(R u104 (R u100 Z2073 100) 104),(R u57 Z3034 57)⟩,⟨⟨(R (R Z436 u75 75) u89 89),Z5217,(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,⟨Z1224,Z6120,Z1224,Z1224⟩,Z2275,Z3390⟩,⟨⟨Z623,Z5406,Z623,Z623⟩,⟨(R u32 Z1558 32),Z6440,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u57 Z2518 57),Z3735⟩,⟨⟨Z811,Z5723,Z811,Z811⟩,⟨(R u100 Z1853 100),(R Z7199 u75 75),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z2803 126),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4798 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R Z5773 u63 63) u127 127),Z940,Z940⟩,⟨Z1903,(R Z7780 u116 116),Z1903,Z1903⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z303 7),(R (R Z5046 u63 63) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1082,Z5906,Z1082,Z1082⟩,(R Z2157 u46 46),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z484,Z5308,Z484,Z484⟩,⟨(R u28 Z1349 28),(R (R Z6228 u75 75) u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2320 u46 46),Z3489⟩,⟨⟨(R Z675 u46 46),Z5473,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u1 Z1674 1),Z6572,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2613,Z3821⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4882 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z972 28),Z5800,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u104 Z1963 104),(R u57 Z2942 57)⟩,⟨⟨(R u71 Z330 71),Z5095,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),Z6004,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2200,Z3318⟩,⟨⟨Z551,Z5363,Z551,Z551⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6300,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u126 Z2394 126),Z3570⟩,⟨⟨(R u7 Z714 7),(R (R Z5502 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R Z6668 u116 116),Z1743,Z1743⟩,(R Z2663 u116 116),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z988 28),Z5828,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u71 Z2021 71),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z366 71),(R (R Z5191 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z6060,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2248,Z3357⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5389 u63 63) u127 127),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z6376 u82 82),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3663⟩,⟨⟨(R u32 Z774 32),(R (R Z5571 u63 63) u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1792 100),Z6890,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2735,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z4958,Z247,Z247⟩,⟨Z1049,Z5853,Z1049,Z1049⟩,Z2083,(R u121 Z3058 121)⟩,⟨⟨Z456,Z5227,Z456,Z456⟩,⟨(R Z1232 u96 96),Z6144,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2281,Z3425⟩,⟨⟨Z631,Z5413,Z631,Z631⟩,⟨(R (R Z1601 u96 96) u127 127),Z6460,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u121 Z2542 121),Z3756⟩,⟨⟨(R u1 Z825 1),Z5736,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z7262 u75 75),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u126 Z2812 126),Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z945,(R (R Z5778 u63 63) u127 127),Z945,Z945⟩,⟨(R Z1921 u69 69),(R Z7828 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨⟨(R u7 Z308 7),Z5057,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1100 u54 54),Z5942,(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R Z2162 u46 46),(R u126 Z3197 126)⟩,⟨⟨Z489,Z5318,Z489,Z489⟩,⟨Z1359,Z6244,Z1359,Z1359⟩,Z2342,Z3505⟩,⟨⟨Z679,Z5481,Z679,Z679⟩,⟨(R u65 Z1695 65),Z6592,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2620,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4892,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,Z5805,Z976,Z976⟩,(R u7 Z1992 7),(R u57 Z2946 57)⟩,⟨⟨Z334,Z5148,Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z6024 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2208,Z3322⟩,⟨⟨Z555,(R (R Z5372 u63 63) u127 127),Z555,Z555⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6320,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R Z2427 u63 63),Z3613⟩,⟨⟨(R u7 Z722 7),(R (R Z5508 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1753 100),(R Z6703 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2668,Z3876⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4931,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5836 u63 63) u127 127),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u104 (R u100 Z2061 100) 104),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5198,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u32 Z1193 32),Z6092,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2255,Z3375⟩,⟨⟨Z599,(R (R Z5396 u63 63) u127 127),Z599,Z599⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z6400 u82 82),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R u104 Z2485 104),Z3675⟩,⟨⟨Z788,(R (R Z5580 u63 63) u127 127),Z788,Z788⟩,⟨(R u100 Z1797 100),Z6895,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2743 u54 54),Z4633⟩⟩,⟨⟨⟨Z269,(R (R Z4965 u63 63) u127 127),Z269,Z269⟩,⟨Z1060,(R (R Z5859 u63 63) u127 127),Z1060,Z1060⟩,(R u121 Z2112 121),(R u28 Z3091 28)⟩,⟨⟨Z469,Z5275,Z469,Z469⟩,⟨(R u57 Z1248 57),(R Z6172 u75 75),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u100 Z2285 100),Z3441⟩,⟨⟨Z644,(R (R Z5417 u63 63) u127 127),Z644,Z644⟩,⟨(R Z1605 u127 127),Z6480,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2550 121),Z3763⟩,⟨⟨(R u65 Z856 65),(R (R Z5746 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,(R (R Z7288 u75 75) u116 116),Z1874,Z1874⟩,(R u126 Z2818 126),Z4768⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28529 ok28529)
