import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s18822 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043735279319965663286) (lf 90117) (lf 90117)) (lf 7046766601) (lf 123159866687700) (lf 3178821)) (node (node (lf 112710479126669) (lf 1035951067651424352) (lf 112710479126669) (lf 112710479126669)) (lf 12148056213) (lf 15101264032) (lf 3252619)) (node (node (lf 10256777044239291965446) (lf 7010483408616565243930) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 55531042021381) (lf 132507192058063) (lf 102266795671606)) (node (lf 88521290514576) (lf 6376005711) (lf 140203706269886) (lf 8043600157037493141532))) (node (node (node (lf 1335443) (lf 1026920778652483638) (lf 1335443) (lf 1335443)) (lf 128655344107691) (lf 6510321741) (lf 3342673)) (node (node (lf 1695889) (lf 87969185464352) (lf 1695889) (lf 1695889)) (lf 991273) (lf 1892455) (lf 3539325)) (node (node (lf 120409073885339) (lf 855775195645329446) (lf 120409073885339) (lf 120409073885339)) (lf 12027736546106338197510) (lf 1657386792662138960) (lf 128655343566906)) (node (lf 55528894275619) (lf 62128917192721) (lf 3195149) (lf 8855464061865049227292))) (node (node (node (lf 10000375941) (lf 9371927876426256826426) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 123710025195735) (lf 3375457)) (node (node (lf 10805715081) (lf 7453151215494289850380) (lf 10805715081) (lf 10805715081)) (lf 102266662387868) (lf 66527500755045) (lf 102265050841116)) (node (lf 88521223397517) (lf 13289160840) (lf 958565) (lf 126458199326806)) (node (lf 56628540203047) (lf 14497259668) (lf 3375389) (lf 9371900847131911159852))) (node (node (node (lf 9740061023700435124228) (lf 1026932873280389196) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1080961228892078224) (lf 8265145767599913156766) (lf 3391851)) (node (node (lf 46731190509573) (lf 7969687075554907602964) (lf 46731190509573) (lf 46731190509573)) (lf 516145) (lf 131407411765419) (lf 112161729380396)) (node (lf 10805829787) (lf 1053955576194228418) (lf 1007723) (lf 15704457322)) (node (lf 22542605918217) (lf 122609976533143) (lf 3457325) (lf 1035926878395613236)))) (node (node (node (node (lf 155659) (lf 954863184614424630) (lf 155659) (lf 155659)) (lf 97318121808009) (lf 104576584825608357357961242) (lf 3211591)) (node (node (lf 918828892453732493) (lf 1053968764695822438) (lf 918828892453732493) (lf 918828892453732493)) (lf 3691307031) (lf 1876069) (lf 3449251)) (node (node (lf 963857191810515078) (lf 7969786158045244817434) (lf 963857191810515078) (lf 963857191810515078)) (lf 14295802051) (lf 140203773485263) (lf 119858981978166)) (node (lf 1335331) (lf 7449731147) (lf 3252619) (lf 8855256896282189807644))) (node (node (node (lf 1089541) (lf 9371999931821271629878) (lf 1089541) (lf 1089541)) (lf 26941055131685) (lf 6241755165) (lf 3424599)) (node (node (lf 113260302041222) (lf 5903651732698609958920) (lf 113260302041222) (lf 113260302041222)) (lf 1414197357364863002) (lf 65427989127239) (lf 3473791)) (node (node (lf 981886983952629915) (lf 7305793463174249873470) (lf 981886983952629915) (lf 981886983952629915)) (lf 14430036163) (lf 16175186096) (lf 126457528238156)) (node (lf 88255274414891845003001860) (lf 5839167571) (lf 3244303) (lf 1053928082765594652))) (node (node (node (lf 13221666949) (lf 1026922977675739194) (lf 13221666949) (lf 13221666949)) (lf 4228243499) (lf 123710025162959) (lf 3375461)) (node (node (lf 1204243) (lf 666609717644263436) (lf 1204243) (lf 1204243)) (lf 8523341879) (lf 66527500738601) (lf 128653330300956)) (node (lf 10537312397) (lf 1663051) (lf 8121147495) (lf 14630715482)) (node (lf 88859811120685952419553286) (lf 1761367) (lf 3178789) (lf 8264979113515059462196))) (node (node (node (lf 1188972292932182022) (lf 981901275053113428) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 1532085) (lf 53332690018385) (lf 3162479)) (node (node (lf 117110136283283) (lf 7231979442191768993812) (lf 117110136283283) (lf 117110136283283)) (lf 175926021586976) (lf 1957999) (lf 102266661453876)) (node (lf 10671579287) (lf 44535388921925) (lf 208915397509212) (lf 8264898035527627112476)) (node (lf 57727649128487) (lf 122060220711062) (lf 3244337) (lf 7527109351664846848054)))) (node (node (node (node (lf 548883) (lf 9371909859828724056118) (lf 548883) (lf 548883)) (lf 96768366002312) (lf 14899962010) (lf 3342663)) (node (node (lf 253963) (lf 1144042956669255786) (lf 253963) (lf 253963)) (lf 105015642742935) (lf 13134604255219359170628) (lf 3187075)) (node (node (lf 1269787) (lf 855771897110446112) (lf 1269787) (lf 1269787)) (lf 13758931077) (lf 1144046262788374734) (lf 128655075131446)) (node (lf 11208532131) (lf 13893198023) (lf 3514795) (lf 7822338307344378200092))) (node (node (node (lf 4630585349) (lf 7896161328929044070458) (lf 4630585349) (lf 4630585349)) (lf 1351104630041640972) (lf 69825498701915) (lf 3359067)) (node (node (lf 2214731785) (lf 5903624713299868942348) (lf 2214731785) (lf 2214731785)) (lf 12819325083) (lf 108203214782563847118798886) (lf 15436144742)) (node (node (lf 18143888236565) (lf 972881980096708670) (lf 18143888236565) (lf 18143888236565)) (lf 127008023044291) (lf 1007735) (lf 123159530176596)) (node (lf 99517145063557) (lf 5839151123) (lf 3195157) (lf 8412724196293774934056))) (node (node (node (lf 188423) (lf 9371999934020294885434) (lf 188423) (lf 188423)) (lf 7449600047) (lf 140202833862815) (lf 3506533)) (node (node (lf 10134659219) (lf 738667311682322444) (lf 10134659219) (lf 10134659219)) (lf 105015911309471) (lf 13282196226605860044840) (lf 100066832859176)) (node (lf 4228128799) (lf 99740291233317385788735498) (lf 8523800663) (lf 15033368672)) (node (lf 127005875298467) (lf 48934106488855) (lf 3260711) (lf 8265060178308352278580))) (node (node (node (lf 106507) (lf 1053958869091172436) (lf 106507) (lf 106507)) (lf 1499299) (lf 12986944728738600517664) (lf 3342703)) (node (node (lf 810733704834072708) (lf 7969885233938512265236) (lf 810733704834072708) (lf 810733704834072708)) (lf 5033746499) (lf 69826438324327) (lf 119858847760436)) (node (lf 14966579351) (lf 12249052438445024641036) (lf 14093884496544902529086) (lf 7527082315773431414812)) (node (lf 26940786647049) (lf 66526963769431) (lf 3391803) (lf 8412553067204515938358)))) (node (node (node (node (lf 1335429) (lf 8486511180285328752694) (lf 1335429) (lf 1335429)) (lf 90068884478223274941366282) (lf 6241869909) (lf 3375437)) (node (node (lf 647215) (lf 720652914045222924) (lf 647215) (lf 647215)) (lf 450601) (lf 1876164) (lf 3416479)) (node (node (lf 85232590831888008332066826) (lf 792723701350400036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8412670172895966150788) (lf 62129856913489) (lf 116560715481146)) (node (lf 1368227) (lf 16040714439) (lf 3260681) (lf 954848890963263516))) (node (node (node (lf 9463472261) (lf 8265105217603160948794) (lf 9463472261) (lf 9463472261)) (lf 97318390243469) (lf 69825498701855) (lf 3162463)) (node (node (lf 5436219409) (lf 6493920523659648335884) (lf 5436219409) (lf 5436219409)) (lf 1532061) (lf 15503769766) (lf 1035927976698888199)) (node (lf 10478164982626875818004) (lf 14564253833) (lf 1007699) (lf 14228062292)) (node (lf 8412526037914533249156) (lf 102762974726248130400632900) (lf 3293463) (lf 7822239236948668891180))) (node (node (node (lf 1237127) (lf 981896877006602316) (lf 1237127) (lf 1237127)) (lf 97318390276241) (lf 140202699612367) (lf 3228009)) (node (node (lf 1237139) (lf 7969849200743446724620) (lf 1237139) (lf 1237139)) (lf 139650796044470) (lf 58830516477995) (lf 131952670539816)) (node (lf 6375596059) (lf 129207314784459) (lf 8121147481) (lf 15301804132)) (node (lf 1035927981061849222) (lf 103367511432038939215151174) (lf 3195179) (lf 8265123228703135580212))) (node (node (node (lf 1155085) (lf 1008926171352268890) (lf 1155085) (lf 1155085)) (lf 1482805) (lf 15101313240) (lf 3359091)) (node (node (lf 1237015) (lf 8781623037976501747732) (lf 1237015) (lf 1237015)) (lf 111063963566275) (lf 132507192090855) (lf 128654940913716)) (node (lf 6509830173) (lf 13758922892) (lf 17114710238) (lf 810733702887145500)) (node (lf 57727112224777) (lf 123709622509781) (lf 3350935) (lf 8265060179407863906358))))) (node (node (node (node (node (lf 155653) (lf 8265096208204882935862) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 1794139) (lf 3195205)) (node (node (lf 95118293049477) (lf 1053965466160939104) (lf 95118293049477) (lf 95118293049477)) (lf 1499191) (lf 6913040483) (lf 3375481)) (node (node (lf 84023517546408279781031942) (lf 7305631313796454940698) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11953868503918561476612) (lf 140203907735759) (lf 112162400469046)) (node (lf 123156108132508) (lf 7449747535) (lf 3162371) (lf 8264961085922410414108))) (node (node (node (lf 1597587) (lf 9371972910223507357750) (lf 1597587) (lf 1597587)) (lf 1053944578930204834) (lf 6510321693) (lf 3391829)) (node (node (lf 1302663) (lf 1071961172771455038) (lf 1302663) (lf 1302663)) (lf 1531963) (lf 57731273482311) (lf 3359103)) (node (node (lf 120407194820755) (lf 792726999885283370) (lf 120407194820755) (lf 120407194820755)) (lf 12027736550504384708614) (lf 1657386792662138928) (lf 12483231802)) (node (lf 55528894341157) (lf 12396644407632502292496) (lf 3244301) (lf 1026906485001322524))) (node (node (node (lf 11074117765) (lf 1008908579166224442) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 123710025195727) (lf 3408225)) (node (node (lf 11879456905) (lf 666609716033650700) (lf 11879456905) (lf 11879456905)) (lf 1564735) (lf 66528037642343) (lf 116558702215196)) (node (lf 86322065875085) (lf 118760544960648) (lf 958549) (lf 14362280022)) (node (lf 88858040197222780681601030) (lf 118761551593620) (lf 3490077) (lf 1035922480349102124))) (node (node (node (lf 1188959098322862084) (lf 8855473095452583051340) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 131953275011216) (lf 9371954918370892693662) (lf 3441003)) (node (node (lf 46732801187861) (lf 7010483405318030360596) (lf 46732801187861) (lf 46732801187861)) (lf 516129) (lf 15973834954) (lf 11543707692)) (node (lf 10805829783) (lf 1053962173398221003) (lf 1007707) (lf 139653681234026)) (node (lf 57727112241189) (lf 122060287959238) (lf 3522861) (lf 9371999930721760002100)))) (node (node (node (node (lf 286731) (lf 8265105215404137693238) (lf 286731) (lf 286731)) (lf 792726454291169416) (lf 104576584816600607743361050) (lf 3227975)) (node (node (lf 918828892453707908) (lf 1080990362460094566) (lf 918828892453707908) (lf 918828892453707908)) (lf 34638307581975) (lf 57731139264581) (lf 3473785)) (node (node (lf 963870385950048390) (lf 7969849208440028119066) (lf 963870385950048390) (lf 963870385950048390)) (lf 15369543875) (lf 140203773452495) (lf 123157516910646)) (node (lf 2617548835) (lf 6375989319) (lf 3318163) (lf 819740902141902876))) (node (node (node (lf 872488965) (lf 1144014369366933558) (lf 872488965) (lf 872488965)) (lf 26941055131661) (lf 1826911) (lf 3490135)) (node (node (lf 1187857) (lf 855758702970912776) (lf 1187857) (lf 1187857)) (lf 11585104751532957843482) (lf 57731273252903) (lf 3506559)) (node (node (lf 981886983818403986) (lf 882809987549134910) (lf 981886983818403986) (lf 981886983818403986)) (lf 15503777987) (lf 16175186096) (lf 13691191372)) (node (lf 99517145063587) (lf 6107603027) (lf 3260687) (lf 1144000075715772444))) (node (node (node (lf 13221798021) (lf 8855473085556978401338) (lf 13221798021) (lf 13221798021)) (lf 7449468971) (lf 140202833862871) (lf 3391845)) (node (node (lf 1543675923) (lf 8781316788803793485836) (lf 1543675923) (lf 1543675923)) (lf 8523341855) (lf 13282196226605860044900) (lf 10469965852)) (node (lf 1302559) (lf 58829979623499) (lf 8121147479) (lf 139652607492186)) (node (lf 88859811120685952352403462) (lf 52232775721043) (lf 3195173) (lf 837768494790950964))) (node (node (node (lf 11342520453) (lf 1008922872817385556) (lf 11342520453) (lf 11342520453)) (lf 1482915) (lf 53332690018337) (lf 3244399)) (node (node (lf 117108525670533) (lf 7969849205141493235732) (lf 117108525670533) (lf 117108525670533)) (lf 1597507) (lf 62129856929895) (lf 112162266251316)) (node (lf 12819095707) (lf 44535388921869) (lf 2089087) (lf 6715389547731715719196)) (node (lf 2751782921) (lf 1777753) (lf 3309873) (lf 7822257256844736544822)))) (node (node (node (node (lf 548899) (lf 8486484158687564480566) (lf 548899) (lf 548899)) (lf 96768365985928) (lf 122060489179290) (lf 3162443)) (node (node (lf 385035) (lf 1144046255204139120) (lf 385035) (lf 385035)) (lf 104465886920854) (lf 13134604255219359170596) (lf 3219847)) (node (node (lf 32437673631771) (lf 8781505950983259668512) (lf 32437673631771) (lf 32437673631771)) (lf 15369674949) (lf 1144046262788341966) (lf 131953610063926)) (node (lf 11476967587) (lf 14966972619) (lf 3178761) (lf 8265060165114212745244))) (node (node (node (lf 4630618117) (lf 8043735281518988918842) (lf 4630618117) (lf 4630618117)) (lf 1351106279510409228) (lf 53332690034719) (lf 3391835)) (node (node (lf 3288473609) (lf 6051198665889813790732) (lf 3288473609) (lf 3288473609)) (lf 105015911211163) (lf 131407143297191) (lf 15435874315)) (node (node (lf 18143888236557) (lf 999903577860980798) (lf 18143888236557) (lf 18143888236557)) (lf 8486466157489704943750) (lf 974947) (lf 125358553464916)) (node (lf 125906229469349) (lf 1744981) (lf 3162391) (lf 9371972902526925963304))) (node (node (node (lf 319495) (lf 1144016568390189114) (lf 319495) (lf 319495)) (lf 1450033) (lf 122610245099727) (lf 3359079)) (node (node (lf 10403094675) (lf 765688909446594572) (lf 10403094675) (lf 10403094675)) (lf 140200551866551) (lf 13282196226605860028456) (lf 112161460944936)) (node (lf 6375612447) (lf 120410416455883) (lf 8523800631) (lf 139653010145376)) (node (lf 819747502366670982) (lf 52232641470535) (lf 3309863) (lf 8265096207105371308084))) (node (node (node (lf 221195) (lf 9371999948313946046548) (lf 221195) (lf 221195)) (lf 1499283) (lf 12986944728738600452128) (lf 3408241)) (node (node (lf 954848892909928580) (lf 909808493958610964) (lf 954848892909928580) (lf 954848892909928580)) (lf 13356277955) (lf 110621361578709332567834702) (lf 123157382692916)) (node (lf 14966841503) (lf 13758972100) (lf 14093884496544902398014) (lf 7822230220953321111580)) (node (lf 57727649128485) (lf 66526963769429) (lf 3506491) (lf 837769594302578742)))) (node (node (node (node (lf 1597573) (lf 1008906380142968886) (lf 1597573) (lf 1597573)) (lf 90068884532267569981440010) (lf 6241869901) (lf 3178833)) (node (node (lf 81605370723245044590002182) (lf 720652914447876108) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 991287) (lf 1876132) (lf 3441021)) (node (node (lf 85232590957989897410068490) (lf 7305766427282834440228) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1630279) (lf 62129856913457) (lf 119859250413626)) (node (lf 1400995) (lf 16040845519) (lf 3293449) (lf 981870488727535644))) (node (node (node (lf 10000343173) (lf 8265123232001670463546) (lf 10000343173) (lf 10000343173)) (lf 11879686285) (lf 69825364451415) (lf 3277151)) (node (node (lf 9731940489) (lf 7010429357724455305228) (lf 9731940489) (lf 9731940489)) (lf 1482925) (lf 130857387475110) (lf 131949449314311)) (node (lf 10478164982626875817996) (lf 14564237449) (lf 811091) (lf 139652204838996)) (node (lf 8412526040113556504708) (lf 102762974726248130400632852) (lf 3326231) (lf 8486322023603420708908))) (node (node (node (lf 1368199) (lf 1008918474770874444) (lf 1368199) (lf 1368199)) (lf 132503030833321) (lf 140202699612319) (lf 3309929)) (node (node (lf 1269907) (lf 855760901994168332) (lf 1269907) (lf 1269907)) (lf 139650796044446) (lf 13355992209000575549514) (lf 11275272232)) (node (lf 4228112407) (lf 129207314800843) (lf 8121032793) (lf 139653278580836)) (node (lf 1384489) (lf 103367511432038389123694614) (lf 3244331) (lf 1008905280631341108))) (node (node (node (lf 42334217805837) (lf 1026940569861783642) (lf 42334217805837) (lf 42334217805837)) (lf 3557072917) (lf 123709958062240) (lf 3391859)) (node (node (lf 10256632915856606773254) (lf 5903651740395191353366) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1613893) (lf 140203907735787) (lf 131953475846196)) (node (lf 10625756950164884652048) (lf 1695823) (lf 17114710206) (lf 9371756723147742019612)) (node (lf 3288670217) (lf 14564384981) (lf 3408193) (lf 8412634131997808754742))))) (node (node (node (node (node (lf 286725) (lf 8412670160794827784246) (lf 286725) (lf 286725)) (lf 92919941079177) (lf 52232909840411) (lf 3227973)) (node (node (lf 112710479093893) (lf 1144037459111116896) (lf 112710479093893) (lf 112710479093893)) (lf 4228309031) (lf 7181475939) (lf 3408249)) (node (node (lf 118209782210711) (lf 7969714100451206758426) (lf 118209782210711) (lf 118209782210711)) (lf 11953940561512599404548) (lf 140203773485287) (lf 116560447045686)) (node (lf 123156108132496) (lf 5302214727) (lf 3187075) (lf 8412535038512355262492))) (node (node (node (lf 1597603) (lf 8855473083357955145782) (lf 1597603) (lf 1597603)) (lf 128655344099490) (lf 6241820749) (lf 3424597)) (node (node (lf 1695879) (lf 5460866824533992112136) (lf 1695879) (lf 1695879)) (lf 34638576050203) (lf 61029942616135) (lf 3383707)) (node (node (lf 837756402579759250) (lf 855777394668585002) (lf 837756402579759250) (lf 837756402579759250)) (lf 12027736550504854511622) (lf 1657386792259289136) (lf 139650460008506)) (node (lf 55528357404677) (lf 12396716465226540220432) (lf 3162383) (lf 8855473069064303984668))) (node (node (node (lf 13221601413) (lf 8486529196882861523002) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 140202833862875) (lf 3490145)) (node (node (lf 11879587985) (lf 7969660049559096819724) (lf 11879587985) (lf 11879587985)) (lf 4228341815) (lf 66527500754985) (lf 125354795368476)) (node (lf 10537361549) (lf 14497136776) (lf 958517) (lf 139652339056726)) (node (lf 88859811084653856798556166) (lf 14295793812) (lf 3522845) (lf 1144008871808794668))) (node (node (node (lf 9740061023700435124228) (lf 1035940072535146572) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 131953274978448) (lf 9371950412022486253726) (lf 3457387)) (node (node (lf 10182836931262867980292) (lf 7969741118750436147220) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228259873) (lf 15973834922) (lf 139649520484396)) (node (lf 12819112095) (lf 1053962173398212802) (lf 1007675) (lf 16107110512)) (node (lf 3288670247) (lf 122060287959190) (lf 3178801) (lf 1080962874669400116)))) (node (node (node (node (lf 548875) (lf 8486466144289054965814) (lf 548875) (lf 548875)) (lf 96768366002340) (lf 122610245001371) (lf 3260743)) (node (node (lf 385041) (lf 1144040757646000230) (lf 385041) (lf 385041)) (lf 12819292327) (lf 55531981545509) (lf 3506553)) (node (node (lf 963870386419851398) (lf 855768598575562778) (lf 963870386419851398) (lf 963870386419851398)) (lf 14295867589) (lf 1144046262788374758) (lf 125356540198966)) (node (lf 2885984291) (lf 7449731143) (lf 3350935) (lf 837755300651417628))) (node (node (node (lf 1409359877) (lf 8043699252721969889338) (lf 1409359877) (lf 1409359877)) (lf 24741897609229) (lf 53332690034775) (lf 3277145)) (node (node (lf 1140957193) (lf 5534689831825006821388) (lf 1140957193) (lf 1140957193)) (lf 1414197357163397146) (lf 61029808136231) (lf 12080701492)) (node (node (lf 981886983952621714) (lf 891817186803892286) (lf 981886983952621714) (lf 981886983952621714)) (lf 15503843527) (lf 1974448) (lf 117661971955796)) (node (lf 125905424130211) (lf 6107619411) (lf 3293455) (lf 8412490009113151242280))) (node (node (node (lf 7231862348606289805445) (lf 1035930176930496570) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 123710025162911) (lf 3424613)) (node (node (lf 1812111379) (lf 7010456379322219577356) (lf 1812111379) (lf 1812111379)) (lf 69823216705591) (lf 13282160193960349040680) (lf 139648446742556)) (node (lf 2214846491) (lf 99739700883462732043010058) (lf 8121147447) (lf 125359358771296)) (node (lf 127004935774371) (lf 52232775721031) (lf 3162407) (lf 9371783757939645825076))) (node (node (node (lf 11342585993) (lf 1026937271326900308) (lf 11342585993) (lf 11342585993)) (lf 1482899) (lf 53332689952801) (lf 3285391)) (node (node (lf 117110136348821) (lf 855765300040679444) (lf 117110136348821) (lf 117110136348821)) (lf 4765294659) (lf 69826572574827) (lf 116560312827956)) (node (lf 14966579355) (lf 42336231399437) (lf 69826438225983) (lf 774704905868115996)) (node (lf 7046766631) (lf 53332287348821) (lf 3326257) (lf 8043618185729653817398)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884782378696758) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 58827831877675) (lf 14698496154) (lf 3195211)) (node (node (lf 385055) (lf 666609718516678668) (lf 385055) (lf 385055)) (lf 450613) (lf 13134604253569890156580) (lf 3375485)) (node (node (lf 50031738724379) (lf 7010510435711887654948) (lf 50031738724379) (lf 50031738724379)) (lf 14295801989) (lf 1144045712696983758) (lf 12214796342)) (node (lf 1351843) (lf 16040714443) (lf 3211529) (lf 918820093944234012))) (node (node (node (lf 4630683653) (lf 8265096210403906191418) (lf 4630683653) (lf 4630683653)) (lf 97318390292645) (lf 69825498701911) (lf 3473755)) (node (node (lf 5435957257) (lf 6124985642184786214924) (lf 5435957257) (lf 5435957257)) (lf 1532085) (lf 15973802182) (lf 983047)) (node (lf 15944730714125) (lf 14564253893) (lf 974931) (lf 126458065109076)) (node (lf 6641602578041397330052) (lf 51132995625029) (lf 3227927) (lf 1080956277599633448))) (node (node (node (lf 581639) (lf 8265096220299510841420) (lf 581639) (lf 581639)) (lf 7583703085) (lf 140202699612375) (lf 3457383)) (node (node (lf 1220755) (lf 792710507210866700) (lf 1220755) (lf 1220755)) (lf 140200551833759) (lf 1925227) (lf 125355600674856)) (node (lf 2080595991) (lf 120410282221763) (lf 7986798679) (lf 126459138850916)) (node (lf 1035920284480454790) (lf 65427317907527) (lf 3326247) (lf 954862085102796852))) (node (node (node (lf 352267) (lf 1144030862041350228) (lf 352267) (lf 352267)) (lf 1532067) (lf 12986944727638820388896) (lf 3457393)) (node (node (lf 954862087519248530) (lf 7969903248337021779988) (lf 954862087519248530) (lf 954862087519248530)) (lf 13624713411) (lf 110620845065368920025317422) (lf 125356405981236)) (node (lf 1318945) (lf 112713499443340) (lf 14093884496544365527102) (lf 8043591149838238384156)) (node (lf 2751766537) (lf 1549291054346977364) (lf 3522875) (lf 9371783759039157452854)))) (node (node (node (node (lf 1204359) (lf 8486529194683838267446) (lf 1204359) (lf 1204359)) (lf 102266125508770) (lf 6241869853) (lf 3211601)) (node (node (lf 1187975) (lf 855760903269236748) (lf 1187975) (lf 1187975)) (lf 434217) (lf 15369535652) (lf 3473789)) (node (node (lf 120407194837147) (lf 855774096133701668) (lf 120407194837147) (lf 120407194837147)) (lf 56630687883331) (lf 62129856716849) (lf 125356808634426)) (node (lf 1351717) (lf 62128917192783) (lf 3326217) (lf 1008892086491807772))) (node (node (node (lf 11074084997) (lf 8412697184591615311930) (lf 11074084997) (lf 11074084997)) (lf 792728653582860428) (lf 105784551419033653416149022) (lf 3318163)) (node (node (lf 10805715085) (lf 7231790286609372577804) (lf 10805715085) (lf 10805715085)) (lf 1482909) (lf 130857387475110) (lf 98966515908636)) (node (lf 10478164982626875768844) (lf 14497136836) (lf 13651140118578578866258) (lf 123159664394326)) (node (lf 1368103) (lf 102762974726246480931749908) (lf 3162395) (lf 9371765739143089799212))) (node (node (node (lf 1630343) (lf 8486529206778466173004) (lf 1630343) (lf 1630343)) (lf 132503030800529) (lf 140202699579599) (lf 3342697)) (node (node (lf 1220629) (lf 7969669061156398088212) (lf 1220629) (lf 1220629)) (lf 139650796011678) (lf 13355992209000575549482) (lf 98967589650476)) (node (lf 6375596055) (lf 129207314768067) (lf 13872496543863466164312) (lf 15436021862)) (node (lf 26940786663461) (lf 122610110881943) (lf 3309867) (lf 9371954894725486215220))) (node (node (node (lf 81000834017446539126980612) (lf 1035947769116541018) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1482917) (lf 15101313184) (lf 3473779)) (node (node (lf 10256777031044682629126) (lf 855766399552307222) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 55531042021443) (lf 132507192090831) (lf 12080578612)) (node (lf 123705863954589) (lf 5436465227) (lf 17114579134) (lf 7527091322972686172188)) (node (lf 7046832169) (lf 15101272279) (lf 3522881) (lf 8486421108292781178934))))) (node (node (node (node (node (lf 548869) (lf 8486457137089800208438) (lf 548869) (lf 548869)) (lf 97318121824393) (lf 104576584825608357357961290) (lf 3162439)) (node (node (lf 774704907479523460) (lf 1035953266674679908) (lf 774704907479523460) (lf 774704907479523460)) (lf 4228309015) (lf 7181492323) (lf 3424633)) (node (node (lf 819742003734659206) (lf 720660609754202138) (lf 819742003734659206) (lf 819742003734659206)) (lf 13758931139) (lf 131407411994831) (lf 117659958689846)) (node (lf 123156108116112) (lf 6375989323) (lf 3195139) (lf 8486322014807327686684))) (node (node (node (lf 873787397950718084) (lf 1035927977907241014) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 6241820701) (lf 3490133)) (node (node (lf 1695903) (lf 7969660047360073564168) (lf 1695903) (lf 1695903)) (lf 1414197357364863018) (lf 61029942616103) (lf 3408255)) (node (node (lf 981871590655615122) (lf 8781505956480817807402) (lf 981871590655615122) (lf 981871590655615122)) (lf 98531217821735768159698950) (lf 1974510) (lf 119860458373196)) (node (lf 88255274378863047984037892) (lf 12396716473473078771728) (lf 3211535) (lf 1035913684256079900))) (node (node (node (lf 11074183301) (lf 8855464078357723643962) (lf 11074183301) (lf 11074183301)) (lf 3154468903) (lf 123710025195679) (lf 3514795)) (node (node (lf 792721505079361672) (lf 8191020978444014092300) (lf 792721505079361672) (lf 792721505079361672)) (lf 8523341883) (lf 66528037642341) (lf 126454307012636)) (node (lf 88521223348365) (lf 14497120392) (lf 8523817079) (lf 126458467762266)) (node (lf 88859811120682653817520134) (lf 118761551593620) (lf 3244321) (lf 7822257255745224917044))) (node (node (node (lf 1188972292462395396) (lf 1080976068808933452) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1499317) (lf 1843297) (lf 3539307)) (node (node (lf 117108525670547) (lf 7969786154746709934100) (lf 117108525670547) (lf 117108525670547)) (lf 401441) (lf 15772237994) (lf 100067638165556)) (node (lf 14966595743) (lf 1679437) (lf 1007709) (lf 17046683768)) (node (lf 26940786663433) (lf 118761685827734) (lf 3211569) (lf 1144013269855305780)))) (node (node (node (node (lf 286739) (lf 963870383869182006) (lf 286739) (lf 286739)) (lf 92919873962120) (lf 14899962058) (lf 3293511)) (node (node (lf 647185) (lf 1080992561483350122) (lf 647185) (lf 647185)) (lf 12282290327) (lf 57731139018789) (lf 3539321)) (node (node (lf 7896026205551422750854) (lf 7231979448788838760480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 15369609413) (lf 1080995317913796814) (lf 126456051843126)) (node (lf 2886000675) (lf 7449862223) (lf 3482023) (lf 9371783744745506291740))) (node (node (node (lf 2483101701) (lf 9371864826031473524794) (lf 2483101701) (lf 2483101701)) (lf 26941055082509) (lf 53332690034767) (lf 3342681)) (node (node (lf 5435957261) (lf 5682263784414951669772) (lf 5435957261) (lf 5435957261)) (lf 12819325099) (lf 108203214782563847118798918) (lf 12214919222)) (node (node (lf 1286173) (lf 104460584615998) (lf 1286173) (lf 1286173)) (lf 15503909063) (lf 974965) (lf 119860995244116)) (node (lf 95119098552453) (lf 5839151171) (lf 3326223) (lf 9371909852132142661672))) (node (node (node (lf 73735) (lf 1053944575440011322) (lf 73735) (lf 73735)) (lf 7449468967) (lf 140202833862863) (lf 3457381)) (node (node (lf 1812127763) (lf 7010483400919983849484) (lf 1812127763) (lf 1812127763)) (lf 96114251522628260181950494) (lf 13282196222757368004648) (lf 98967321215016)) (node (lf 2214846487) (lf 99740291179273090748661770) (lf 8523800679) (lf 126458870415456)) (node (lf 127005875314855) (lf 52232775720983) (lf 3227943) (lf 7822338320538517733428))) (node (node (node (lf 756683911430455428) (lf 1035944470581657684) (lf 756683911430455428) (lf 756683911430455428)) (lf 1532087) (lf 53332287299617) (lf 3309935)) (node (node (lf 117110136283269) (lf 7969876226739257507860) (lf 117110136283269) (lf 117110136283269)) (lf 5033730115) (lf 69826572574823) (lf 117659824472116)) (node (lf 12819095703) (lf 44535388872717) (lf 14093884496544902529118) (lf 6862999529118679597084)) (node (lf 57727112241161) (lf 66526426882133) (lf 3359035) (lf 8264979114614571089974)))) (node (node (node (node (lf 1204357) (lf 8412724203990356328502) (lf 1204357) (lf 1204357)) (lf 90067113590792198824411146) (lf 6510321755) (lf 3244363)) (node (node (lf 647199) (lf 666609718919331852) (lf 647199) (lf 647199)) (lf 8120623157) (lf 13134604255219358924836) (lf 3391869)) (node (node (lf 85231410240267290920763402) (lf 765702103586127908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 15369543813) (lf 1974385) (lf 139650191573046)) (node (lf 11476983971) (lf 14966972615) (lf 3227913) (lf 8265096193911231774748))) (node (node (node (lf 4630814725) (lf 9371900854828492554298) (lf 4630814725) (lf 4630814725)) (lf 11611234469) (lf 53332690001951) (lf 3490139)) (node (node (lf 5436088337) (lf 6272559594774731063308) (lf 5436088337) (lf 5436088337)) (lf 1532077) (lf 15973802150) (lf 1106040)) (node (lf 18143888187405) (lf 13356277897) (lf 1007715) (lf 128657088397396)) (node (lf 8412490009117514285188) (lf 48933972254741) (lf 3277079) (lf 6863008545114027376684))) (node (node (node (lf 1122439) (lf 954875279242330188) (lf 1122439) (lf 1122439)) (lf 91882494582086001678942224) (lf 122610245099679) (lf 3178857)) (node (node (lf 10403111059) (lf 7231979437793722482700) (lf 10403111059) (lf 10403111059)) (lf 105015844192414) (lf 61030076604459) (lf 126455112319016)) (node (lf 4228112411) (lf 129206375243971) (lf 7986798647) (lf 128658162139236)) (node (lf 1035927981128999046) (lf 52232641372183) (lf 3162411) (lf 9371900851529957670964))) (node (node (node (lf 614411) (lf 1035945570093285462) (lf 614411) (lf 614411)) (lf 1532051) (lf 123710025179297) (lf 3482023)) (node (node (lf 954862087519248516) (lf 972858889278717972) (lf 954862087519248516) (lf 954862087519248516)) (lf 13624729795) (lf 110621361578709332299202606) (lf 126455917625396)) (node (lf 6509830175) (lf 13758972044) (lf 140203773386943) (lf 8264952078723155656732)) (node (lf 7046766629) (lf 1549304248956297302) (lf 3244351) (lf 7822338321638029361206)))) (node (node (node (node (lf 1335431) (lf 8855464076158700388406) (lf 1335431) (lf 1335431)) (lf 128654404575394) (lf 6510321749) (lf 3244369)) (node (node (lf 1302673) (lf 882782501033508876) (lf 1302673) (lf 1302673)) (lf 991285) (lf 15369535652) (lf 3506557)) (node (node (lf 120407060603027) (lf 7231979452087373643814) (lf 120407060603027) (lf 120407060603027)) (lf 12027664488512300269574) (lf 62129454063665) (lf 126456320278586)) (node (lf 55528357404707) (lf 62128917192781) (lf 3178765) (lf 8486529180390187106332))) (node (node (node (lf 13221568645) (lf 981886981401952314) (lf 13221568645) (lf 13221568645)) (lf 3288719403) (lf 105785658228184424395685918) (lf 3342687)) (node (node (lf 11879456909) (lf 7305577262904345001996) (lf 11879456909) (lf 11879456909)) (lf 1417373) (lf 62129454243941) (lf 100066027552796)) (node (lf 88521223397525) (lf 118760544960648) (lf 991349) (lf 125358687682646)) (node (lf 56628003282983) (lf 14497259716) (lf 3195163) (lf 9371783753541599313964))) (node (node (node (lf 1122313) (lf 8855464088253328293964) (lf 1122313) (lf 1122313)) (lf 97318323159184) (lf 140202699579551) (lf 3359083)) (node (node (lf 46731190509587) (lf 7010456383720266088468) (lf 46731190509587) (lf 46731190509587)) (lf 1144019321196298398) (lf 13355992207350703931434) (lf 100067101294636)) (node (lf 6375858207) (lf 981897982156300482) (lf 1040507) (lf 139653412798566)) (node (lf 2751782949) (lf 119311441649815) (lf 3391789) (lf 1026919679140855860))) (node (node (node (lf 112709673787525) (lf 8855473106447699329120) (lf 112709673787525) (lf 112709673787525)) (lf 1482901) (lf 123709958062240) (lf 3506547)) (node (node (lf 10256777044238822162438) (lf 6125039693076896153626) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 55531042086981) (lf 140203907735783) (lf 139650057355316)) (node (lf 123705863938193) (lf 5436465223) (lf 140203706269886) (lf 7822239228152575868956)) (node (lf 57727649128457) (lf 15101272277) (lf 3547567) (lf 7896161326730020814902))))))
set_option maxRecDepth 524288 in
private def p18822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72e02981ca838b014c0e241c980a60722081c051020503f602880fc81ff014407f410180a2040207dc05101f50d3603b834c877b150c1de43bb8a860eea10dc07504350d4603b83508adf157c2b742a78aca0a9a204c563081119be2b18940855b159415642ab8aca0aaa154c56505510ee62a183b88ae3157c2b845758abe15d224bc541092d12462a084908927150424946298d1218a2326c6890c9919a634c86968bbf1a642ef46598d021962323c6911361184e34886688bff1a4430945fd8bfe17f22fac5ff0be9178e2ff85e28b8b17fc2e246458c8e1912313c6470c4d170e32385c28ccb19dc33246558cee1952327c6770c9d19b635286788cbf1a9432f46538d4a194a2fcc5f90ce119762fc865c8c7f17e431f462f8bf218ba310c5f90c4118f631e866e8cb718f432d463b8cda18ea316c66d0c59180e34986028b971a4c2e545698d4215a234ec69f0ad11a5e34b85688d2b1a542b4469b8d3a15a233fc69b0ad114f633f853c8cfb19f429e46798cf214f24e6c0531399262e0678051131510b62b1842c8ae7157c2b9406f80ae01ba4a1c05b1285074e02d81d283b3016c0ec41d580b607520ebc05b03ad041e02c8106821b0164086410f80b2043a085c0590215042602c8108926f016c49b49dd86f602a24edc05902c6041a4bbc47703050cce02e83328bef059c23245cf85121742167c24d02ae0a944bb82cf0b9e1a042fb4861807a21822dec6910b792766011831893af058c05449d5804a0c624e8c191036d16ae19783e6813716ac04d458d8b1a01f22dac399015116a606180a88b4b013c04d804f0b4a16a434886810b2616d403089d101f5274e28e83a493a3076c14181d2939f181c2c949cd848e25da4e5c42912911856349861480cb013c04d85a50d22164c032800512f1265604d899501f9272614882de938f016c05449c382ae01cc4e140438086022a4e2c28b0ba1270e067828b0bdd2706015807c936702cc1c289b293370df4027899a937f013c19049bd81361694348861b0749018e027800700c516be2d7809a9377011404349b9809e03f24dbc2f506c926d623680ba936707fc2c4c04f0b11162e1eb838b0b160c924d8c5a5013501a6027806892f325e40e2467b8d3219ec29e4999809e0784017806092e725cc0344983809e018a4a8c46d074d174e04f856d09ee145c13245d1809e161c31e85d30386003c00289828b0f013c2cd85b91331005600a809b0ba2161a2eec63d0bb9184602c817107ba0422302c6810c09169e2fc86108b1b163404d40e58b4e026a05dc09b074e25442d2402d805a013c058813100c602ec0724217854a085a216c417075a10b420449af80ea085a4d6c6a70be31a642f845c7932e171a2e6c0bf0472173239bc19704491b2637c873701c61b224d5c5690d0a1a6434b45918b22189a319c6990c651a8e4cb85da8d0f1a2434345ad8b5a026a315c62b0c8e1aaa311c6990c4515ce2a884350ae516c60b582de828f02f40a345958d4a1a8c4b440bb8b621a4c2ca406f818201ba01cc0bb0071175e34885d693531a042e749a78b8e165e34085968bdf014404d89950205179e35285ee8bb317642f382568b431a4c2d0497592ea095a4a4c53d0ad2252433c49a5933a15ca4d1c53f12d226762b489490d4525c649e86488b9b010c043459f80a626722c6c5a50d22167a01cc039010d162e308809b0b1a16ba2c2c5cd0ba616142c585930c1e25c2305c5a90135162604d85a50b5216142c485930c1625c64b8806493431a04305499f8ba618f4307499d831e07124cdc2f106410c9e17883d7064d07ee02880b303f6026c2d285a90b0a16242c985b51333018400180fa8bcf1a4c2f349939326026a4cbc6810b6926562da86810b51264e2d5896101f517ae2c585ea92e3001c1904147828e25c22d9c6910b652646028802f0162263e0308973813625cc2c9498d82d60b6a4bfc97f0b99262e0aa80fa93131a442e6498780ae01ba2dfc6930b7d261604f82da8c0f1a4430345d18d26169a2dbc5b70cda17424c1c0fb00c226062d9897f8d22164a4bec58b0ba525ee35386618d3219824bcc5d30136162c2d64977831e070a096c0d7025925d604d85e512e71a442d249718082021a4b7c05b0322074a33ac5230b1f163c33a496d8a8e15c449fc93f0ab915ee27f857a8d1b0c341df45918b221a324b5c115027125a62a3863692cf05cc16d48678ad211cc433869692cb0654013494f8aa615ca433c6990c8518de2af85728c4b1a2431245f38c6e191c2f946318d4a18c2300c0c504bd160e18180150c021a442c1486386b20dca11bc193046e0872430c05701860824037485f85ee253a42ec85d10be12fc263886490bf219c260886290bb218442f84c310b9258e30689618cda16da052c0a5004d257e2a0849712bb15a432686890d35256e0608163030125662938957873602a231cc6910c71061e06880f28307061c04f818292ab031413149538c0e2546348861a929f0e441af494d8366127a4a5c41b0ac60d2c203c4070ad218c44a4c6a50d29251e0cb821c928b1a14325c6990c9517862b485e10cee1a72205c56308360d2c2054943896624da4a0c417081124fe341893d8d4a1a8a49dc2550a4924e62b282c5054d24de0cb81d8926b105c2b1842d075a101a2aec53f0ab9) (ReplayFast.packedGroup 6 0x2232361c6c30832109439346c38e5e10743614239817e08e4131486590de0bfc4324ae388de0e9a0c3c18b049a070a01dc03b030d2b860b680f6815f02bc1c1807092d710744b5493f8a8e24fc2b74a8189c22a0256fc197043d0c1601b848f06092b762bc82da93f303144fc818094cf06440ec40bb848602e428f80ba8c2f12b430b4a33831628ca23aca6708e9049e2068126846f0abc11b4adb8506297a56cc15d15af0f5c07e4ad5842a24e2257c4ef095d167e123859e93ff07844ff4a3383ba2b1a4ccc419146505ee0bd899895a709344e24ad1829e22b2567c5b301f52b362a3856e95970d642714a83858e25a250fc1551505125e0d184968b97004c0028a1e899f072c2db8102852f017402d84b88353062c304860f0b9625f432d81a9038e0a5c2674ac9840e261c00c81d280c716643068063063d2b1e120869e8b0b16140e24ac5844a0adc10f4ac38316185e12781c48ba7174c30f4303869a0c0c302861695831b2c55fc29f0d792af617a835e8237101408d4abb82aa033c0814141817a05040434ab9813a0bd40248026956f103442f4ab5828603da559c44b07f211e2558c69b0cca136a31ac6650c69288e5118376955f0d2426d4aad8dea1b140718732955701640544aa98e1e13043864aa789fe15e2552c5490ab92a8e24284909543151c2ae4317890a198c26d430b86160c5c01349d9802e27624bfc97f00c12a7e20f8543059a0a9a54ec4830a82252254dca6708e114f629e8a998c4e0ee249ac34b12692a5e2748570952b0fe41e0491d91b608b448e4a93890a124a519c3ab0775288624282150696137a290c69b0b1e14824cec6750d35240634d864f092123ae33284dc91c70e1451048d9842a28cc26e48cf933a15c2153c565054d04ce0988132826b23ac09a88d8826304c44718135119d04ce0998900952317d41544a47889611ea2c8c5910775237e52383b8919b14fc2ae86850c9619a429b84928267237c09b88cc826304c409988ba951f065c0ea4a8d930203ea545c19104060752544c55f09e219a43538a78854f085434a85e7054d18ce319864308e12a1e23b8462950b12b41924a83819e2652540c41106c929fe126815f0c1529f6234843e94f705ac159812494f3153c2b84a77818a29d60b280a894e70314538c167015129be11a819304391a0e0b282d68b2b16543414495890a1252536c36b06d222f250dca1b063d29ae05e88c2939f0dfc4e783248bb3135c2ec4a6989660762533c6450d39299606580cf115d26560288994843308fc0c682290431298e1c684a5064129860b480d7021d297e0b582b305ad2976159821c924f0854276892694b7120c24946ab8c8a1aaa338c2c90ce103de069812481eb03dc00b80f494b313b42b84a57861a0f1a331c4910c9a198a292c69b0b1e149252ac359027d294e18683c48a77188c32584910a760ee2528c69b0cca137a527c359082929361ff83be949710ac2084a498776291e313869c85570b1c1554a4586b2103a521c121082129061898498947f17142b44a3d8c06187251dc0eb078928e62818a3788fa05f60bf817d015128d617d83729467199434d4a3187fe11e22e0c5e70b8126ae4d5855c945f13ec2934a2d80ee01d4515413b82f204ea515c48509bd28a61ca850e8b630acc2d84a2780a6183c4d0897d0c16002c0e24a25817a02a233ec4b10caa19f2511c36306ca0bd41bc45a18b421822510c2f1143f0c844e7c9cf00c1033602883d7019a258c0814a1d806202cc0ff80609437273c4c14a1981ae276a229c453081d285e0b480d7024913d628c84a509e9285614380fa9427036c13481249423056c14580fa827f1104207407d81a6058409f8124806702bc019836f00f9283e2ad84d0941b103c09445d9845206342ec499f933e273210dc247031e0a94145821a94170ff423c4a09879e040a503c3fd140b112c23c4a03818a06024bfc97f0389176e01780668437176c10d4a018a0615e24ffc18b133225fc0e149fd889615f24fdc171020d27e615f825e93ef0ae416d49d780b2275a4fac17305ad27ce1528157022d27c60b9895693df0fec34649ed85da0c7a4f5c4fd015127a61e4810893cf00f403749e5838a278e009832093c30e6c4f049a78482129c28d84f4933f267c192417b934e05ea4f0c5770a25171e144898a832b06540db446b88d60f3c0bd85c701f9277e1eb810293870a0c16b49c185e60cca352c1950375176e35285da937f12ac4dcc2ed064126ce2fe856893630a7c37d49a5861a0dca2ecc23f0bb208624d1c95d09292646255832492f316cc4c5496d85460b5a4a8c57705b9253e03089811315250622585788d4b26a44e646a1838625f42cd80608ba7165c03045a580b616922c6c38f0ba501c6038858c8d3f014c4bc46998abe269234bc0771365161602a85848d27053c4c842cf80a60b3a10bc075042d0e1e1c08950864f09344e140cd870e0c9a016c0cd00591a462af89a28d13053c4dc468186fe26fa33cc071138119de2af896c8ce3157c4a74061809e0182033c04f00cd137e2b084de89bb158426e44db8ac2136a24ac5410929045e03981168387014c0e1407d80e201f210cc075043104660398118823701cc08d432380aa0c8a190c05506410d3e03b834e863f015418f432580aa0c920e3c053038d)) (q (ReplayFast.packedGroup 6 0x24a248ac915091e247a4edc9db002e01ba5eec19703a52f6e06182649757035c5d54a2787220bdc199465d894e2b0c2ea865d099906a625581a906411d4e5138321001a004c34f46cd8ea605e43664bd9888a10425ebc44308f1275602589d503752f561be83a497a7012c0dd4bd188462a6a5e7c1b309352f3626388cd8a822334299853109252f2e1ae840e97932c2c4b88a5a978f012c5d345f38be61022475c54111d5274e05c89d2978b013c4c741b5836a0ad410e496f840a25ba182c36906090e161c282f1063d049e06b81269787055407e49df82ba277a288c4e10a212f0627d84e4977f02cc0304bbd8b32260a336c5650cd916462c8855c958b066c56241b9896607520dbc1b9057606da420c55f10812ec62af8bb08fbf15143ef458d84a216320d4c1f70351264e028899282f702c40bd4a1b9302019a031c06312c21a2400880031435287e0398a1e9777150433441ad893206b418542e984aa0ba21a9c353081d2ee6222847c88e305e421184708b2b16545504bb78142144259ec41916791c9e2a3872688f710ac23d4bb5858e1c0236dc40f082a114c0b680a88d9f1b6c14f86ce855708541554bb3888210425d8c5650ac22142420c5630aca21025d7c4f909c91ede16482c70f6d2eb616382a8823f047c2084bab82d204225d4c0a104bd2e9e17a802690ef032c07e47d58a8a1f52393c72710ed2e961eb8a1e9747214c162882a97432d7c20a411d823a10425cfc21d09cd2e76135826d004d2e661388b989737028428a4b9984e6009a5cbc02701ce0f025cac76716e30a7c37f4815907e24e440a4afd858a1c9236dcafd0df91b3e15086ce85331c5414c86da90132dc440446d185360a8436847f385920b1c3f948598a8e21625c9c2c716152e461f389fb07c521de2a78876971f027c16e4b8d8f86068c3f04b8b890a136a3cbc5470d4e1e5a1a1c32f07fa0d0a5c4caa709fe113c595852896f30ff45bc4b8788962a9a5c2c3fd0901290e2208a4296c72d8c34a48598aa2154c40748578d4e15c220dc8590832106c42b485990d2109442c4a39947215e231ac4bf09d62c82205c63508151cfe1f8873e9707147c4ba4b498ac2106c5a44b8187f60f025bfc1ab0362009a5bec1cf065612e25bdc29b0e112de6197833c964315043348695164219cc32f8523045213725bbc0b90a3a09144ba4b7589fe149a24ac5410ac212525b9c25d0a5125162ae894515251cf61f7873c96e30a6c39c4b0f961e137624284dc96df153c34c495d8ac2257455148eb8d3612144754b6d80ba16d2090c1210829125624a867e96a30bfc5a84b6b8c6219225b4c52d10c20d025b3c32905f128d61a48a3496cb09544ce4b638c6210225b0c2550a4515be33486a70add15d633486a70ae92d7e1c9836096bb140c2934b5b865e0d125acc32f097119be1d5866e96af14d446f4b558a9a15244034879883e106443c4afd853a1b6a14ac29515f92d4e1a9837296a30ea446f4b4f882e21a25a6c51109692d2e37983f10ddd09d613a8277004d0a5614f82950e292d2634a863108152cf62b18b3c968f0de401c83409603108c58048558046006c07847d9808202fc043479d8fb221e420e879c8fb3105c211879a8cc7121442a84c10cc51dd63ba8777083a1f623bac41708461dd25a2c9450ab926ae29f89aa827701ec09d41ad835a126a42dc85b0f2a10843ce485b8852108c42d47d1968a1f442148776968b10842118770967f011c1e2497b89e221544bd8a78953321544bd8b3e8ca32a643284b4388fa05d4174448b891625225a0c2ff11bd2cfe278854f0add2cf61d588de96770bfc29d4b3987e6205a59bc4e90a512cd61eb88c69593030c5644b338cb6183a598c41f0f052cbe28a852691bf150c46f4b2d883e1e72595c25d01512a5e0bc86f280ff01fc57f4855890e13c426d4797952e149a3c9c4e90a4d125632684948f231e4c42a879108421e5a42ac423085221523c9c425083e109c3c94b298f3210a442b4b2786161262592c25b0a592c8e1ca851496431584242849392ba124a558c561090a2ac258fc55108761a623efc53f0a821f7a03ec07d08f51ed614e87b4963b154c16485709637073c25d43bd877a189e3138650861f0c3c24f4b19947e04f258bc483097e240258ac54f09de15ba589c24d0b9d26f605c89bc8c8318c432049b393660ba2588c4ed0ced2c3e33286a90ae12c3614f88528fab14fc2a187d4961713bc53c4b0982c20602583c17908e92c162af86690d0a2a82581c6850ab929462a08a508e5b0fc43964b0182f204e257fc31106f12bf637e829b0dcd29462b0848514a11f8e2af85610fc52bee1f986fc88d7054c2354af9816a2b8a540c395150112be2a784ae80c702d403145cf83d6173a53fc05314fd29f61c08a7c939f02d44e740cd82ba033227ac38d09e9046e0ac811a941305745044a85871a2a12543c167150d28560ad8a14842f092410b4387816e0e1a093c16d024d27260b789c894b712fc52d495182e6254233cc0ad0cf12bde1b082f507892bd6256858495e704842094af180e601d41564aef87f60efa2e5c5cb038d2bb64c0898295d7080c4b745858b9616120efc18b03be070a574c4550821211626384c310892b9e14f86e8892b0bfc24a4ae5853e1dea09ac13512151c9e2aa854b0aa2) (q (ReplayFast.packedGroup 6 0x7740c5824106fe02e41cd8395118e230403b825f1162054c11e8ac684bf01dc1bf805504be183c4d0897d0c16070c0ae8159050622b450c88ae84bf0bc4190823d895623220e8c197032208f4461837f00aa23240d481d11161085e08788ac83a3065c0c8823d0186271c46188b700ea016c5ed8517056e25645ae88c705b60e1c45d862104922f9a0d3c383119506260c888b30c12065c4648337093a300c4e388bd006e0ce445b818904be089c0d385c90bae07440b281611176085c45741d19186231401288b108de1ec423f844d08a205cc19987b3056e22ec0e88c2084bf06440cb88b30c12232419b849d1806097c45b88b3117208f411486028c13065c45b819d018622e411e8229066e232424e8c030c0707cc3d645e98182030c2a9c8b109970b9c45c448f93e22cd218ec191040a0752165c2e1117506de176837f017606a445c80b90a3e06dc18f82cb072a23045ea8a3d06090b2e060805713ae02a44568167166906de247803705da182430183051182169c2ce860f0cb607b445280bb03520e5445c851f036e13320f6c0b500c106de25588b500b6169c2ce89a106fe015405c8a1d0aa6229406080a9029605943058243117506a603788c5067622f4176837f10c222cc601803703ee06a445a8207093a1b5205dc06f118a0cec45e82ed119605dc28c88b910c206dc459406f80de02ea0dbc1f7059502ee18d83eb067901be060805706fe015401f81b7001a0bc4460806f0bd20e540f6831d0152052c0b38165118e22ec23480bb1172267c2dd855b0c5e0fda0f6c0c106fe0c941e889d7115901be01f831b119605dc25288b90ab601bc10384bb0eb906de31688cb094a298c28c860f0cb6283c2ad81db03da07dc26588b5116612240c881b68c5b03041bf85e9063e0f441e688ad118e058c1cd8aaa8bd3030402b837f0c1a26844b0861f0c5a267c45c85e90cd5267e060805714e629dc05489d7118e22ec0b088ad14ca0a1c4ef462d8c1a18b41cd88c7079a11a42ad83f68cd702e428f83a68bd311a453888c68bc7231419d88bc8aa701dc4608075116e05dc25588cb116a138439b82b715bd0b2e2528c0314c62ccc2664231872212ea0f2c1e50a3a02e40ce824f095a0e3444a88970ea630c42f4861f0cd6095c4e983a709ee0b2c21c84210ad21a642f185510aa6267c1184c31895a0e344d089a90642004c30b4af58172093c0f38af4982b0dfc461469f8a36129c0f4824100a606240058013000a063c45b821f044a089c1598257115e17a44d0859714c6018445f88a5182a231c1c781590d3d305602e839702e602a446180c107062ddc0a688b0934f269c5afc383118528ce14182dc945b164c5f0469f84821a7c519818f116608de11b88b692ff129c60a8001001625fa4e8c07706fa01924e2c069114917964e288ac89eb23240bbc1fd02ed10de17288ba82ef1294122851d01720dfc02a8895112e05dc190860f1342196c31e861f099a134427a84f713a60e9c2108bbb0d2a1a9c32f8a2d0c160b2c21c896882ef147412280b9094a0dfc02a800d02ee0c9430789a10cb618f430f860b09a213dc4e983a7059610e4210869082ef003428e8245017212941bf8055112a05dc30f866b0c16274c1d384f7084210dc2a882cb0d3105de17688bd0026001c006851d048a02e42f28257044e12941bf8055112a225c2cb89a90cb201840e284cd09a2229445a8489007e27444598229116e2b7c26a84f50bf2184c2d7861b13a60e9c2108177086e0fc454d49d1840a27422f2c4a5048a147405c837f0bd217942f689a10c261884531832509ea13dc4e983a705d60bc421a84d506ce23045af88c6985f0b9c4584c2d83da2322615c519118530a615782bf0439309e12e852c984b01ac1a34c23856a0a52610c2c9058e1fc23dbc7b70f7a0b143df4afd95fa2e8a60fcc1f03ad2e8e5da87168fe71fcc5d148238536208a351c2170d462aea60fca67042523ce26089aa8dd71cac1b6c29f0dd50da61b488f306da230a1b4c36f06d223022e9c0b50ba62f52443c399037212cc012833290cb21944434c1d829e0f440804ae386fe2b8a60dc44f140130661b48bd509ae305e30e8615069d2f561b48bd4982b093c0f7806498270e3c3494c1189f212da092c0db0249303e0bc896a981b0ffc2404c0b86262bba604c2fb15dd2ac62a08ab0980f0b1c4674211839e0842602c3ff0d1924e62f38938960f108c5834c039166123c45e4c018046247e20a891f081d2d165a28aa2965b2cb43cc499d8a7e130c4ce4bff87fa1106220847881ff0a7c37a40cb819603fa5fec18b03c2071a5fdc1d904152406241890088bb11745004bf9820e00840ec4a9394e6149a166c5530abe0b34467497194b225c45494bf78a0a13925fac3c117e71054570840e8a7714ec5814bf18a0a12d2045c29f0de50106020808a94e70e6c539445f88be15f25f7c505096d2fb61ff83188f3f131c3cf4285952a0fe4024c049077d034e069841083930a140e44beb8d962fa614d86be97932f243b341c9849a072257ac38d15e902b6056806097cf054405b85ae97cb150c213866897c7131c4ae4929805e24a25f0c1ff00d128360b582b314192f7e0cd821c925307c4030491f82da049248dc1710219086e45d88ad115e22d410d88b6922b2454255891b091e) (ReplayFast.packedGroup 6 0x7e4030894f0b26166c14185b30cb607643448ad909420f3c45f88c5066a300c61584cc89a72bac1688a6e89a301cc50f85a5079e00c44628335117912a602e80a88873093c0f7837b072e0e4427b88c71186230405a89d108720e9a251c16502e622c460988c6891f0734301401f832e22dc0c888b3003e128c25981e1091e22fa251c197116e064445983c9004a007c24e88bf07ae0f4446388c5073627c42bb89af150e031a24ec39906650f7612588cb047e22e40f089ae86e307bc25585ca869b0e4c46341f78186081c4c388c9007a00fc24e803f007a300c459820703ee1b52167c8b104370a44096411986fe00bc0f6859d0c42166c32d85930c26181c05a8119119614642528a63074e0e9426689cf13360bb421088c106e20e4c30c88c70cbe10d427984f7049628aa08cc0a706fe00bc0f685930bfe16f430383950736230446382f113360e141eb83d3094212a425183c9115a225444b810917f22eac0648291115e22ec0ab84050232272c1a64205915a078e14882ca83bf146446441c9840e13d445c41a980de30ba0c4c1f7119101be464800f00de22fc0c481a9040a178c45941b7850e22b20d4c8c9031206dc46281c900df01bc0c4c1db1192279c0fb88b280df003c0378163031222e410389f883130624007406f801e030403788c702ce0e5c4e3418989a60b2a037c1a9115a062400784d31176232c2b6842b036e23141e7806e8313003c1cc81a9031206e20d4c00f09a622ec05dc207158d01be0db800f09a616041f287ae801f01bc462800f01730ce445f400f80de23141ee88c7067622f405d88b51192030425582ed07160c844d0861f001e22b44eb8395118623040d488b90172147c5ea400f916a078c0ed88c9095601bc462833b117a0bb41ee88c707160c84307897d0c1a258414481c7001e277a037c8c30176078c0ed88b51192030402b806f117e0e640ef88b7048e063c05489d702ce05940b088ad118e22ec457821b079e0a2c2db82cf09aa12842b58514817702ec19d88c511920cdc0e4c8c300de22fa05dc8c9116a232c253824f03c6076c28d80bb118a1a8c10488b90ab6134432b89890c2607240e285ed11761a7c26a89a68177232419c88c3017622fa28dcc2b1191078e45a88c901821804465851b117221844c388b3007e078c6018c2b0cb9146e32c88bf1192146c0f489e7066e1a8e4598c030cb9180645a86011172196445f83990182015c50480a88cb323240f481b7118a01bc46141b79192279c4618339116606dc45f4601919218044618339035222fa300c8b50cb20a0c4628057119229cc46380c10c02089c46181a9117e0e640ef8a770b52275c45b88bb02c222b40c788af079e1a8a32cc8c500ae232453988c713b622b41e78601044e230c0d488bf0732077c53b85a9116e22ec0b0818f05161a8c45744d38cb203044c381db040a22cc46484d3117e178e46181b7836e01bc2f14659919200fc45e803d1166134c0fb88bf036e230a269c0570182059405488c30732232c28c8397118e0dec55588b903fa02e44de855b08d20e9c30f865909a6283c250831d066e300a555c057018205940548399040e149c5ed4a0982ca0b2a0efc3990182015c53a88bb0152275c126816702c222b4463828b14ca28242dc897d03be22cc5558ac785c222e2555c209046a1802504ca09137b0ce446245b58956129c45f85b5119517b605c88c2899f0b94458400b82b60144145800b0c1617bc4d4800f0395002e004800b099d16de0e585b7157517ae28e89bc82a3053c0a88257915a0a4445d41e180ea12cc45f8055119202ac050809f03c2229406085a9118622c445c837f0a3e08fc11481f312ea095c0a985ed118e188406b8ae31189078646480ab005e07e403085930b3607842f588b9047e08a412b8a3d8a3e230a0f0c8c303c20dfc1c188bf0966232a0f0c0c51162230c055809f0b66181c01784a100ea078445f89cf0d020f240088a3d012a092412588bb1196298445683d701f6231c141895094c30a440864a3d809e1a4c32388ad029a054445788bb052229820f0c0c51162230c01781ed094206742c9859b0b3a262432d862103c222d425988cb119207e428c84cd15f2300c350c335118907860c6824703c207120fac0c3114a00bc46180ab013e02641be837f07020e0c46088bf118e232c1f08a27021a12cc14181f50d4222d24d7c0c3114a00bc06288b1118602ac0a789af116a28f41be837f0332230445f81d503b2289c0ed8283079201844c08100947b02ac06188a5018a22c44d788b500ea28f40ea81d903b61a4c1248a71851a22ea51ec0ab0186229406288b1135e066445a49af829e091c2e7496d847e08a44b689ae943b1294464421787920f5c10b4a1982ba05640a988ad115e286445849c58bd202ac4e249d38c0e16cc4e982830522040445649d3928624dc45f84a106491b66464851f04a605d4063806d03fa1b624dac3811369267e5f088c892af173c45a47b38f6607f446447b39186030c45c806d1192147c36cc52d0db11ec626a82248b53015c2d447ad85a604b617188ba824f049c20682b9025918b603a82490c15184617188b08c0700644c343dd80ae03040b38339117e230c46489570175035e0a5814f029a22b445783dd01ae04222e4c6111189097e0b8810883bb)))) (q (q (ReplayFast.packedGroup 6 0xe0c128860a82c3079c5df414b917e287445f82ed06fe0c844d0861f03be0e1a067c393001616a41a040b18b4e22f405180b1117e0dfc57182ed13da145c28e8321079a232c25088c713c210da058c46f0162231c1c080b98cd62322058c46f119219ac1c180b1119502de05188c106d20df41d140b180ba0b9445d86d913e1024e1cc8065801616a2031c0a3116a22fc0c586170baa188403788b103be2b8a00fc0b11305003e03a822912e9003600582450b5222e2005c8c300160e042c0400b9186028c00f88b50296225c031800f11620194452800b012622ec0b7816b02e622b453288c708da003446283cf08d6265407e824f0b7618bc31f83f707ea29f45f2854710ad003603288a5001a02e2049c00f0c21002e46180a3001a22fc00f88b500e6024c457816902d605b445688bb118e002c1e789bc80cb230c051801f116a01940398001001222bc0b4816b115a22ec5768a1080cb230c0518063003e22d40a588c903de019412688bb02de05ac45688af016b01a42c985b30b8d003e46180a3003e22d40a5800f02c6059445288ad162622ea051c0b5016e028a031c4a1001a22fc461801f116a029c06788a500de22c419b8339119222f446284a708de232c031800d117e230c00f88b500a6052c0b08a27079205c404d86470c76186c1d1836710be100c22b843d118d05c600688bf05ee007c45a824d048e22ec45b816b02e62a020b0c8c3003e22d4029814b11820da417783a30c3e187430d86050c2a191c182834f048e090445984d5116e22e40c98235043d033e067801f116a09340e081bf117606e426840cf8942007c45a8161118a23240f782cb0002033a0b0c00d117e007c45a814b014e0cd446488bd03de0e3c01888cb178a018e03a807700e622dc46088af144e13840b5845f0a290036461801f116a0dfc00688ad02de058c45d88b1049a02dc03188a5047a1614059c1ef1191018e461837f001a22b40b488af00e6052c00f88b500a6058c45880b702de22ec126809b0c76182c4d08171118e029c4da851700c623141e68a7d064a2a142b584a10a26232a006c8c306fe007c45a814b016622c405b800d07ae231c0b9816d117622bc532824d051601cc4c94063867623244df88bc801b230c05988b1016e0dfc0b088bb02d622bc50f81fd118602cc4588161117605cc463846d06fe02dc03188a5001a231400f88b50296029c1278247119622dc19d8325117a18344d0863b0c3e10fc1d183a70ad60da428b851083fb007c11e88b482c3230c05988b106fe02dc00f88b5049a08f400540b391860dfc00f88b5001e05840b38165114a22bc46388bb016a0f5c193400d91860dfc00f88b507a20034458800f02c2059445288af117602d4193400d87a2230c1bf801f116a014c0a58897016e11bc05985bb132e169c310862f063e0c9454283a315c60fd41fb800d084a182c120899c8167007c45a8c1d03fa02ca165c01f116a07bc16588c700d2164c2cb85b314fe22ec0b7816b115a22bc1e78a651785033e00f88b500a6052c4c78073115e05a40b580ce871f07bc127897e8597007c45a814b02e205cc4568ad31175033e2f288ba81670a2c45d401f819e02cc2d9838f1172081c00f88bb0c22058c0db84ca814722c403788a4803f02cc2d982cb019e052c0b7816b03fa22b453288bf014603f4465801f14d10e3e17382e11162059445d41fd829605bc0b58173115a299456b88c68167033c2c980b3071e2292059c8c9019e07f405988b90406176c45940b381662f82165c0cf091e22942698203117223240598a2d019e134c10188b905060b2a269c48f114a0a0c0fe88b3005e019c2c985b309a222ec14185b30c22132e0b1816109950b2e2d982cb09a305bc0b584cb89e622b2251c06f0aa5123e067838f80de13dc45840cf8a36033c03784cb116106e64b0859900d1033e45688a5019e123c45640cf9162059445d8167118e0584457819903aa074c0dc84a10506232c4c5838f04a216e4067863d0166128a247c8a503fa02c424788cb03720644459802f00c2164c2d9812d029605ac00f8a6501f9123e45280b103fa052c5af848f09a20004001802f132622cc122824b025a22e426988b689a307f424780b10296134403080091519134602781fd029602c4247894f131e22bc128816b117507f60fe838a8313076c0e98191031107f646481f703fa22e20c4c18911650e2e1c588c884c3098445c438b840222920dcc1d5037222fc0e982830942052c2b688c70716146c45683d709a1146e0b781630a351606463856d82e615b2265c1f7099515b60b3851b825a22c2268c1010b76169c05d44a38b1a22e205dc3d70649028e0ed80bb02ca028c45840bb917602ec25144cd8b2616cc50a44a3914a22ec128812d116205840b388af118e0e3c251802f1166080c06780b31171128e0b08a6503b6286c50a40a382d622bc03984f7114a028c26884a3099913de10384ca89a305cc463838f02d622bc0398a650296229405880a3174a134445f40a381462322247c283013e074c5ee81d7032222dc4598075049613d4251848f114913d614388ba89e7262c45744cd832222ca067c0cf00e6052c14389928147029c04f80a3114a02341258251048a22dc45d88b9032e29d40b7816b02e622c445688af14ca231c26988b3005e) (ReplayFast.packedGroup 6 0x57c12b40a5809e01dc122837b0bd62f14536802905e60292087c05f118e0e040518a8b116600bc06483990722232c46088c903f2146403085d30b3a22f431083a708d21a8202fc3970192017a072c51f1191032600589c700232a2c459802f018a22c446180ab000e03240eb893703b6004445b8061119626bc2ce81df115a18841c389fb118d032646480c51162032410d88ac819302ac54588b303f201a42c985b3018a22c414189af131622dc45782e3151e065c45d825914b9017e45c805f183e0b84538401f805e02ac00f8061116207c406288b88177001c00583c907a222b4148810e8137079c2f6859700d1023e1418106811b001c00589e8803b08044644007800e092a00bc39b0aee2a1a003c08f117e03644568051000e01cc0aa809b117202342f684a1002e162c4634017811e22fc60a80bb119606dc45d8577003a002c011801701920a0c13a82de8193026c45c85ed02d1026e04d88b501b222b40aa8007001603f406485a90b9e2292064c0bb11960364456815500e6023c45f8051000e0dec1ca839b0b5e230446385a705e20f5c18f408d81b222b404d88b50512023c45f8c151172023445d85ed0176232c06c88ad02aa01cc04788bf000e03242f783d7118e14b44f0408d8bda02ec465809b116a0364456815500e6023c45f8051000e008400581c901ca0c9c10f81170b7e18541e483d707a222dc15188c7118a023411284d509c2230417883510806118423b84ce817703f406c88ad013622d4144808f117e0e3406c88ad02aa001c03980510b5e169c2d6897d013622d425681be813703f403980d9115a055400380510176072404d8961019200840ec828301f5072604781c88177008405d827303a505a606c88ad02aa01cc00380c9132502ee46181cf03fa03f425080d9115a0554039808f117e0144003837f02d216bc46585a7017625444634117811e22fc06c88ad00e6055406480070bde0f4446283d7118e014407285bf05ca045c458812f12ed087e04788bf01b222b403981550192001c2f783d1118a0f5c463805101ca16fc4f9812f05ca25dc45841fd917606de04788bf182a036407e88ad02aa01cc02880070192026c4b081b701f5023e04781fd036e22ea0fec08f0506008c00b801d001609d416b41e1801602a20d3c0310146174c1d288c106ce2ada058c2b3116d023e06c88ad00a2001c064808f06f60e5c1c88399118e230446188cb02ba01dc05185af0bde18841e788c5066a22f4464851917a9023e10f89610b3202c4452808f116a069c45c85ed133d069e0fe8b5f03c1023e05888a5043e25842cc85b912fa001c0b082af1172023c0fe40b1843e16ec310806f066e0ce445888c3118a02c445c81fd0126069a157c00701660016002806082c3079c0b08005800a070a10fc0d9115a087c0aa824b81b622ba10fc0d9115a032407d41fd81b222b400380c9003a002c05485a90156031445288b1029e03ec4c9896100022ef20f0c1fd119506de06c81b6823712cc0ec833305060f2455d408d86f60324010839907360e5445f88c71182101408d82f10119072e00581e903de22e42d488a48393305445f41bf93c6072a0b4c38d03b607244528a1d0b1103f605188c2811b0d4415187b0800f001c06c88ac800f06fc10f88cb004205a413981d90a0e14140f088bf012a0324003800b15b203f446383c907a2118c462847703ed001e00581bf043e232c010816904e6076428381d303b6141425081e1117e02640468023002e16ec4b085a70b320c8405d8325000e0bc417688c707920f4403088c1117a119423188c5114a10345278bed12de126a124c1a91149087e12888bb03c206fc0b48021001609cc0ec8bf105b907860b481fd03c2232a0fec02104e629a20f0c01d001607844608391015205a4010824b048a22dc45c827303a60964611821c83c309cc1a481bf02d2008453484e2837f05a40df88cb049622dc39b8251055e22ea081c21f020506fe0b480c9004206fc1cc839b072a22fc46388c103c2076414181fd115a0f5c4ef821f92c60e120fec02102d207840ec829111762b1410f41e18046005c00e8275037e142c250839511820e6c4638399117e05a406480210016089445b824911760b7c4e48283019b033445641bf82d2008c00b801d0042002c05481bf044a22dc11f88b903fa07844598b9915d507f6287825d03a906fe00e8023002e09d20b4c8b5049a091c45d88b7055e22d4005824d117609cc16b40b7870623041b480b709ae0bbc60b412d894e093c0f781c50baa18842fc8438802300bc0ed80a3001623240df8061138e164c062825d04b2181c2d98639116204b445681f7002205a44d78513116e251c3d68936825b22c40fe812c843f092445b41fd80160a444a88b8f118e15ac1c0815308da10fc1e48a6083ef22c4005814f142a03ec45d828318460b5a0e0c15b0b2e0144051862d116e164c303800b00120044323824d048622d445c81f7114a05a45478a8b03b622cc46481bf138e0b8c06288b0837f0e6408c88be82d312842598681117d04060ad8051014605c40dc85930b2e181c2d9810101f60f24004801102d2232c44388bf06fe1a0431684a1151e22da0dcc0a3130505c60ad8051014600040038003005e03ec45985bb132e2a2c2d384a10d0222fc25988cb02d3)) (q (ReplayFast.packedGroup 6 0xf445a801d1312007c14189cd116e18e4006800f018a22c44618053079202ac00288a514de22cc0c589ff030e07d404a824f1176232c4c285770ad6231c236843e807b007c006800f018a0b3a00fc00b000e041a00ec00d000a2294007801d116a164c00f88b3051e2baa00ec593000a22940f58013938a0032007c053002622fc1f088c707be231400288a51172003c45a809b0c3e230c1c084690171004e45c800f116a090400288a503ce014c1e4801d0b26181c4c4823d038a004c191401d800a229445c803d001f22e4005800703c6041a006c0070016007445f805b001e0e5c463815d115a042402d801d117e003c1cb88c702ba00344564053800e002c084403d916a079c2f68068801f007402988be801b230c01e801d117e003c45a800d000a22941ef83e1118a231c234809b0c3e02e202dc03d003a22fc02e800d001e22d41208005114a17b4027800b00b6182c03b88c1072202a202dc005114a0034007809b1169015e0a788b080a7002c254403d803a22fc02e800b13b90076461800d001e22d41208005114a079c2f6837f047a1612007c8c300b600341298005114a002c46481ff0152007405288bf02ee232c007839b072a076446388c10506045c10283d702060e140018062803b232400e832d117d0076250837b000a2294006851f001605dc465839b072a231c460899b1342187c335838708ce0614458400d9172232400288a5001a128400e8057001a002c25384ab11962db445f400d801a1ac414b800d800a2294100800d1196002c029803d1169014e029800d0016271c19684b480c7169c2ce81ec80a70014452805300af22d40648a8b1166015c45f810f1185015e00288a50232230a029c00d1196002c01ec0a9049e0014452837b01fa161445f83970722230c46388c10a322744096815902be063c45788bb116e0acc537818b1165003600288a50016230c05480a306f60e641ca839b117e2304463899b00ee183c4d0897d001a0074471802f11662a2c45a8a7f0b3e08dc45d401d800a22940f781f9116a2a2c459400d91860014452839511820e6445f899b0b4e1674307897d134201dc1cd88c706f6028c285800d116a00f400e8060807b00144528003005e22cc5758283051e0332006c005114a002c53f8371146622ea002c00b00ae003446580050bd206a445c80530a0202a2002c03d117e232403788b100c622d42558005014202ac06181cb1172230c0b4824106fe023c5688752800b00f445f88c900c622d4255800d119601bc45880570016019400288b9029a230c05488c106fe0e6c17888c70642254c1c34005916a00f44648057001607a4054800511850196464851700a628f445c405380a60992031c03d117e014c464806f1162015c00581d7151e075418e8151116e22cc03180a91186074403285170a3e0982032c06f1162003446588c30736231c0518075007a22fc02a8053136a08fc5d488b880c701d401e88bf00aa232405580c31172230c11f822903e60dfc5c1403d801a232c04988b90f660034465839900ae0782006c0531192015c003800d0942129c25288b5117e2a3c45b88c301460e0c28c8063116600f40c8802705d60bcc17b88bd18322302031c8c9001a129445f84a7116a128402980630c120752031c8c900a6003425084a5117e230c25388b5151e22dc03788b100160cdc19c88bd118a11bc05b8391138d0036461800d118a018c45f88c902ee22e428c80a300de22c419d88bd011a052c4d088c70c3e033c032400d81ae1acc03188bf11921464051838d00aa01bc4588ae30c3e18844d08321064a0bc41e683d11182231c4568127072600342d740d780c622fc46481771172030c28c80a3071a13a403788b1001612ec4e380d7117a0cec4628ae30c3e2684190832505e20f341a688c081af018c45f84e90976232400581771172030c4e38519014601bc458808d02962684463861f072601965ea88c080c7018c19680631192230c28c806f11620e5c463846d0f2621fc19c847e80c70194251405381fa06a445c82091166081c45a818b0186076c464806f1162015c003800b0b520dec0298095049e093412388c3119622ec45b8093029a0e6c2da88bf1182231c178846d06421834307863b12fa071c1418217087e10f42b584050b6222ba029c8c9001606a445c85a906f6081c45a81db00de22c402988cb01260e6c45f88c70956054c3a940539192002c0d488b90b520dec10388b500a6082445981db00de22c42538ac3135206dc3058153118e035c1cb88c300c623120dbc8c9116a129c27480770d6608c4460416984820dfc255866b0c3e26844d489e4829b0e542d441279162002c0a9814d118e049c457408f80de22c4003846d08de1724463408d86fe26e2002c8bf116a001445981dd11962bd412440058482028c1bd81e511960e541cd88c1118e001411e8752800b001c005815302ba22c4456806f011a22941c2860f0b4e25f42ce808f0009003e465839511820e6c46382f100ee0154051837b112a225c0de8191032e22cc45b823f02d2003c2d6860b0a3e17744d08219063e0c8426c83d507a619f20b4c1171431029645c851f0bda0e641c888cb118202940c88197116622dc0f985d8814b0e444608397118e0e6446585ed000e07640ea81db022e0294124411782ba) (q (ReplayFast.packedGroup 6 0x1f2454187dc829f2c042e08bac829b0444525412b8336089206dc0db0255052e2a685471021028e2a780a2828b0d54600413986fe27b2097c56b0e4d04b62a1853c824f15144d941198ac22c8208bc38316ed043e2b08634820f1b4414c410381e2012407a4101954e27d42bd40fd8aca26ca07dc42105fe0fcc29d4031883e00c2008c483002212fc313802e81cb0c6c1f140d7882a05141bb40cf8d5611c2066c5e7055103262a488f2818f116450040c3868e27041a240bb8a86292205cc53f160902de20e811516c502d617086748167109459d40b181c6109c09c40ad815a222c278888e815b13b42778888814b223444984eb1121028e24384f10961027636d835b0152026e22b811c813301ec21485e10465025e28284e2812b2a4c296409387ce03445c840918aca19ea047c455148900461f68010811b0b1c2b9407784e609c45934075889e142c2bc406f92d21a9c2f882a880d30e4c4db40658032008407940638d8e1cd407186f680c31594334405f85ae15f202dc67f0a6e124202bca3f12d5014e14f87dc809f105c218863308110116223811c807b009410e403187e626aa017c2ff092100a629a8531084e2922003c00711aa234411488d2803f007c3a8873907da1d0a00fc01f0e7a1cc200fc3f30e59007644c889b1631005e2c980ac802704441528415069225ea008c3a905fe10941dc400f86b2139a006cb2d084e108c435400b90f22d3c435400997460b2457e4007800e248c1168918800f08bc1158916800b01145d340038a1a144c1ca84e68003003c456801709ea005c141800b116a004c00788ad000a22940018001001a02ac003801115d622cc01783dd00c222dc2c981970b66002453281f6802300140018010802f002c45a800f115a00144528001001a02ac0038017117208fc12188b7117623240cb8be10012164c4bc88ae802f002c45a8001001e22b400680171176007445b83dd11660a34575401d802e22ec00588b50026003c4568005114a00340558007032e0024457894f005200bc4598203046a06d200bc00d1186002c45a8013001e22b400288a50002026404a80ab04a205c446580610b260704567400b8026003c4568005114a000c4588001012a0034055800700160904127824d048e22e446188cb117622dc144858712fa005c45782b314f629bc09788b302f60afc5fe846d0442128446382db09f6278200bc00f115a00340098005114a02ac05a4013800a0e2a001c001001a031445c8241048622d445d80030002003406288b9048622ec11f88b7048a232c12088b50132025400788ad003a22fc009859313a60f2405d83d7118a005c463401d8002090c45d823f116e09144658241116a0a344a14011818e0032000c001012e003c456800d0156001445288c312ae305445f8005114a0e041c188c7119612cc02f40018022007445a800100070a340c44001801e22b400180570022007445a828d000100266148a7a8003003453581750006004c2ce86210b36196c2c985d7001e22b40aa88af02ba004400e88b50002007c45c80ab0016225444b8a5f116e00244598a670942232428f866b141e0e942108a9a801306344b640038022007445a8001003e22e400788ad001a02ac00288a5009e263c0148003006200bc4c988bd11660a0c0314001801e22b400680ab000a2294005807500e602440008009116e22bc03082b30b2616cc4e180fa803b003c4568c2d003a22cc0c5803d0b26262414481c2807b00744598005114a00bc616803c803b014c45c8c2d0022003c456800d000a2294005805b003a05540ae814f115e231c4588a6b0026164c2ce89890c42019445f8af5119625442bb828305b627340584065801a003c456814f116229ac0ae88c702aa22bc616809d000a22940038065117a03940d3406580960bcc4b2401d985a0074006405b801e22b400680ab000a229403a8073012222dc4578adb0ba1014e00788ad001a02ac00288a5018a22c40a785ce803f003c456800d018a22c40a7801d81560014452804f12e5004600788ad001a02ac00288a51176056c00888b501662b4a008c00f115a0014452800d003a22e406288b1002222ec0558aeb116600bc00f869300c20024266401f800a229457588b3005e003400788ad1186056c055804f03b62f7445b862d0b2e06e200ec011000a229400e81f103ce014c45981911169007600680ab000a2294027800f115a22ec0ad801d0c1626a43238593003e22d41458160803f004400788ad1176056c00288a5009e0034055801d0c8e164c00f88bd00b600a401788b300c70644006809d000a229400381d90942009c5d382f3118222fc34b88c880b7003c45688bb02b60014452804f001a02ac00e898e803f00144528031003d007600888bb001e22b403a8001001222dc00e88b30326014c266801e80a7001445281db03ce074c45a401f801a02ac00280611149007645d8005114a002400788ad02b600340558287003d004645d801d002222d201ec00d0156018200fc0fb130224a2008c01100120004141800f115a056c00680ab000a229454689828023230c00788ad02b600144528283002207ec45c4011801a0014452800f115a0a0c00881cf0201007600781bd0525003e00f801d03b609bc007401d807a22d400288a503d6003c15a86ce801f) (ReplayFast.packedGroup 6 0x4861ac812082df05bc1f44139954e11440cd409d8272027204ac139012906e609c8b2a80ef04e403b41b7827228da0dac13913d5001609c8004835b04e45e341a9827206b20d3c139172d066e09c8b88833304e45ce419782722e620c9c13916fd064609c830a82fb04e40be418f82722562054c1390151009e09c8026831b0b4c4fe418b827228e20c4c21514a1061e21282ff01f614cc29a8651092102ce0598b02830b09ac10e8bc0819b04540664177839e2fba0bac4e9156105c61a58316812f2fc442f8096801f0d640078a0d082505ae09c8bcb004d059e14f86f882c3111423c415b888a15e20abc41d16c504262b1840680670f5c01940d981b204220a8c5310a7216420a7c4eb16c1052e1d4848b11bd04e609c86b7053e099c35641398d6e0a6c3574135890612fc24841298a822c5a093cbdf09cd046e16a845e822f15042a1886c8227152c0a540fd8902059c23c40f58abe159442940338272168401940e382d60ac4092403f807e0c62070cb29084e10943ca40d18e0a1c541f78706819f110c20940a5815a0292065c52d06ee02fc060c37713760dca05ec47d016302840538180815f11142be40538a820182027c54112b9000615d804f0dfa0adc00082bb00a9000602780530e9202c415f80530002013c057875102f215942a2879d00ad02be02782bf057602bc0394071857e2b02027c29f00e2000402982bb057e1dd4027853f056e1ba437886f30aca05e402b407185760afc55f404f80020afc15d829f015e01440278ac080a31bcc1f986ec809f000415d829f152e02bc02982bb00e2014402982bb053e1bc4057829f05761bb407083ab01820a840bd80af0576000414f829b00a60afc15b81830de61b3c05e804f085610bc5b8857d05aa04a448280cb0b26019c454833b164a126437d84c71559032e1e486070b66032c47d83df0522240c4c888fe818305ec05782bb00020a7c02982bf056e060c37986ed0756013c5b880bd085615f416a8129120d02f6337864108e102be06e8b8080e30adc15d8ae680df112c2be8a47002f059402f400180020fac15d801708f2112c5ca4051822a014200bc06f05760afc029800100e20fac00b80ab885611e200bc2c7002e0a7c39c86cb0e92109c08a83ab0be62eb2038c3eb050a2a5407880d107ca10ac03880ab0a8a0a7c3a486cb022a10740c340ab858e005e37e86bd002e1bc2038cab3172901be15d8059856e015657387228057109c08a83ab0be60aa200bc11500dd000615f82bb00022a5414280d501e10006067856b01620ff402982bf057603d4505844d0892005c02c83e1015e23c42408055056e0afc09488e100b2089c0c0895b144a0b6c47b80ab018a229c09a800106fe239c0158157048603f4038811311e902be15b82bf02520aec07a856b0902289405782db0269014639780e30de1005e15b8a0b089a033c2b582db056e014c15f8a0b089a04a422482bb01ea033c05883fd0792089c24081810156030405e80c5026a02bc47088dd11ce229c00080510056239414581e7157616cc00b40af858e056c374405191c2237447388f7114e00040ab8051048600ac07e88f5022602bc038867911f20dfc2d188f1132e066417b811a82270d9c1b78abd11dd03f61b580fc819f0ff423c83fd0902014c15b844b057e113405883fd03020314067872481fb0df403840cf889a112c16d8129019e242c08a874a819f1d2c08a82e1121102c615f82bb158101760ba847a80a7014c1fe805c80e71ce436580e30df90176220805380a60adc15f815505762e52029c053082210ac15b82bf0576089c02e80b1019e1d441f583c101ba040c06883e715821c8c21182c700e6302c19787df16de1f82039c2c702f2108c2af8545029e049c2ba8867053a01cc08986b5022d033e2af841108560adc15f82bb02e20b1c06780fd01620afc4f7885a819f14bc2a286370fb6033c3bc40fd8abe1d44334864308e21b2a058c411056e0aec15f842b044e1d4439187d50abe00340c382c70aea1b2c2748073001a1f540bc811310ce03f4129851d0a56058435d81db022d017629f855f00a6104421582b7057e055415d829f00ba0544353866902ee061202ec29f0abe014c208842b056e0afc15d86e915060b1c353869102ee1f4421189ef0ee5014e15b82bf02aa0aec088805d08562b84058853f00a6157c0c486690c861a9c0c3829f02a21dbc23883eb07e60f043e34189857e0aec55f8423084e0a7c15f82bb030b1f444f787d280a702c415b82bf02aa0aec0c28ae50846014a0c2c2bf056e055415d8185161a1f320c2c0b10a7e0adc15f81550aca19a4321805d15c210ac15d81850fba1dec23883eb07e60f043eb4185853e02c615f82b700ba2b84215811102aa0aec0c287ab110a1f9c4298179084615142b28a9b0d3a0fac2e183c1016221d20c2c2b700ba10ac08881850e460b1c0c3852f0c6e26b45d641878abe1a542f38bac830b0afc42d89ef001905c6421878d0f9605e40b8405d857e0adc50b82bb081e0f941f4805d05ee05ec1fd8335067203d415d86cf173206bc109823b009905ee15d829482ef150c3348be5083e1dda0b8c54517a105a60bc8bd082c31ed43f2415f858e1e5a0aec0cf0ce1056e36080e30e31056622a8ae9142e0f920aac45515d215f40b5812482a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1e02167c801083a1dfa0e6c267057a0732152c2c71621073615a81cc83fb0a944d541cd839a08dc0fe422d8f722f943b54017888a2ee400b857c83fb08b45d881fd039a064414d8711059e044c06889aa859f064429f8b7905f62574386422d83fa07340c8822d140e0ace15282b1135501be03782b1853603420fec1cd043207f4157c53f176219a4342819105360a2c550823084570a6c11541fd839a064429f822d0cd21a1415781fd05620acc165c29b05150ace197853f0cfe1934334868503221574299849105f612d40aa850b068200e451142b18a7e19a4342801f054a15720fec1fd05621572157c2b307d60abc00f42b38a7e19fc32686690d0a1574299854d05621c1401787028563153438642af865e08ea0e6c2bd056a07341218a4c839b099c0c8822d039a024c15289ab05530a6c35f84230e150a962a5854d0e0d08b62b285610e410736133822d03560732116c3eb045a0bec1e382a381d20a76195833c845b0fac346822d01260a5a116c53f053608b45f18710839b0734106820f00da098a110c84b0982211a0c8c22102961b445e7814b0322131c10f42978e7e1d32148c873106e2b543e041918322052c112428f87fe0efc3468bd717ea0c241b04287850e130c3cf428d873e2c1a145c70b07e61c12115c28b0456200a145c3f307e21ffa143c7a509821e82141c14b103e1304412427784ee1dcc212877084ef109c21487ce84eb1fec214878484cb0fec1e14261861a0de2023c315008e0f1a117c0f1004e0c241e2422b87de202a0c8c191057608820d4c68308f906460a5823f045608bc0d4827703220b0212bc5350a9a15245aa87fd16822072113c549044d0646135826d0321093e0a588190982205a115c22b049b052c14d8aa884972e6c5b9420993de0c3410489a48493201c5f28786848f20641f98806848b0a6c40c4243862a0c240cc4093865e0fec0498b8084830a6c16387e9084a1faa11fc2bd052904b617f812c847709b45c8423185361c5a115c22b057a0882115c23b045602565188095181908ae1158221047608c40a5829b045b08b421184290ff108f614d8228847708ac0a58237853608d638284270d7d086614d82191006108c3bf4231861a0de401c834106560f14077819884572dd4110814b05361c5c29f814b053608ac33482b5176a1e5a117c14b0da108b63be84210f0508ae2af8561105108a611487f708521dfa114c427084a1df2113c54b0a9a2032112c29b0e25038e22280e30af908860a58294843f0a6c386421b8a720ee210cc4271661085e14f87d0840f11140ad8a29081d081627284e70a120d7a0fcc29f0dd907c61fe8b5a818702840614191832212620a5c0770295079641883f11069077636381790e9d06fe5a98462829707c40fc81dd029606d660d820102bf0b540df40cb8a4e081c065414b829607940af414b829613040af82bd03fd057e0af81dd03f207c460683ff01fa02c4100416989fa06d422381b682bf057c0b481e482bf07c40b480ff0eb61b14399855f17ca0ad40af871c82d3052c0b482bd040905a626081f103f22c940a58169040a1cd42608217043608642af875e84370fbc3a042198d8e1ca43a0842716a1085e260821701960d6415a875f0a7e1b1c3a087470e3e109c1638b1e82d307741fe81f102d2077210bc5271646032a0eec1dd02960af407f8205898207fa0eec20503ba1d32104ca27168d077610281dd0d89081e2748aae83bb156c0ee820503e228bc3ab856102f207c40fc853f17a210ac2be8a0105aa0802102c4c102960a7c13386f68407046c22e8201837214b20fec74d07e61cca0eec1dd03fa13040a58200834f0c240d34201853e0ad437b41fd8982052c3a784c102961d7c0a584c103e207f40ffc29f0ded07f615e86c70846151c2af853f02f21c7c1638bbb13661a9c1298b370ae107e60a581f90296130426486d683f72eac14941f98daa13143aa41f788220e4c5f941eb89f2149a0f4c1151691052e0a582670d9d078616880a881d303bc074404980920f020b4c479012a12020a5c1d703e207840b481cf04ce07ac14f814b07d607b4081817d8dda0fbc377414b853e07c40f0816904ce073c60887e302fa040c37f86ed0a8e14fc37a86bd02961bba0bec1f103c2099c14f8169039e07ac0db817d085630345b886ef03d20ea437641f585721ba20f9c74507de1cea0f6c17d090107ae280832d097505a614f816904ce1bca0b4c29f02d2099c377416983e6157c14f81ed0a7e10d41f881eb04ce05a435e41eb96fa0af40f586ec83e70a7c13386fe83db07c40f681e189fe2dcc0f041ed84ce073c14f8b710dde07b437941e183c22a9c2bd81730151052e213814a81f30c6c07c83da83e30774263829f04ce1bea0f7c565090a23620f6c3a9086a0fc40f441eb832e0c5451d41e98a8e12e425b831b09d20f643158acc83cf073c0f1820e81d303a40134157822a0eb423c842b02ad040e1ff80d58782035408141e5857a03fa0f1cb7d00d6065a0f0c32d0a162c6a0efc2bb03a9077613380fe83af073c5ac41d597de251c5fb41d387f20efa0e8c215161d072e28380a8839305e403d801c80bf118402f41c7822a0eb42058a20838b085426e41c397be2f0203ec3c117b2111403e41c195ee247a0b2c57f02ca2b720dfc4510af9) (ReplayFast.packedGroup 6 0xb92085c3fd0b55036e04887f305b2083c1098947017b02f4131400784fa0aec4a681d1057a0a7401c837900da098c035827f078a045c15a82d9060a0834136819902e613a425989470216008c42080db0012001c01586c305e60bac0f94007801200e41788477000e095401542f185b204cc5f4802a853b074413f83c5129a0aec15e82b506860a7404cc19d01310a76107894709ca12cc1a041d1929a0ad416c82bb057a0a7418580910a1a02943f988a305da2bbc15a80910fe60b6415d82bd0306244c366885903a10bb604887f31762003417686690ad20bc435385f514f20b6a187c75d0ece153c0e8430b853a000a00cc019056103ce079806b05610c1613184e5128e083214ec2bd04fe0ad415d829d078a253416f42db81221f14048889110a62b54415429d85b60a7209bc13717d50a761a3806b053a066216dc27f129a0ad416c82bb057a0f1408b82db007201ac19c82690332060c25a8791004613a442080db0cd21a9c004813317d21e2c58e87aa86070de415742db85b6100217bc4e5128e0bdc105400385760ad41358002817b2edc172406985ea01a405e836485ef1f641bc41398ec21cac3ac81390e710bb64388875151221ba164c2ed0e2a0b243b341d18ec21c8c3ac876703a21b8a179c25512610bc642687c3111222344408a9f104d0a2e492803d123a1b8201ec8db125e0dbc4954033807a0a2a003c2d9000e1edc47e892f125a24ac499803311b50bbe2af856e859f0a6c167423f847e21a420e879885bb09ac158c1d9041d0a9e2af8565113a1e3c417807b0f7d08de11b8231846202e412ac2dd043d026604c82370e72109c36540998012045c15880f50eca1b8c3b386cb0056095442c8699054e02642158a450e550ac61588225179a087a176c7650eba2f243ac42eb90b2233a172c7610e461d9437189270ecd0b564aa8212846308c43b3415d85aa1c543b386cb02ba1d4216ac24d05a90b8e45089aa85c31d7425f876485bf024400682a685bb131c11242db865e0d0216ac59504610b4e04881c6855f024442d82a78122002437187230eb21d842a082a684d309a40cc803d055d094e2a08492843f087c3ac40238046094a166c09f04c5071e3b086cb0e861d2439187590e56071c37140118e861d4439c87590eba1cac00887648567158c2b2883e855f0a2c0cc42978ac6159441e4291865612d2001c21d0005094e1ae891e80571b2c12987490e7200ac391417387fa053a0b7c17302dd0a2e1ab84e684eb296c3ac425786b6114a129c7430e9210ec3b3400380061392124c2271355006e011801b01e5090638a82cd0e4508fe21384190f3508ee24080fd140508d616980ae8467192c3308aa3146a2e2a065c0cb05ea1052116ca2b09ba0bbc1c48302805300a44d5422985c2148a0a3c147090106462a583f11355058e12b89aa829b1fac3f787f1030e1fa2083cb39100904061cf893a80b71a14343864b00b502ce1f780b281a311c40a68b0081972e84208409182020a6c06581910e0a0a2c0688561047e1afc5f286a7053e1b9c5038717020e0ad404881630e021c3c5c987128323064414a81cd020d064614d80cb07d606443868229047e1afc14a810701221c3c11681d315660bec38b804f0cc610741a4813f0e1108b6154804f05f60efa114c29b0e1a032c1f5823f0d7e08a4214868d0e0508a614d80cb0e0e0fc43858191009e05ee17d8a4c81971b4414d87110536032c0c88561047e08a414a809102f6302c11a422985360a54048822d047e032c0c8856104521a14325817b046e074c17d8aa313de09d2116c29501220a6c11f856103220aa40bd4229954a1c3a0bdc9ab0a921c3a0b1c24b07fa2e1407e8180829f08ec19481988197032c080c29b0e21032e2b0810103220a6c14a8091044e1574342868b0b1e058c065823f02f62f94124822d029e1e22065c191052a0244113855d0d0a0a6c08082bb047e14fc11486610ac2092424380ca84531584114866883ef06cc187416385360404382410d821a246c0b1847c8203040411381910aba1a14343829b052a07343888561052a0af4325853f0e1a2a8c33f82fb149a0aa20e6c3131299071654b86bc831f1514336418787e6061a08bc53f022d02de2b280b680b7150402d40578aca015a014c52f005104ee2b088ea8273109424a4113884604ea080c091052903de14d870081230aec04840a797e60d8405380f703ed038e0718bd881232f3c13382b5052e07340808191031e04e412085270a5a0ac4274850104a60abc048893f085606dc11b40918322044c158855d0d0a198441180910fea20a40e287bc8123064415888230226157434286610be2177c29f82d505221b9417d83b506f20dcc03c834904662e2c246809110a109065d882b302260644158855d0d1e17f411882410cee13a42ca85290856094c5a142b383220aca0c7c32f07fa0d14036847901fa063a14bc2b5020207340498139052d0b560c8811310462d143b14297857a0a5a157cbb1032207f214bc3ff181a0a3c23c80b10bed04060808297057a0862151c30706220662080c1cd052e0ad408082ae852f0a5c15e82a8852f0ad404981cd16ea064429f8bb105aa0fac14b869b0536193c3888aa305f60f1c13582a285ab064414d80b90e2d073613381cd04490b3e16784270832)) (q (ReplayFast.packedGroup 6 0x99c008401f808203ea008c015003e004415d801b8306037402080c08023007c05e8011088a034c147801b0326019200fc0bd00220054048810110b601bc00f8bcf01bd01be00a8091078a030c17d80cb033a06ac0d981b101320c24013852d024601ba080c0e30179037e06f8758818709ac1e08139078902f600a8bcf00220aec0e3409f818601b405e4011813e09b400a82bb030a0404071891f06ba064c24d801082030aec135821d020e061404f8100820f253410282f509cd027e13f806680bf027c050805e81e724e434a406580ca111406980f282030054159841b0eca03b43ac40fb83060302070c67f0c9a038207bc01501320bec1e240ed8e561d7439c82ff025103863b282750eb902663ac809912bd037e38a872b0eba1d0c39c855709060ea409640c3817a0ffc06140db8eda1ea43d3810f0f45030642d86e30e561b2c0e4875081331d9404bc759097e1d72048c5650ac2213a00ac2bb0029022622d811c80df2d740dc4015979e005202dc52d04ba030200ac267002900ce12f8410805f00cc013402d931a259c2084015802a000c5178090802b099c00a4023839612da00ac2b5057a000c00a802307d600b4017809915662fa429f829b01ee2dec0ab8706805f005401183eb00de000a016c1610005008e0018091002a075402d802315662fa401d8099049210745bd4023802a000c04881d50112016c01182cf140e0922011c08900b6000c0488035047a058a00ac2bd01220ad400181d5056a008c001802f005a0b2c10c8091012e023c02d82190a7e19a433f89ab0bf6190c31285350a9215345aa88df0d661e1c12287bb0d72209440e881313320bf41808b0708e205e45b28bcd01be0e741d0843305d209440cf8014812f092402dc05b0536207c261881c80b7131c260829b104900b604885650a62159c04c80e1011e025c016855d00b60bec431409783ca0fbc1f98838805f0ad401180030a7e1e44076809701f619fc2b4864d0b8a036c2ac855b0536041c123814d09060404017880110061dfc3dc8115022504063fb80310ff1036e3c880db02c503ee2b185650a620a5c41980e1105a03ec41d40978f2205641f58097049a058a04bc565012d03b611387910a7e025c2b286690d0a08ac2ae80db90ba0a1c29f829b049e0a34141409781c20a6c0a64023857a024415a800303aa025c15a8023055227bc126809901b60922070c845044102662b1856505361fb204bc2b5012e024c29f8225049a0aa407b80610ce60a6c38586df02021c0a04bc0910046000c04b82b50132036e14d870b07e21c1a04cc24d055207f4044c56501ed01f60768bf280470af404882b5004609ac074806784860f1201fc5630aca1c6a01ec3fb02b100ee1ff807c806b1114007857c805b0a6c3f8402b8d96108c3a8401989d22b2a003c2ff077a00ba002c3111849000e0038bcf0546001c00282bd000600ec13e82dc8007006408b800713b2000c00282bb057a0ad4015803f0a4e009417a8b9f09d20bb2015c2bd000e001415a82bb05ba06ac0d68b9f05bd00661218007800a000c15d82bd000e0026296837904ba00e42e68019010d001e0158003129a09fc00282bb057a0ad40448007001208ec296400985b20024153811703061e44016824d0d3a170c01a402d91da236c09b8910800f0af415a82d90576001413f8003129a00ac004808903b600b4296852707fa0434033834100d62b2401e819905f20e54597835d000d00f601e892111fa0a243814067944e12741cc8025173e2cba016c00905b209e40c18099005a0ce42968b6915922f7c145824d10ca245410f402d88020f2416c80090f220fac1538117005a093451f80668113309c044406783060b6401ac6cb0ea21cac3718131022500b60c182d9125623b448888ab006a00b4033815d121a164c0a98a170b6621dc47e409991ae23a409b890e805709fc1e24007849a00aa002c003056a0af400281eb0a4e024427486cb0ece1ce42a184270481001600182b505760af452080050132001c18682ae813314b41ff823a800f0f1415a82bb0006001452082bd01de309c0438302800b13e45d78947096d000e00382bd000602640028091014a06740d982c8814b09ac01d82b081330af4003800300760aec15a80e1000a036c0d981f10131001613e8004807701b419d803a800b2f3c00180e1000e0ad416c82bb057a09fc135826d024e001415182f5007e084c16a82cd0902284c1f58009046e04cc3654003856a0b6415d82bd021604ac00180910a1a02943f988a305d904e619d82b082570af400382b505760c3418982af0007000c085cbcf01c20af408582b505760b7a085c27d000e03840858bcf04fe0af40c182b505b20aec135826d024e0a8c17a80050f2200fc1078213128e0b342728a1309660d1409983eb04621b2a085c2b5001103861218007856a038404887f3000e02944a682bb061d03860038002817b0ffc01dc0fd03021202003c94d05760af4003809100760f1405e819d01c200e41bc813881c302f44a682b5057600ec1e281d1057a0d0c04c40bd856a0aec003812b017a01ac0cc832b05220be41ca8b4c817b02443f982d9017a084a01dc2b5000e02443f982bb129a2ec40e882d9057a0a04526811701b600e401d837900ca038411185690bea0b6c08582eb09d2) (q (ReplayFast.packedGroup 6 0x107c466819d0572079c04180c903fd01be018805395de0c2418a81968063052c018808b1582108c0c18085053e0714377854b05c500c6045814b0572014c0fc829f00aa1bbc2b2854b0061014e045814b053e1bbc02986f10ac6105c0c8405381160a7c02686dd010a052c377854b0aba1a1402986eb0cc20ecc20182b900de01540b38061128a08540d2822c80a7108402981f4807b07ac293803d0df101862ae86850c962d1424b86f8809b0aec026405993de0012026c001057e013402581f90d9e01640a58ac1084e025a026c6cf04e201841ff8087009a024a043c10300c101660ff814b010e07e402582bf154a2b04342842700a60162043c1ff010e01841ff86cf009a09c4049408780c2120c5608c050dd60014214819d02960adc043406181161b3c03082bf1582108c042814b012f23340ce81e680c3021404581ff02962a943428541057e2b04211806100b1020e2b28ae6809b020c0d7806b062a03ac0264093834e0efa043c2530aca0152042c29f169501fe0428afe80fb0d64221844706ee0204054406f82420d640934069823e05aa033c357060e2d9a032c45906a5017e1f5868c807f10ac54c4019803219da012c68d07fe009201ec4e9046500961ac89ef061a103c527816d037d001601e8003000a126c012403d8936001407f403980020b02015c54b01650016002802b00060a84369402b86da0016002802b042e1084214800305421da2015c05f04ce00140c1805f02961b3c0158b95053e022c0e2818703f2079c0ff854900722d2c1714039853e052c29f803d0de2158c60489008057017c0a580b907d603540324005800a10a40048ac0800b00ac002805f00122e540718ab3158214fc14f86ef0de20eb41ff8479085602dc13786e8802b057c00a8579089e02a2015c00500be052c29f800903f22e54367802b07d6012c0f38161031a07fc01f800a800b001401c8429158100e601c805f029602e41f5827304e20124117403980be00e4032c6cf0abe14fc0a580b9009607e4005806383ae07fa02fc6d100060a52015c2ff0055007e00f86a480b711140c5405788860d6c207403d84de00f2015c53f00561a142ae853116ad00ae311802a80970a7c0be4041884e00a42b086c902a100a621389ab005215240314039853e09da01ac3c5005f2154053402b843619a2002c2670009009615086d4803f000c0ca401780960d1a004c2670011005628480a88023085409d400d8762160a005c2ff120100260018299000b1b44001c2b504ce000c0048005057a0552002c00d002a004400582bb179e001400480030dc61d64391832f03aa1d8410a813b09d212d2008c2bb000600240028b87128227f416b82cd04da05bc19884b303260832006c00901260012004c06504ce0af415d80150012007c4048543001a1b8c00b80910d3619943b08011179e1d642428723042a137c1a480b0803f0af415d80670022005400480dd01de06640a2801e802f0754002401180ca099c15e801500120094404854300160acc00887610ad21a542fa86310576005a012c267057a00540048011039a0aec159879d0ec21d642a086950c6215a42fa80178dc61c8c10a879d0e922b54015881b085a203a008c1df0009002613382bd000a000c15d81d5002a2f3c0048117002e08fc00886e2801330140044011812215a42fa87610e46085401a40098576000c00b82bd000a000c5e781d505a5001615a82bd00ca0aec1338025179e00e40028099002a1b8c29384e909f61d6408b800d0ec207bc3914005801200e4200802f001200e42008025002214b4293825d09f6140c0028087144500260128011002e0024293805b09f601a201cc2090021009615d8024806b0ab4015c2b3102a03cc08a878a804b099c0088015017a0094015819d036202fc0a28198805702f4012801500560264006875d0eca1b8c13581d9002200543ac810f0ec209a4035807f008100ae01a8025080200ac017c011028a09b40cc891f00d60c44513833e8057005401a80bd004a1d643b2800d0dc61d7405f810f033a1d84008805f04d609b4035802e804b00d405e8011004a06740d5802b028a03a4529402b802a1d642a08765012e0acc3ce825301ee120c06e81dd00ad00960088015006a02f43b287590dc6030c06e802500fa0d6434683eb012200ac2a08bbb0d3a036c32185c301a222040878882804b00d406180ef0022005405e87590a821d9404b86e3061a0054159879d00222d94274837306f200e40668087004a028417b8364806b005405e8011018202940ce80bf088a00d403740bf822e0acc11f80e0814b029405f40cd80721f645fd40bf802209ac1bc81d90072082c05f8262818300441ff8a57061a0ffc0a38378817b07dc00840b184da247a04cc9fd089606a2037cbb90162143c0b24011857a0ad40084057909a1e9c02b887c80230044032c2670005006e2a089a280230aec00881550022006c22e806502360802032c0110036070c22e836304fa0b74135826d00d6009c0a7813916cd006e133801500de006c04c806500210266008826703660b7424f826d06760cdc5c8401b802a01bc008801b170101960aa81170f220acc3b280ed00c901be503801080cb0acc42487a310f60194066869480cb2124162882080bf0aec13581d900be0106131820a8023) (ReplayFast.packedGroup 6 0x2c54257842b01c9005e0eb801184de00340028025002e004400d8c1b013e0ffc0f6401b800a003401280170022000c3ae876505c200ec3a4801b0ec213ac010817b02e1006e00280030e8600340128017002200ec3a487650eba015400a801b075a000c560811507fe11e4526842b05f610245b58134803705fc60640118e861d7400d80030ec200a45ca84f100aa0044013401b80062e543a1875d0aaa006c3a4843b012a2e542a0876509de0bba00dc00300aa159402b801b0a5a000c12d81b9008a0b0200dc75d0eca05ec0944017804a001400180550e86003400b81770ec2121400d8005001a3014017c0030e920eb43b080550a821bac01781e9158100be3a4834b00aa0afc0c486e28037056c22280af082213a420782c302220d2426d8a910ccd005e00280030e8600342a08b95002e1d8400d874908760eb44a5802080532e542a885410eca13b455882ef069210ac21d840f0e91005e00280030e862e542a881cf004a01542b2800d0a82005c3a4867f08760eb458f862905de0b0c274829301f212f2013cb250dc50096001800d00420034001827108522b041ff80490125008660286ea8037073c016801984e60a4c5d58032802f073c00b8447005a07ec2084017839e0364149898500310036137800c800f001c375400d800a00943b080210036003401b8017040600063ae8765021e000437140258042006c002800300aa003401b80170ea228bc2b287390eba120c2a0876505c204a400582530ad21bac2e2808f0e92009457d83b70346303c03886e2804b1ce41d5848300521bf2010c005000601542b2800d006e005c3ae80050e721d0c00ec55509061504018401b800a000c02a8565001a00dc00b875d0a822e542a7801b0ec213c4603401b800a005c006801d00061d745ca80550e7200dc00d80210e920eac2a785651539008603388630622065a00dc0050006005c00680370e720154010875d003a2e542a7856509061d442a086eb05fe1a5400d819d004a009c3a483ab167a063c57d40278136095c0dc821300da0272012c003007100863ae8b950a9e15942a0876509de301a00ec003006e1504020400d84de014c0068005002e00943ae8021003a26945178527069205d43b0401d800a000c00b8025001a1d0c3ae80210ea215043758a2f0ec2024434a8631003a24d43a4401d8006009c01a802f019600740918124804f031c0448200804b001400b875d0042000c5ca80050ea203d42a0803c802713c42a78055058e29e458780130d4d008600280030ea2105c3a48423158210843758a5301ce0084032808904e2052405480d715720de2010c003000a1d4421086eb082e1d24529842315822e544d28261004a0d240a18761007e1042006c26f001a0014001801705c21d943a88027004227bc375839f0006150402a85650a42149427482e710ce10ac2bc40218a8203d40108b94804f001400180830ea10036137800c80431a54334893d0ce600843ae402385722b02006c0050006005c170876507661d4401380550dfa15042b286950bce2bc43a186b50eba120c094855500460e7c00640418ea203d45ca803d8d2a24f402a808d0e85009e00280030ea2108421184170dd62b043a4830d14a603ac073803d011209c40138355082a2ad41ba403d8ea2108437584170e92108c56082e10eca2e5401282bf025e1d840568055058e29644b88b0f0d4e2e34009c0130be22eb200bc1d704e22df401e8401002e09cc0134017839e01ac00b820e807b2df40cb81cf00d60c5459f820e806f1d4420f8738801b12fc241855504a600dc0d08a9d075e0032018c3a9129100ae2a784ef0d3602d4467402189de0082014c25304f602ea011c5410d3a149432282e708e625241e58474804308a4585401d818e070200cc1cf004500160048489009a007400c8029004207e40188ac10296150414f86dd00560fac0028a05172a157c5ff869d0de2170c1d5803d05f60edc1b98379069201e4084805d027900f62a086cf02962404031400583f22b0424480050dd606744ea804300f60bfc44f895e80430a1454a80f1004206ec02c4031958210a421386eb13de07e2014c01d053e1bbc2a580290062012c00e8019053e1bbc2a5802900620fac01e868d000900f60268489008e09c40dd4031829626ac05c85630aca2e5437882350dd100a614f8019158200742148427083a1bac0fc86f101c6017c14f86ef0a96052c00c8ac1084e07e420e86f108521bac02686dd003a00940bd8060803f09c45cf4019853e007400f80190296013436e81f9005200ac1f58a05172a07d42af8bbb0d4e02ac541402b8172281c5ca4029853e109420c86eb0de22954521813f1766059c02a83490222121410a84df0cce281c2fa82ab172900660fc804d053e1b740a5804b0dde00a42a5802b0832157437586f10d0a1a2c2c78019172a056c02d84e916c226c200cc29f029607d414f82c70cee00640b382a509e226c401e81fe80531bbc2a5814b135615940fa401f803a0ffc52680490612065a00ec08b00de2b042118183009a00c4367814b053e071400e81f900a2061c05c88cd0dd62e540ce81e7005201042b1808f0de1007614f86dd1582108c24489ef000a1bac021807b003a007c06e831504c9020e21089ef0dd501be14f808b0d9e052c03781f900a2)))) (q (q (ReplayFast.packedGroup 4 0x5c3ae82e1000e1d8400782070e92106427585610a82013c558800b05f60d241b986ea801f00143ae87650ec213ac1708739001e005408c82b70dc5005600184270045003e00280030a821ce43a1875d0ec213ac5ca801b0e92015400781bd003d003e05186550d522e4a003c0050e86005c3ae848305c2004439c83a9001a008400387490832158c00e4007802a028400280030e72111405781b7158201cc0078427000d00860028003002e0b843ae87650e86004439c800d0a822e542af84ef00361d24010812900160bec43186ea8043000c21284270dd62b0403f807d04e201a200bc00500061d0c0088739001a1224138801716fa00840af826f00ea078c0f380a9042208e4062825917722f4c3a4836508320dd40174021800a000c3b08561039e1d943a187390a822e542a884ed00361d2400c801f05860b44467842713ee2b0200dc5510035007e002800300aa1d0c5ca85510ec2158439c854100320b0c58782150dc6233c2138070802f000c137801702ee2e5200bc0050e8615440e780110e72150425b84e9002e1d2400dc43b08320bba00bc1cf096e13a42af8017119e0b0c00c40178006109421386eb15820d6415f801e8023003404a800d0022074c17d800315662e541fc80050eca005c3ae82e1090604d4324893d0ca6) (ReplayFast.packedGroup 3 0x1d8427885550032150409d8ab105de08541a4842b00aa2bcc23e8b090825006621284270dd62b04293807f165e0e5422180cf06ee050423e401580062e5400280070e86004439c8541003200543a44019800a003400180110e72001c007801900362e542af874307521504293852d09fa06e433f80fd057218941f580730775006e0018055172a157c3a1875d0aaa150429384e9180d00660018425084e1bac560835906ee02040b48526801f001c006800f02be066a007c005000e004439c8743001e005e3a48003172a150400ac52709d2006a007c1cf0032149c280802d184e0782003c0050006004439c800d0eca)) (q (ReplayFast.packedGroup 2 0x41fe85270a5a13f40dc844d020a0f92000c003172a0014005876103ae1d740008419084e1d245608a430025002e00280030eca157c2a081d70eba0b8400586eb14aa1d2420c802a80171504212800a800f003400381b5000a000c00780070e86004439c800d002a2c9412580170dc61ce43a1875d172a) (q (ReplayFast.packedGroup 1 0x340038a07000e001400180110e7200342a08b9500021d84005875d17fe1d2420c83fd09e2153c05582ee8017075c0034001801a00140088739000e) (ReplayFast.packedGroup 0 0x120a5413380770006000407f400380ee1d64000c2670d9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18822 : (runProg 6 (evenMask 217) (s18822,get4 s18822 0) p18822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h32 h54 h64 h69 h76 h87 h89 h94 h96 h100 h104 h116 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123) u128 128)
  have good : Claims4 f s18822 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5465,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u28 Z990 28),(R (R Z2291 u76 76) u124 124),Z3632⟩,⟨⟨Z288,(R Z5845 u124 124),Z288,Z288⟩,(R u94 Z1331 94),(R (R (R Z2506 u104 104) u110 110) u128 128),Z3854⟩,⟨⟨(R Z518 u12 12),Z7298,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1732,Z2857,(R (R Z4799 u12 12) u76 76)⟩,⟨(R (R Z805 u76 76) u96 96),(R u7 Z1986 7),(R (R Z3263 u123 123) u125 125),Z4958⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5497 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1073 u69 69) u87 87),(R u62 Z2362 62),Z3696⟩,⟨⟨(R u71 Z322 71),(R Z6343 u116 116),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 (R u28 Z1412 28) 32),Z2613,Z3879⟩,⟨⟨Z635,(R Z7603 u116 116),Z635,Z635⟩,(R Z1788 u36 36),(R (R Z2899 u54 54) u64 64),(R (R Z4822 u12 12) u76 76)⟩,⟨Z873,Z2050,Z3373,Z5044⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5565,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1135 7),Z2428,Z3758⟩,⟨⟨(R u71 Z365 71),Z6895,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R u94 Z1547 94) u96 96),Z2668,(R (R Z4737 u12 12) u76 76)⟩,⟨Z680,(R (R (R u100 Z1867 100) u104 104) u116 116),(R u62 (R u57 Z2970 57) 62),(R (R Z4871 u12 12) u76 76)⟩,⟨Z935,(R (R (R Z2185 u105 105) u110 110) u122 122),Z3451,Z5276⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5741 u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1231 u87 87),Z2449,Z3803⟩,⟨⟨Z458,Z7064,Z458,Z458⟩,(R u32 (R u28 Z1611 28) 32),Z2761,(R (R Z4773 u12 12) u76 76)⟩,⟨(R u71 Z733 71),(R Z1920 u69 69),(R u62 (R u57 Z3129 57) 62),(R (R (R Z4899 u12 12) u76 76) u124 124)⟩,⟨Z973,Z2233,Z3531,(R Z5410 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5471 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1008,Z2318,Z3644⟩,⟨⟨(R Z297 u69 69),(R Z5864 u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u28 Z1349 28),Z2560,Z3861⟩,⟨⟨(R Z541 u76 76),Z7349,(R Z541 u76 76),(R Z541 u76 76)⟩,(R u100 Z1740 100),Z2865,(R (R Z4805 u12 12) u76 76)⟩,⟨Z811,(R u7 Z1993 7),Z3322,Z4963⟩⟩,⟨⟨⟨Z35,Z5505,Z35,Z35⟩,Z1077,(R u62 Z2368 62),Z3719⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z6764,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,(R (R Z1470 u25 25) u30 30),Z2621,Z3884⟩,⟨⟨(R Z649 u69 69),Z7769,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u100 Z1793 100),(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R Z4854 u12 12) u76 76)⟩,⟨Z888,(R u57 Z2086 57),Z3385,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5575 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1143 7),Z2432,Z3775⟩,⟨⟨Z387,(R Z6899 u116 116),Z387,Z387⟩,(R u32 Z1560 32),Z2681,(R (R Z4747 u12 12) u76 76)⟩,⟨(R u94 Z695 94),Z1871,(R u57 Z3020 57),(R (R (R Z4881 u12 12) u76 76) u124 124)⟩,⟨Z942,Z2189,Z3488,Z5333⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5766 u124 124),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,(R u121 (R u89 Z1268 89) 121),Z2459,Z3818⟩,⟨⟨Z476,Z7137,Z476,Z476⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2825,(R (R Z4785 u12 12) u76 76)⟩,⟨(R u71 Z742 71),Z1925,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z4914⟩,⟨Z977,(R (R Z2241 u105 105) u123 123),Z3547,Z5420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5480,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1021 u92 92) u116 116),(R (R (R Z2344 u105 105) u110 110) u125 125),Z3651⟩,⟨⟨(R u7 Z308 7),(R Z5871 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1384,(R Z2581 u54 54),Z3866⟩,⟨⟨Z599,(R Z7459 u116 116),Z599,Z599⟩,(R u100 Z1751 100),(R Z2875 u87 87),(R (R Z4809 u12 12) u76 76)⟩,⟨(R u65 Z840 65),(R u71 Z2016 71),Z3337,Z5002⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5542,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1101 u30 30) u54 54),Z2404,Z3733⟩,⟨⟨(R u7 Z339 7),Z6886,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u89 Z1485 89),Z2635,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z653,(R Z7792 u116 116),Z653,Z653⟩,Z1805,(R u57 Z2938 57),(R (R Z4861 u12 12) u76 76)⟩,⟨Z904,(R u57 Z2099 57),Z3413,Z5172⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5583,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),Z2437,Z3782⟩,⟨⟨(R u65 Z415 65),(R Z6957 u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1591,(R Z2691 u36 36),(R (R Z4753 u12 12) u76 76)⟩,⟨(R u7 Z713 7),Z1897,(R u57 Z3030 57),(R (R (R Z4887 u12 12) u76 76) u124 124)⟩,⟨Z958,Z2198,Z3503,Z5366⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5784 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u121 (R u89 Z1276 89) 121),(R Z2477 u64 64),Z3825⟩,⟨⟨(R Z487 u76 76),Z7154,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u1 Z1672 1),Z2836,(R (R Z4791 u12 12) u76 76)⟩,⟨(R u71 Z749 71),(R Z1949 u54 54),(R Z3233 u64 64),Z4941⟩,⟨Z982,Z2248,Z3591,Z5425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5489,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1046,(R u62 Z2354 62),Z3671⟩,⟨⟨(R u7 Z316 7),Z6041,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u32 (R u28 Z1399 28) 32),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),Z3875⟩,⟨⟨Z621,(R Z7520 u116 116),Z621,Z621⟩,Z1763,Z2884,(R (R Z4816 u12 12) u76 76)⟩,⟨(R u89 (R u65 Z851 65) 89),(R u71 Z2022 71),Z3355,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5552,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1114,Z2411,Z3750⟩,⟨⟨(R u7 Z344 7),Z6890,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 (R u94 Z1536 94) 126),(R (R (R Z2663 u113 113) u116 116) u123 123),Z4349⟩,⟨(R Z675 u30 30),(R u100 Z1853 100),(R u57 Z2943 57),(R (R (R Z4866 u12 12) u76 76) u124 124)⟩,⟨Z914,Z2157,Z3428,Z5212⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5730 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1220,Z2441,Z3795⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z7005,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,(R (R Z1601 u87 87) u96 96),Z2738,(R (R Z4765 u12 12) u76 76)⟩,⟨(R u7 Z720 7),Z1905,(R u28 Z3081 28),(R (R (R Z4892 u12 12) u76 76) u124 124)⟩,⟨(R Z969 u87 87),Z2210,Z3519,Z5390⟩⟩,⟨⟨⟨Z247,(R Z5821 u124 124),Z247,Z247⟩,Z1288,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3833⟩,⟨⟨Z493,Z7169,Z493,Z493⟩,(R (R Z1706 u105 105) u113 113),Z2852,(R (R Z4795 u12 12) u76 76)⟩,⟨(R u32 Z774 32),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4950 u124 124)⟩,⟨Z986,Z2269,Z3613,Z5457⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5466,(R u1 Z5 1),(R u1 Z5 1)⟩,Z997,Z2295,Z3633⟩,⟨⟨Z290,(R Z5848 u124 124),Z290,Z290⟩,Z1341,(R u57 Z2509 57),Z3858⟩,⟨⟨Z519,Z7300,Z519,Z519⟩,(R Z1734 u36 36),Z2859,(R (R Z4802 u12 12) u76 76)⟩,⟨(R (R Z807 u76 76) u96 96),(R u7 Z1987 7),Z3317,Z4959⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5498,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1074 u69 69),(R u62 Z2364 62),Z3708⟩,⟨⟨(R u71 Z327 71),Z6597,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1447,Z2616,Z3880⟩,⟨⟨Z638,(R Z7641 u116 116),Z638,Z638⟩,(R Z1789 u36 36),(R (R Z2900 u54 54) u64 64),(R (R (R Z4824 u12 12) u76 76) u124 124)⟩,⟨Z882,(R Z2052 u36 36),Z3375,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5570 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1137 7),Z2429,Z3759⟩,⟨⟨(R u71 Z366 71),(R Z6896 u104 104),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1553,Z2671,(R (R Z4741 u12 12) u76 76)⟩,⟨Z683,(R (R u100 Z1868 100) u116 116),(R u62 (R u57 Z2971 57) 62),(R (R (R Z4874 u12 12) u76 76) u124 124)⟩,⟨Z938,(R (R Z2186 u105 105) u122 122),Z3456,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5744,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R (R Z1232 u87 87) u96 96),Z2452,Z3805⟩,⟨⟨Z459,Z7073,Z459,Z459⟩,(R u32 (R u28 Z1612 28) 32),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z4782 u12 12) u76 76) u124 124)⟩,⟨(R u71 Z736 71),(R Z1921 u69 69),(R u62 (R u57 Z3130 57) 62),(R (R Z4900 u12 12) u76 76)⟩,⟨Z974,(R (R Z2236 u105 105) u123 123),Z3534,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5474,(R u1 Z13 1),(R u1 Z13 1)⟩,(R Z1017 u92 92),Z2320,Z3645⟩,⟨⟨(R Z298 u69 69),(R Z5866 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1358,Z2563,Z3862⟩,⟨⟨(R Z543 u76 76),Z7366,(R Z543 u76 76),(R Z543 u76 76)⟩,(R u100 Z1741 100),Z2868,(R (R Z4806 u12 12) u76 76)⟩,⟨(R u1 Z814 1),(R u7 Z1995 7),Z3326,(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5508 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1079,Z2401,Z3722⟩,⟨⟨Z334,(R Z6854 u116 116),Z334,Z334⟩,(R Z1471 u30 30),Z2623,Z3885⟩,⟨⟨(R Z650 u69 69),(R Z7774 u116 116),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u100 Z1794 100),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z4857 u12 12) u76 76) u124 124)⟩,⟨Z892,(R u57 Z2089 57),Z3386,(R Z5056 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5578,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1145 7),Z2433,Z3776⟩,⟨⟨(R u1 Z389 1),Z6900,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1563 32),(R Z2687 u36 36),(R (R (R Z4749 u12 12) u76 76) u124 124)⟩,⟨Z705,Z1879,(R u57 Z3021 57),(R (R Z4882 u12 12) u76 76)⟩,⟨Z943,Z2190,Z3489,(R Z5338 u124 124)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5772 u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 (R u89 Z1270 89) 121),Z2461,Z3821⟩,⟨⟨Z484,Z7141,Z484,Z484⟩,Z1659,Z2826,(R (R Z4788 u12 12) u76 76)⟩,⟨(R u71 Z745 71),Z1928,Z3211,Z4922⟩,⟨(R u28 Z978 28),Z2242,Z3550,Z5421⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5483,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1022 u92 92) u116 116),(R (R Z2345 u110 110) u125 125),Z3661⟩,⟨⟨(R u7 Z309 7),(R Z5872 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R Z1392 u92 92) u123 123),(R Z2582 u54 54),Z3868⟩,⟨⟨Z602,Z7460,Z602,Z602⟩,(R u100 Z1752 100),(R Z2876 u87 87),(R (R Z4810 u12 12) u76 76)⟩,⟨(R u65 Z843 65),(R u71 Z2018 71),Z3351,Z5005⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5543,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1102 u30 30) u54 54),Z2405,Z3735⟩,⟨⟨(R u7 Z340 7),Z6887,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1487,Z2658,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z654,(R Z7794 u116 116),Z654,Z654⟩,Z1817,(R u57 Z2939 57),(R (R Z4862 u12 12) u76 76)⟩,⟨Z905,Z2136,Z3422,Z5182⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5586 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,Z2438,Z3784⟩,⟨⟨(R u65 Z418 65),(R Z6980 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1592,(R Z2692 u36 36),(R (R Z4757 u12 12) u76 76)⟩,⟨(R u7 Z714 7),Z1899,(R u57 Z3031 57),(R (R Z4888 u12 12) u76 76)⟩,⟨(R Z964 u87 87),Z2200,Z3505,Z5375⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5785,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u121 (R u89 Z1277 89) 121),(R Z2478 u64 64),Z3827⟩,⟨⟨(R Z488 u76 76),(R Z7158 u104 104),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u65 Z1689 65),Z2846,(R (R Z4792 u12 12) u76 76)⟩,⟨(R u71 Z751 71),(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z3234 u64 64),Z4942⟩,⟨Z983,Z2254,Z3595,(R Z5429 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5492 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1049,(R u62 Z2356 62),Z3689⟩,⟨⟨(R u7 Z317 7),Z6043,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u32 (R u28 Z1401 28) 32),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z3876⟩,⟨⟨Z625,Z7532,Z625,Z625⟩,Z1765,Z2885,(R (R Z4818 u12 12) u76 76)⟩,⟨(R u89 (R u65 Z854 65) 89),(R u71 Z2023 71),Z3357,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5559,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 Z1116 94),Z2413,Z3754⟩,⟨⟨(R u71 Z361 71),Z6892,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 (R u94 Z1544 94) 126),(R (R Z2664 u116 116) u123 123),(R Z4721 u124 124)⟩,⟨(R Z676 u30 30),(R u100 Z1859 100),(R u57 Z2945 57),(R (R Z4867 u12 12) u76 76)⟩,⟨Z915,Z2159,Z3430,Z5217⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5736 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1221,Z2443,Z3799⟩,⟨⟨(R u89 (R u65 Z430 65) 89),(R Z7007 u116 116),(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,(R (R Z1603 u87 87) u96 96),(R Z2740 u54 54),(R (R (R Z4766 u12 12) u76 76) u124 124)⟩,⟨(R u7 Z722 7),Z1911,(R u28 Z3091 28),(R (R Z4893 u12 12) u76 76)⟩,⟨Z970,Z2215,Z3521,(R Z5401 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5826 u124 124),Z267,Z267⟩,(R u28 Z1302 28),(R (R Z2503 u110 110) u128 128),Z3835⟩,⟨⟨(R Z514 u12 12),Z7173,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1712,Z2853,(R (R Z4796 u12 12) u76 76)⟩,⟨(R Z780 u12 12),Z1977,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4951⟩,⟨(R u28 Z987 28),(R u100 Z2270 100),Z3615,Z5458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5467,(R u1 Z6 1),(R u1 Z6 1)⟩,Z999,Z2310,Z3635⟩,⟨⟨Z291,(R Z5852 u124 124),Z291,Z291⟩,(R u28 Z1346 28),(R u57 Z2512 57),Z3859⟩,⟨⟨Z538,Z7303,Z538,Z538⟩,(R Z1735 u36 36),Z2862,(R (R Z4803 u12 12) u76 76)⟩,⟨(R (R Z809 u76 76) u96 96),(R u7 Z1990 7),Z3318,Z4960⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5500,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1075 u69 69) u87 87),(R u62 Z2365 62),Z3710⟩,⟨⟨(R u71 Z329 71),Z6713,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1461,Z2619,Z3881⟩,⟨⟨(R Z646 u69 69),(R Z7658 u116 116),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1790 u36 36),(R (R Z2904 u54 54) u64 64),(R (R Z4825 u12 12) u76 76)⟩,⟨Z883,(R Z2053 u36 36),Z3382,Z5048⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5572,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1139 7),Z2430,Z3762⟩,⟨⟨(R u71 Z368 71),Z6897,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u32 Z1554 32),Z2675,(R (R Z4745 u12 12) u76 76)⟩,⟨(R u94 Z686 94),(R (R (R u100 Z1869 100) u104 104) u116 116),(R u62 (R u57 Z2972 57) 62),(R (R Z4875 u12 12) u76 76)⟩,⟨Z940,(R (R (R Z2187 u105 105) u110 110) u122 122),Z3458,(R Z5312 u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5745 u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1233 u87 87) u96 96),Z2453,Z3806⟩,⟨⟨(R Z461 u12 12),Z7103,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u32 Z1614 32),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z4783 u12 12) u76 76)⟩,⟨(R u71 Z739 71),(R Z1923 u69 69),(R u62 (R u57 Z3131 57) 62),(R (R (R Z4901 u12 12) u76 76) u124 124)⟩,⟨(R u28 Z975 28),(R (R Z2238 u105 105) u123 123),Z3545,(R Z5415 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5476,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1018 u92 92) u116 116),Z2336,Z3647⟩,⟨⟨(R u7 Z305 7),(R Z5868 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u89 Z1378 89),Z2570,Z3863⟩,⟨⟨(R Z544 u76 76),(R Z7368 u116 116),(R Z544 u76 76),(R Z544 u76 76)⟩,(R u100 Z1749 100),(R Z2873 u87 87),(R (R Z4807 u12 12) u76 76)⟩,⟨(R u1 Z817 1),(R u7 Z1996 7),Z3328,(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5534,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1082,Z2402,Z3729⟩,⟨⟨(R u7 Z335 7),Z6884,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1472 u25 25) u30 30),Z2632,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R Z651 u69 69),(R Z7780 u116 116),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u100 Z1797 100),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R Z4859 u12 12) u76 76)⟩,⟨Z894,(R u57 Z2095 57),Z3388,Z5067⟩⟩,⟨⟨⟨Z87,(R Z5579 u124 124),Z87,Z87⟩,(R u7 Z1146 7),Z2434,Z3778⟩,⟨⟨(R u1 Z392 1),Z6923,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1566,(R Z2689 u36 36),(R (R Z4750 u12 12) u76 76)⟩,⟨(R u7 Z707 7),Z1893,(R u57 Z3022 57),(R (R Z4883 u12 12) u76 76)⟩,⟨Z947,Z2194,Z3498,Z5339⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5777 u124 124),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 (R u89 Z1271 89) 121),Z2463,Z3823⟩,⟨⟨Z485,(R Z7143 u116 116),Z485,Z485⟩,(R u1 Z1663 1),Z2827,(R (R Z4789 u12 12) u76 76)⟩,⟨(R u71 Z746 71),Z1931,Z3231,(R Z4935 u124 124)⟩,⟨(R u28 Z979 28),Z2243,Z3551,Z5423⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5486 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1032,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3663⟩,⟨⟨(R u7 Z314 7),Z6029,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u32 (R u28 Z1395 28) 32),(R Z2585 u54 54),Z3873⟩,⟨⟨Z609,Z7492,Z609,Z609⟩,(R u100 Z1753 100),(R Z2877 u87 87),(R (R (R Z4811 u12 12) u76 76) u124 124)⟩,⟨(R u89 (R u65 Z845 65) 89),(R u71 Z2019 71),Z3352,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5544,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1103,Z2407,Z3738⟩,⟨⟨(R u7 Z341 7),Z6888,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u126 (R u94 Z1533 94) 126),(R (R (R Z2660 u113 113) u116 116) u123 123),(R (R (R Z4041 u12 12) u76 76) u124 124)⟩,⟨Z657,(R u100 Z1846 100),(R u57 Z2940 57),(R (R Z4863 u12 12) u76 76)⟩,⟨Z911,Z2141,Z3425,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1197 32),Z2439,Z3789⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R Z6990 u116 116),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,Z1598,Z2719,(R (R Z4762 u12 12) u76 76)⟩,⟨(R u7 Z716 7),Z1902,(R u57 Z3032 57),(R (R Z4889 u12 12) u76 76)⟩,⟨(R Z966 u87 87),Z2206,Z3506,(R Z5380 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5788 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u121 (R u89 Z1279 89) 121),(R Z2480 u64 64),Z3829⟩,⟨⟨(R Z489 u76 76),Z7159,(R Z489 u76 76),(R Z489 u76 76)⟩,(R u65 Z1692 65),Z2848,(R (R Z4793 u12 12) u76 76)⟩,⟨Z758,(R (R Z1973 u104 104) u118 118),(R Z3235 u64 64),Z4944⟩,⟨(R u28 Z984 28),(R (R Z2264 u12 12) u36 36),Z3596,Z5430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5494,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1070 u69 69) u87 87),(R u62 Z2358 62),Z3690⟩,⟨⟨(R u71 Z319 71),Z6067,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u32 (R u28 Z1405 28) 32),(R (R (R Z2610 u113 113) u116 116) u122 122),Z3877⟩,⟨⟨Z629,(R Z7537 u116 116),Z629,Z629⟩,Z1779,Z2888,(R (R Z4820 u12 12) u76 76)⟩,⟨Z864,Z2038,Z3359,(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5560,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1125 u118 118),Z2423,Z3756⟩,⟨⟨(R u71 Z362 71),Z6893,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 (R u94 Z1545 94) 126),(R (R Z2665 u113 113) u123 123),(R (R Z4735 u12 12) u76 76)⟩,⟨(R Z678 u30 30),(R (R (R u100 Z1865 100) u104 104) u116 116),(R u57 (R Z2948 u25 25) 57),(R (R Z4869 u12 12) u76 76)⟩,⟨Z917,Z2161,Z3441,Z5221⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5738,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1227,Z2444,Z3800⟩,⟨⟨Z440,Z7049,Z440,Z440⟩,(R (R Z1604 u87 87) u96 96),(R Z2741 u54 54),(R (R Z4768 u12 12) u76 76)⟩,⟨(R u7 Z723 7),Z1914,(R Z3092 u64 64),(R (R (R Z4896 u12 12) u76 76) u124 124)⟩,⟨Z971,Z2222,Z3524,Z5402⟩⟩,⟨⟨⟨Z270,(R Z5830 u124 124),Z270,Z270⟩,(R u94 (R u89 Z1319 89) 94),(R (R (R Z2504 u104 104) u110 110) u128 128),Z3839⟩,⟨⟨(R Z515 u12 12),(R Z7263 u116 116),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1720,Z2854,(R (R (R Z4797 u12 12) u76 76) u124 124)⟩,⟨Z788,(R u7 Z1981 7),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4955⟩,⟨(R u28 Z988 28),(R u100 Z2273 100),Z3619,Z5459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5468,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1002,Z2316,Z3642⟩,⟨⟨(R Z294 u69 69),(R Z5855 u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u28 Z1347 28),(R u57 Z2518 57),Z3860⟩,⟨⟨(R Z540 u76 76),(R Z7305 u116 116),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u100 Z1739 100),Z2863,(R (R Z4804 u12 12) u76 76)⟩,⟨(R (R Z810 u76 76) u96 96),(R u7 Z1992 7),Z3319,Z4961⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5501 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1076,(R u62 Z2367 62),Z3713⟩,⟨⟨(R u71 Z331 71),Z6744,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1469 u25 25) u30 30),Z2620,Z3882⟩,⟨⟨(R Z647 u69 69),Z7659,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1791,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R Z4851 u12 12) u76 76)⟩,⟨Z887,(R Z2055 u36 36),Z3384,(R Z5049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5574,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1141 7),Z2431,Z3763⟩,⟨⟨(R Z386 u104 104),Z6898,(R Z386 u104 104),(R Z386 u104 104)⟩,(R u32 Z1557 32),Z2677,(R (R Z4746 u12 12) u76 76)⟩,⟨Z689,(R (R (R u100 Z1870 100) u104 104) u116 116),(R u57 Z3019 57),(R (R Z4878 u12 12) u76 76)⟩,⟨Z941,(R (R Z2188 u110 110) u122 122),Z3471,Z5330⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z5750 u124 124),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u121 (R u89 Z1265 89) 121),Z2454,Z3809⟩,⟨⟨Z473,Z7124,Z473,Z473⟩,(R u32 (R u28 Z1623 28) 32),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z4784 u12 12) u76 76)⟩,⟨(R u71 Z740 71),Z1924,(R u62 Z3182 62),(R (R (R Z4903 u12 12) u76 76) u124 124)⟩,⟨Z976,(R (R Z2239 u105 105) u123 123),Z3546,(R Z5417 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5479 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1020 u92 92) u116 116),(R (R (R Z2342 u105 105) u110 110) u125 125),Z3649⟩,⟨⟨(R u7 Z306 7),(R Z5869 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u89 Z1381 89),Z2576,Z3864⟩,⟨⟨Z545,Z7453,Z545,Z545⟩,(R u100 Z1750 100),(R Z2874 u87 87),(R (R Z4808 u12 12) u76 76)⟩,⟨(R u1 Z823 1),(R u7 Z1997 7),Z3335,Z4978⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5541,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1088,Z2403,Z3732⟩,⟨⟨(R u7 Z338 7),Z6885,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u94 Z1475 94),Z2634,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z652,(R (R Z7789 u104 104) u116 116),Z652,Z652⟩,(R u100 Z1799 100),(R u57 Z2933 57),(R (R Z4860 u12 12) u76 76)⟩,⟨Z902,(R u57 Z2097 57),Z3390,Z5164⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5582 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),Z2435,Z3780⟩,⟨⟨(R u1 Z398 1),Z6937,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1579,(R Z2690 u36 36),(R (R Z4752 u12 12) u76 76)⟩,⟨(R u7 Z710 7),Z1894,(R u57 Z3029 57),(R (R Z4884 u12 12) u76 76)⟩,⟨Z952,Z2196,Z3501,Z5363⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5781 u124 124),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 (R u89 Z1274 89) 121),Z2472,Z3824⟩,⟨⟨Z486,Z7148,Z486,Z486⟩,(R u1 Z1666 1),Z2830,(R (R Z4790 u12 12) u76 76)⟩,⟨(R u71 Z748 71),Z1937,(R Z3232 u64 64),Z4938⟩,⟨Z980,Z2245,Z3589,Z5424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5488,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1044,(R u62 Z2351 62),Z3665⟩,⟨⟨(R u7 Z315 7),Z6031,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u28 Z1398 28),(R Z2586 u54 54),Z3874⟩,⟨⟨Z620,(R Z7510 u116 116),Z620,Z620⟩,(R u100 Z1754 100),Z2878,(R (R Z4812 u12 12) u76 76)⟩,⟨(R u65 Z849 65),(R u71 Z2021 71),Z3353,Z5014⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5550,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 Z1107 94),Z2408,Z3739⟩,⟨⟨(R u7 Z343 7),Z6889,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u126 (R u94 Z1535 94) 126),(R (R (R Z2661 u113 113) u116 116) u123 123),(R (R (R Z4042 u12 12) u76 76) u124 124)⟩,⟨Z663,(R u100 Z1848 100),(R u57 Z2942 57),(R (R Z4864 u12 12) u76 76)⟩,⟨Z913,Z2151,Z3427,Z5208⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5715 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1205,Z2440,Z3793⟩,⟨⟨(R u65 Z424 65),Z7001,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1600 u87 87) u96 96),Z2735,(R (R Z4763 u12 12) u76 76)⟩,⟨(R u7 Z719 7),Z1903,(R u57 Z3033 57),(R (R Z4890 u12 12) u76 76)⟩,⟨(R Z968 u87 87),Z2207,Z3517,Z5381⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5809 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u121 (R u89 Z1280 89) 121),Z2487,Z3830⟩,⟨⟨(R Z492 u76 76),(R Z7163 u104 104),(R Z492 u76 76),(R Z492 u76 76)⟩,(R u65 Z1698 65),Z2850,(R (R Z4794 u12 12) u76 76)⟩,⟨(R u32 Z768 32),(R (R (R Z1974 u104 104) u110 110) u118 118),Z3257,Z4945⟩,⟨(R u28 Z985 28),(R (R Z2267 u12 12) u36 36),Z3609,Z5454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5496,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1072 u69 69) u87 87),(R u62 Z2360 62),Z3691⟩,⟨⟨(R u71 Z320 71),Z6071,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u32 (R u28 Z1407 28) 32),(R (R (R Z2612 u116 116) u118 118) u122 122),Z3878⟩,⟨⟨Z632,Z7597,Z632,Z632⟩,(R Z1787 u36 36),Z2897,(R (R Z4821 u12 12) u76 76)⟩,⟨Z871,Z2044,Z3372,Z5042⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5564 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1132 7),Z2426,Z3757⟩,⟨⟨(R u71 Z363 71),Z6894,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 (R u94 Z1546 94) 126),Z2667,(R (R Z4736 u12 12) u76 76)⟩,⟨Z679,(R (R u100 Z1866 100) u104 104),(R u62 (R u57 Z2966 57) 62),(R (R Z4870 u12 12) u76 76)⟩,⟨Z924,(R (R (R Z2183 u105 105) u110 110) u122 122),Z3443,Z5234⟩⟩,⟨⟨⟨Z141,Z5740,Z141,Z141⟩,(R (R Z1229 u87 87) u96 96),Z2446,Z3801⟩,⟨⟨Z447,Z7059,Z447,Z447⟩,(R Z1605 u87 87),(R Z2744 u54 54),(R (R Z4769 u12 12) u76 76)⟩,⟨(R u7 Z725 7),(R Z1919 u69 69),(R u62 (R u57 Z3125 57) 62),(R (R Z4897 u12 12) u76 76)⟩,⟨(R u28 Z972 28),Z2224,Z3528,(R Z5406 u124 124)⟩⟩,⟨⟨⟨Z286,Z5844,Z286,Z286⟩,(R u94 (R u89 Z1320 89) 94),(R (R Z2505 u104 104) u128 128),Z3840⟩,⟨⟨(R Z517 u12 12),Z7294,(R Z517 u12 12),(R Z517 u12 12)⟩,Z1729,Z2856,(R (R Z4798 u12 12) u76 76)⟩,⟨Z799,(R u7 Z1984 7),(R (R Z3261 u125 125) u128 128),Z4956⟩,⟨Z989,(R u100 Z2279 100),Z3620,Z5464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18822 ok18822)
