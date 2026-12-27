import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s35619 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 7896026213243641315372) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 8634112170965712289876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 7453223280784909303834) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 864791193073483830) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 981890277923356724) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1103496268921569316) (lf 7449747535) (lf 7449747535)) (node (lf 15906513073) (lf 7969822192339821985828) (lf 15906513073) (lf 15906513073))) (node (node (lf 12013723795) (lf 4832264216) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 117659958689846) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106587159) (lf 7969687071156861091852) (lf 48934106587159) (lf 48934106587159)) (node (lf 3178761) (lf 7305793459875714990136) (lf 3178761) (lf 3178761))) (node (node (lf 120409073901723) (lf 1026906483658752028) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581215) (lf 136352327729216) (lf 1581215) (lf 1581215)) (node (lf 999920078253801626) (lf 7231871355800711905300) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408183))) (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 9150449846254446313516) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 136354072559706) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 7969903251635556663322) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385035) (lf 589835) (lf 385035) (lf 385035)) (node (lf 1062946280693858444) (lf 1117004865827602484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 1103489673193881656) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 7453277330577507614758) (lf 2023603) (lf 2023603))) (node (node (lf 116558702747794) (lf 1116994970222805016) (lf 116558702747794) (lf 116558702747794)) (node (lf 100617327796375) (lf 8486367067296275890234) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 6789167508031340363788) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326223) (lf 7969885260326791331908) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682651) (lf 8486340029205837201436) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115221553312) (lf 14227767368) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610245099679) (lf 7674728321559367811092) (lf 122610245099679) (lf 122610245099679)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 116557561364504) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8043735273822407524396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1103483073171226636) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 7305739403486046912544) (lf 1941733) (lf 1941733))) (node (node (lf 1695903) (lf 1026940571136852058) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 16643981364) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1103500669920936016) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 7674755353052736733222) (lf 16712130775) (lf 16712130775))) (node (node (lf 819742003734659206) (lf 963886874261880856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 136351925076026) (lf 4362543157) (lf 4362543157)) (node (lf 66526426882121) (lf 5903633724897170210836) (lf 66526426882121) (lf 66526426882121)) (lf 3326235)) (node (node (lf 6375612447) (lf 7896161312436369653788) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 15704342600) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772475619) (lf 6789140491931134230550) (lf 15772475619) (lf 15772475619)) (lf 3178833))) (node (node (node (lf 598033) (lf 1053928084040663068) (lf 598033) (lf 598033)) (node (lf 102816082665643) (lf 9150611975841031946284) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301381) (lf 1103490770423824406) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943823) (lf 7305658340891777351716) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940557) (lf 981870486713761816) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 918834384642572342) (lf 1466419) (lf 1466419)) (node (lf 121510599237843) (lf 8781316788803793485836) (lf 121510599237843) (lf 121510599237843)) (node (lf 16376496348) (lf 7453313364872084783152) (lf 16376496348) (lf 16376496348))) (node (node (lf 5972893717) (lf 1053968763756265496) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 9150503900445091135552) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 6051252713483388846100) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 87045020344130017658339344) (lf 8486529180390187106332) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 954875284410613892) (lf 125358016593996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676901) (lf 7674737329858134196246) (lf 15906676901) (lf 15906676901)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 837764093523214380) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 8486484176279750525014) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 8191102050933888303130) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 1116994971498381370) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 1116998268757737524) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1103478676869480486) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 7674728330355460833316) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 126450682724376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 119858981978166) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232641372183) (lf 7231844329804901122060) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 8781532985775163473976) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539944263818) (lf 7084369465202851627036) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532079) (lf 8634112159970596012096) (lf 1532079) (lf 1532079)) (node (lf 14832853197) (lf 7969741118750436147220) (lf 14832853197) (lf 14832853197)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 1026915279751938092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 136354743648356) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 6789140497428692369440) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9961593105864873607178) (lf 981896878281670732) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449485359) (lf 1035944469373550644) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 1103500668310323256) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1108019663920054450) (lf 7453313359374526644262) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237015) (lf 1026926274868150296) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 981886979388538938) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 7305703363693911605260) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277077) (lf 7674755370644922777670) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 8633941003393546321948) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1117009263874179144) (lf 5033746499) (lf 5033746499)) (node (lf 14967038111) (lf 6051225692985136201750) (lf 14967038111) (lf 14967038111)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 1138712) (lf 10000375941) (lf 10000375941)) (node (lf 466983) (lf 8634031084182186917932) (lf 466983) (lf 466983)) (node (lf 44535388872717) (lf 1103496267310956556) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 8781478929385495396384) (lf 15906676909) (lf 15906676909))) (node (node (lf 139277) (lf 15301959780) (lf 139277) (lf 139277)) (node (lf 4362477615) (lf 837769591081353270) (lf 4362477615) (lf 4362477615)) (node (lf 14430134467) (lf 5903624713299868942348) (lf 14430134467) (lf 14430134467)) (node (lf 2023607) (lf 7969930279830390702118) (lf 2023607) (lf 2023607))) (node (node (lf 7896026205551422750854) (lf 1053958868151468056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120639541) (lf 963875879145504832) (lf 8120639541) (lf 8120639541)) (node (lf 48933972287513) (lf 7453160227091591118868) (lf 48933972287513) (lf 48933972287513)) (lf 3178785)) (node (node (lf 10805829787) (lf 8486457122796149047324) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 1117018059967332424) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 6789149499130388987926) (lf 15772442787) (lf 15772442787)) (lf 3342673))) (node (node (node (lf 221195) (lf 11543863340) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 954863182198259764) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793800333) (lf 1103472079396962336) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958095) (lf 7453250307880231714852) (lf 1958095) (lf 1958095))) (node (node (lf 936845490254913676) (lf 1053928081825431576) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550856883) (lf 12214403126) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785941) (lf 6493929530858903093260) (lf 121510330785941) (lf 121510330785941)) (node (lf 1958111) (lf 8781478938181588418608) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 8412670166292385923136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558295504352788506) (lf 6789122476433113088020) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326251)) (node (node (lf 106113677893777) (lf 9150638988642703196188) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276964839556) (lf 8486529206778466173004) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808365639) (lf 6051252716781923729434) (lf 61029808365639) (lf 61029808365639)) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 7527136367765052981292) (lf 15235113123) (lf 15235113123)) (node (lf 5973286983) (lf 128657222615126) (lf 5973286983) (lf 5973286983)) (node (lf 16711999717) (lf 7453277323980437848090) (lf 16711999717) (lf 16711999717))) (node (node (lf 6346382602072256233604) (lf 1026926277217255488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 119852807815220) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1103496269055787046) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 7674755351953225105444) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 100060390408216) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 136351656640566) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 7969714092754625363980) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 7674755362948341383224) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 100066027552796) (lf 18143888236565) (lf 18143888236565)) (node (lf 864793395251757214) (lf 981896874993221704) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 14832738461) (lf 7453277320681902964756) (lf 14832738461) (lf 14832738461)) (lf 3506491))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 7822338316140471222316) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 9150621013826612281444) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458690218) (lf 6789149504627947126816) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433745) (lf 1117004867103031372) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 14362001460) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 1103492972534120516) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 8781478932684030279718) (lf 2023543) (lf 2023543))) (node (node (lf 10256632915856673923090) (lf 589848) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 31339772813337) (lf 1053944574500208698) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 7453313345080875483148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227927)) (node (node (lf 720662262378037388) (lf 981870486714122268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 1053959967663112264) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 8191048005539336503318) (lf 7181475939) (lf 7181475939)) (lf 3244363))) (node (node (node (lf 13221666949) (lf 837755301926486044) (lf 13221666949) (lf 13221666949)) (node (lf 1333096279248781348) (lf 119858310889516) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1495239061920055308) (lf 1103483073708097556) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 61030076833839) (lf 7969885240535582031904) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 270353) (lf 16644137080) (lf 270353) (lf 270353)) (node (lf 106114751783085) (lf 7527136373262611120182) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 6493920523659648335884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 7453313361573549899818) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 14630469656) (lf 2214797335) (lf 2214797335)) (node (lf 8120639513) (lf 1053947873035092032) (lf 8120639513) (lf 8120639513)) (node (lf 136903762043093) (lf 6125012668180596998164) (lf 136903762043093) (lf 136903762043093)) (lf 3326241)) (node (node (lf 10671579287) (lf 117658213859356) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 8486457149184428113996) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542244) (lf 7453250300183650320406) (lf 195719848542244) (lf 195719848542244)) (lf 3473749))) (node (node (node (lf 1269899) (lf 105562176487476) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 1035927976698888244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707800064226900869260) (lf 1103496268653133856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 7305703376888051138596) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 954857684640038936) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 112162400469046) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 6051225687487578062860) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 7969876242132420296752) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 94568469331996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 117660629778496) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 7674566191972782178324) (lf 121510733439179) (lf 121510733439179)) (lf 3309873)) (node (node (lf 864779649745649808) (lf 954857684640104492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 47834057990211) (lf 9150548947436481200212) (lf 47834057990211) (lf 47834057990211)) (node (lf 13208400238163494748198) (lf 7231844337501482516506) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375461)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 3557138469) (lf 105564659515436) (lf 3557138469) (lf 3557138469)) (node (lf 5973352521) (lf 9150639020528540401750) (lf 5973352521) (lf 5973352521)) (node (lf 1925227) (lf 8191183115727181119514) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980775231620) (lf 112159514787912) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 136347495497780) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1103492970789290026) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 7231889380094826070054) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670547) (lf 981884780365135896) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 864793387868880954) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 7231871351402665394188) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 7969930289725995352120) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635348) (lf 7822257242551085383708) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953526449) (lf 1053954470104891464) (lf 12953526449) (lf 12953526449)) (node (lf 1576312102422429726) (lf 7674674278363839266836) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3178821))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 819750800901554310) (lf 8486421102795223040044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 1103469879031496716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941739) (lf 7453250305681208459296) (lf 1941739) (lf 1941739))) (node (node (lf 1695883) (lf 1053958870366240852) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1035947767908483124) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1103496271203270726) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 7969876236634862157862) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044239291965458) (lf 954875276826345496) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 66524816023607) (lf 117660227125306) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 7969876222341210996748) (lf 1777753) (lf 1777753)) (lf 3162395)) (node (node (lf 990879889489035404) (lf 1053928081825792028) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161633475) (lf 1053962166686400584) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 7969714098252183502870) (lf 15504023779) (lf 15504023779)) (lf 3440973))) (node (node (node (lf 1368199) (lf 963856091493089308) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 126455380754476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793849541) (lf 1103473178237517846) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648378493358686254) (lf 7969930276531855818784) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5436088337) (lf 85765396856856) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 105565330604086) (lf 12953460909) (lf 12953460909)) (node (lf 1531272257522516036) (lf 7453151215494289850380) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 7674755355251759988778) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972893719) (lf 15435874328) (lf 5972893719) (lf 5972893719)) (node (lf 136352328261814) (lf 112163071557696) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006221012) (lf 7305604288900155785236) (lf 136354006221012) (lf 136354006221012)) (lf 3408169)) (node (node (lf 14966579351) (lf 125354795368476) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 9150548943038434689100) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 7453313350578433622038) (lf 15369789637) (lf 15369789637)) (lf 3490135))) (node (node (node (lf 42334217805837) (lf 1138740) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1035930175722176564) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1103483074781839396) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 7231952429390097743908) (lf 1958065) (lf 1958065))) (node (node (lf 10403094675) (lf 1035922479140667416) (lf 10403094675) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 8486457137089800208438) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9002984002601856041108) (lf 7231817308207136849932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 7674755358550294872112) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 819740897712701468) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953542815) (lf 8634058116775067467840) (lf 12953542815) (lf 12953542815)) (node (lf 122610245001371) (lf 6493992585651732906004) (lf 122610245001371) (lf 122610245001371)) (lf 3473717)) (node (node (lf 2617548835) (lf 1053936877918650412) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511682) (lf 128657088397396) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577847527) (lf 7969714100451206758426) (lf 16577847527) (lf 16577847527)) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 100067101294636) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442438) (lf 9150621005030519259220) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143526599) (lf 6789149501329412243482) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112709673787525) (lf 12214951990) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351106279510458404) (lf 12885426228) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 1103500666968145956) (lf 5302214727) (lf 5302214727)) (node (lf 1712305) (lf 8781478931584518651940) (lf 1712305) (lf 1712305))) (node (node (lf 14161207443) (lf 119852807651352) (lf 14161207443) (lf 14161207443)) (node (lf 11437233557518980268054) (lf 8412679167994082541622) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 52232775721031) (lf 6051252709085342334988) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 7453367412465659838520) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 1035913683047710748) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550856879) (lf 8486529200181396406336) (lf 12550856879) (lf 12550856879)) (node (lf 990912328639266970) (lf 7305658332095684329492) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424567))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 918828887084433452) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 8634112174264247173210) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245323) (lf 8781559990880253329434) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385055) (lf 1138760) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 981901273039798324) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1103490772705525816) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 7969786164642314584102) (lf 1859795) (lf 1859795))) (node (node (lf 116558232961156) (lf 105557948629016) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282290327) (lf 918836583665827898) (lf 12282290327) (lf 12282290327)) (node (lf 118211661586583) (lf 7231889365801174908940) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178773) (lf 8781541999571487998020) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 7527136358968959959068) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1026937269984591944) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 7674737328758622568468) (lf 14967070927) (lf 14967070927)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 117657073008664) (lf 4630618117) (lf 4630618117)) (node (lf 319525) (lf 116559775957036) (lf 319525) (lf 319525)) (node (lf 44535388921925) (lf 1103489670241091596) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941709) (lf 7453313356075991760928) (lf 1941709) (lf 1941709))) (node (node (lf 1695919) (lf 1035947770391609434) (lf 1695919) (lf 1695919)) (node (lf 1958063) (lf 1053967664244621364) (lf 1958063) (lf 1958063)) (node (lf 14295916739) (lf 1103512764549021776) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 7969903258232626429990) (lf 16712130743) (lf 16712130743))) (node (node (lf 963857191810515078) (lf 14227767320) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737953542169) (lf 9150611983537613340730) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 6124994653782087483412) (lf 48934106505241) (lf 48934106505241)) (lf 3440925)) (node (node (lf 2080595991) (lf 8043735265026314502172) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 16643981384) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 7231862349700968775702) (lf 15504007363) (lf 15504007363)) (lf 3211601))) (node (node (node (lf 598041) (lf 1116978478823964700) (lf 598041) (lf 598041)) (node (lf 129204361732267) (lf 9150638997438796218412) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 1103496267982045206) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 7453232293481722200100) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879587985) (lf 10469212184) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 954863182198407222) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 5682272791614206427148) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577847519) (lf 7674674293757002055728) (lf 16577847519) (lf 16577847519))) (node (node (lf 3825475609) (lf 1117021358502264856) (lf 3825475609) (lf 3825475609)) (node (lf 32439015923739) (lf 7896161332227578953792) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275530) (lf 6125039689778361270292) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244331)) (node (node (lf 10625473221738958618640) (lf 8634103132980131954716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1026932878448541828) (lf 126457528238156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369543845) (lf 7674755344256643710998) (lf 15369543845) (lf 15369543845)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 7822257251347178405932) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 9150566962934502342742) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 6789167515727921758234) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293049477) (lf 954868683179196480) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 112155286896692) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1103483074916057126) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 7969876235535350530084) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 128649974415384) (lf 1220629) (lf 1220629)) (node (lf 11437512781245968597014) (lf 125356540198966) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 103367511432038939215151174) (lf 7305631306099873546252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 7453376419664914595896) (lf 3178765) (lf 3178765))) (node (node (lf 8043618171440365453450) (lf 819740898920677404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532063) (lf 9150620994035402981440) (lf 1532063) (lf 1532063)) (node (lf 14832853149) (lf 8191102047635353419796) (lf 14832853149) (lf 14832853149)) (lf 3391803))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 1035922479140896812) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509478091) (lf 128658296356966) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 7453223284083444187168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187979) (lf 13691347020) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1053958868151468084) (lf 3154468903) (lf 3154468903)) (node (lf 1513254010252525584) (lf 1103503966845255736) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2040053) (lf 7674674288259443916838) (lf 2040053) (lf 2040053))) (node (node (lf 47830836387863) (lf 1116998268757737496) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 12482838586) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 7453277316283856453644) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326229) (lf 7969930297422576746566) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682645) (lf 9150449837458353291292) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 981902372551442504) (lf 13356277955) (lf 13356277955)) (node (lf 1004422578034032798) (lf 6272586621870053474326) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 128652189450264) (lf 11074117765) (lf 11074117765)) (node (lf 401445) (lf 9150539918246993887276) (lf 401445) (lf 401445)) (node (lf 1495239061920104516) (lf 1103503963892465676) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906480301) (lf 7305793446681575456800) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 15435874315) (lf 2214731789) (lf 2214731789)) (node (lf 4362477613) (lf 102266795671606) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 6051198665889813790732) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7305703380186586021930) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768341) (lf 1117009263874179096) (lf 18143619768341) (lf 18143619768341)) (node (lf 66524279119897) (lf 981890277923422272) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426865689) (lf 7969669061156398088212) (lf 66526426865689) (lf 66526426865689)) (lf 3211553)) (node (node (lf 10805829783) (lf 8634031075386093895708) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 1053968763756265544) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8634112179769926238370) (lf 7453232285785140805654) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375445))) (node (node (node (lf 352267) (lf 1035922481624170540) (lf 352267) (lf 352267)) (node (lf 129205167055019) (lf 981884780365135924) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886822541) (lf 1103483074513403936) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958063) (lf 7969759141945038684196) (lf 1958063) (lf 1958063))) (node (node (lf 1204243) (lf 1116978477548142616) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1026920777310076982) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 7231799293808627335180) (lf 117112149942421) (lf 117112149942421)) (node (lf 16510730462) (lf 7305793455477668479024) (lf 16510730462) (lf 16510730462))) (node (node (lf 50031738724379) (lf 774704902646890524) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824107) (lf 8486457142587358347328) (lf 12550824107) (lf 12550824107)) (node (lf 122610379350227) (lf 7231844334202947633172) (lf 122610379350227) (lf 122610379350227)) (lf 3391789)) (node (node (lf 864779649745649808) (lf 864785690750517292) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 9150611993433217990732) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 6125039693076896153626) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 7822284272944942678060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 136353804124246) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040039) (lf 7305739400187512029210) (lf 2040039) (lf 2040039))) (node (node (lf 7526974222789667537028) (lf 1035933476740448320) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 589876) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 1103512761730449446) (lf 14966989007) (lf 14966989007)) (node (lf 1666396739890462770) (lf 8781559996377811468324) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801187861) (lf 918834384642424856) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639143) (lf 8486529194683838267446) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748119) (lf 6125057699778824273932) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 7969903268128231079992) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236557) (lf 8486322014807327686684) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 13690830920) (lf 1581121) (lf 1581121)) (node (lf 995415378645057692) (lf 7969786154746709934100) (lf 995415378645057692) (lf 995415378645057692)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 7896125292435443646508) (lf 3691372583) (lf 3691372583)) (node (lf 129207314800843) (lf 9150639028225121796196) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458493610) (lf 7453232291282698944544) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695889) (lf 963886877818667092) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 1035945568885194804) (lf 11879702695) (lf 11879702695)) (node (lf 114912791199888) (lf 1103496271069052996) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147495) (lf 7305793449980110340134) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044749778962) (lf 125351037042712) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 66524279136309) (lf 1116994970222919738) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 7674674273965792755724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079)) (node (node (lf 990879889489084564) (lf 10469572636) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624729795) (lf 14630469704) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 6051252714582900473878) (lf 7181492323) (lf 7181492323)) (lf 3293515))) (node (node (node (lf 13221798021) (lf 864776899422322716) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8486484153190006341676) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1103489670777962516) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493627318350) (lf 7674755349754201849888) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 401425) (lf 1035953267949748324) (lf 401425) (lf 401425)) (node (lf 11879702701) (lf 7822284278442500816950) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 6789068428839538032652) (lf 1744981) (lf 1744981)) (node (lf 1693419988264353848) (lf 7969822195638356869162) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 31338296188951) (lf 1035947767908483096) (lf 31338296188951) (lf 31338296188951)) (node (lf 136902151184567) (lf 1116998268757803072) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006221012) (lf 6272586620770541846548) (lf 136354006221012) (lf 136354006221012)) (lf 3227943)) (node (node (lf 1302683) (lf 8412679153700431380508) (lf 1302683) (lf 1302683)) (node (lf 125907840311491) (lf 9150539935839179931724) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 6789194535126662774806) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490133))) (node (node (node (lf 1400971) (lf 9328721972) (lf 1400971) (lf 1400971)) (node (lf 8633913991695816810634) (lf 1116992771199516724) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854109071898132620) (lf 1103473179177041956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 7453277329477995986980) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 963864884028997656) (lf 5570207763) (lf 5570207763)) (node (lf 837769598262853778) (lf 8412634131997808754742) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 6125012663782550487052) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 7453376415266868084784) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957988797898440714) (lf 8412490002516081475612) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 102816283967642) (lf 9150548936441364922432) (lf 102816283967642) (lf 102816283967642)) (node (lf 121510733373595) (lf 7969714097152671875092) (lf 121510733373595) (lf 121510733373595)) (lf 3375413)) (node (node (lf 105563922088080) (lf 981879282806980652) (lf 105563922088080) (lf 105563922088080)) (node (lf 12027664488512367419458) (lf 119860995244116) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16040911075) (lf 7305631313796454940698) (lf 16040911075) (lf 16040911075)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 6778363941) (lf 8412580083304722071596) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 125358956118106) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 7453367395972985421850) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 117657073008712) (lf 253969) (lf 253969)) (node (lf 1062946280693907620) (lf 13690830900) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 1103496269324222506) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 7453250308979743342630) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 12214255640) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 7527136375461634375738) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 7453232280287582666764) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 8191327247407931654200) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 7896044218846057807900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953526433) (lf 1117004865827602504) (lf 12953526433) (lf 12953526433)) (node (lf 1576312102153994270) (lf 7969822183543728963604) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3195205))) (node (node (node (lf 303109) (lf 85771235328024) (lf 303109) (lf 303109)) (node (lf 1035923583015338118) (lf 8633995055385167888428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456714) (lf 1103472078054785036) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726117) (lf 6789194540624220913696) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302663) (lf 981902375839809622) (lf 1302663) (lf 1302663)) (node (lf 1433771) (lf 15301640244) (lf 1433771) (lf 1433771)) (node (lf 6107619411) (lf 1103500669249847366) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7453376409769309945894) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171532435) (lf 13690830872) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655833) (lf 9150548933142830039098) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603593) (lf 7674755338759085572108) (lf 48934106603593) (lf 48934106603593)) (lf 3195163)) (node (node (lf 1302559) (lf 1116978477548503068) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1117012562409111624) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 6125057705276382412822) (lf 15772459235) (lf 15772459235)) (lf 3457357))) (node (node (node (lf 1630343) (lf 981870490002604060) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 128654404042796) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1103478675795738646) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503516619794991923246) (lf 6494001601647080685604) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 819740897712504856) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 8412580088802280210486) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522515988) (lf 7674512144379207122956) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 7969903260431649685546) (lf 2007277) (lf 2007277))) (node (node (lf 2214797333) (lf 15704342552) (lf 2214797333) (lf 2214797333)) (node (lf 16644513974) (lf 8412634137495366893632) (lf 16644513974) (lf 16644513974)) (node (lf 16644776150) (lf 7453178241490100633620) (lf 16644776150) (lf 16644776150)) (lf 3457321)) (node (node (lf 1826975) (lf 126454307012636) (lf 1826975) (lf 1826975)) (node (lf 125907840311429) (lf 119860458373196) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789605) (lf 7969822184643240591382) (lf 15369789605) (lf 15369789605)) (lf 3178841))) (node (node (node (lf 80999653353768227677749252) (lf 125353654517812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 105557948629044) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1103489671851704356) (lf 5436465227) (lf 5436465227)) (node (lf 16040730801) (lf 7305739405685070168100) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013707411) (lf 1116987273641295896) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 8634031089679745056822) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002017000365523092) (lf 7305604284502109274124) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 7969903263730184568880) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 85766739230748) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581243) (lf 125357211287616) (lf 1581243) (lf 1581243)) (node (lf 120410684874907) (lf 7969732111551181389844) (lf 120410684874907) (lf 120410684874907)) (lf 3506485)) (node (node (lf 2885984291) (lf 1116987273641361452) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 136353669906516) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911047) (lf 6125057707475405668378) (lf 16040911047) (lf 16040911047)) (lf 3539301))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 8412535047308448284716) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 9150639019429028773972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526567) (lf 7453232287984164061210) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 12483387450) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 1026926274868150324) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 1103503965503078436) (lf 6375989323) (lf 6375989323)) (node (lf 130857723101360) (lf 7305793448880598712356) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12013756563) (lf 426008) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695334) (lf 8486466144289054965814) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 52232775720983) (lf 6272613637970259607564) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 7674728341350577111096) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 1053928081825628188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550856863) (lf 8634103152771341254720) (lf 12550856863) (lf 12550856863)) (node (lf 999919527894007962) (lf 7453232284685629177876) (lf 999919527894007962) (lf 999919527894007962)) (lf 3473719))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 954857684640268332) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385855918090) (lf 126459138850916) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130307900137643) (lf 6125057710773940551712) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647199) (lf 128652189450312) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 14227767348) (lf 3288719403) (lf 3288719403)) (node (lf 44535523156041) (lf 1103492971728814136) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859763) (lf 7231952430489609371686) (lf 1859763) (lf 1859763))) (node (node (lf 954848892909928580) (lf 981890277923356696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577388711) (lf 954865381221662778) (lf 16577388711) (lf 16577388711)) (node (lf 135804653068487) (lf 7453250294686092181516) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195157) (lf 7969930296323065118788) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230805) (lf 105563585773596) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 1035944469373550664) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 7674755343157132083220) (lf 14967070879) (lf 14967070879)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 119856096296984) (lf 4630683653) (lf 4630683653)) (node (lf 3825606695) (lf 8412670155297269645356) (lf 3825606695) (lf 3825606695)) (node (lf 44535388921869) (lf 1103490769752735756) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941677) (lf 7674674284960909033504) (lf 1941677) (lf 1941677))) (node (node (lf 7600842271574581133446) (lf 1053962168901124186) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 1117018059967332404) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 5534689831825006821388) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 8191264187117543702566) (lf 2023655) (lf 2023655))) (node (node (lf 963870385950048390) (lf 1026937269984591896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023605) (lf 9150639005135377612858) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882073) (lf 6493929535256949604372) (lf 66526426882073) (lf 66526426882073)) (lf 3490077)) (node (node (lf 6375596059) (lf 116558702215196) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 1035953265466703944) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 7969732112650693017622) (lf 15504007331) (lf 15504007331)) (lf 3244369))) (node (node (node (lf 1188989885655154692) (lf 963864887586111532) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 102815948431523) (lf 100060390408244) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301325) (lf 1103472078994309146) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958119) (lf 7969741127546529169444) (lf 1958119) (lf 1958119))) (node (node (lf 14027071633) (lf 1026906483658555416) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 963870381587365942) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 6051207673089068548108) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023663) (lf 7969822198936891752496) (lf 2023663) (lf 2023663))) (node (node (lf 5972959257) (lf 774704901304713244) (lf 5972959257) (lf 5972959257)) (node (lf 172627285393450) (lf 8043735284817523802176) (lf 172627285393450) (lf 172627285393450)) (node (lf 1558297154224275482) (lf 6272613642368306118676) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260715)) (node (node (lf 10625612834976808763408) (lf 9150611967044938924060) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1026937276495052932) (lf 128656551526476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074083391570215076) (lf 8191264178321450680342) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490139)))) (node (node (node (node (lf 548875) (lf 3162479) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 102266124582956) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 125358687682646) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 7453250302382673575962) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 963875882433953856) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577771) (lf 116553870278708) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1103489671985922086) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7674737337554715590692) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 136347495333912) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639155) (lf 126456051843126) (lf 12416639155) (lf 12416639155)) (node (lf 103367511432038939215151126) (lf 7453205258689818394636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 7674737348549831868472) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539877081226) (lf 7527091322972686172188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1499311) (lf 954875276826345544) (lf 1499311) (lf 1499311)) (node (lf 14832804045) (lf 6494019607249497178132) (lf 14832804045) (lf 14832804045)) (lf 3440955))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1053936877918814252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 136354877866086) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207851638955) (lf 7969732118148251156512) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187975) (lf 1035940073810214988) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1117009263874179124) (lf 7449468971) (lf 7449468971)) (node (lf 1513254010252492816) (lf 1103512762938409016) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007269) (lf 7969822193439333613606) (lf 2007269) (lf 2007269))) (node (node (lf 47832447000599) (lf 112155286896664) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 1026922976333332538) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 7969786150348663422988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 8781623065464292442182) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682637) (lf 954848888547246108) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 14362001480) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 6789095455934860443670) (lf 1859683) (lf 1859683)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 774704907143184412) (lf 13221601413) (lf 13221601413)) (node (lf 466981) (lf 117659287601196) (lf 466981) (lf 466981)) (node (lf 1495239061920104460) (lf 1103512759985618956) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 7674728328156437577760) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 15704612970) (lf 3288473613) (lf 3288473613)) (node (lf 3288702993) (lf 9150422830154240180278) (lf 3288702993) (lf 3288702993)) (node (lf 14698569923) (lf 6124985642184786214924) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7453277332776530870314) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910037) (lf 14362001432) (lf 1677910037) (lf 1677910037)) (node (lf 4362543129) (lf 12885491776) (lf 4362543129) (lf 4362543129)) (node (lf 66526426767385) (lf 5903651739295679725588) (lf 66526426767385) (lf 66526426767385)) (lf 3244321)) (node (node (lf 1319071) (lf 9150539909450900865052) (lf 1319071) (lf 1319071)) (node (lf 97926681079912863791333380) (lf 1117021358502264904) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 7969741119849947774998) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 614411) (lf 1053936880133685292) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 12214255668) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898132676) (lf 1103489671583268896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943847) (lf 6789194542823244169252) (lf 16040943847) (lf 16040943847))) (node (node (lf 1543675923) (lf 94561490010136) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1035927976699035702) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 7674521151578461880332) (lf 121510599237829) (lf 121510599237829)) (node (lf 991297) (lf 7453367408067613327408) (lf 991297) (lf 991297))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824091) (lf 8634031095177303195712) (lf 12550824091) (lf 12550824091)) (node (lf 122610379350219) (lf 7305631310497920057364) (lf 122610379350219) (lf 122610379350219)) (lf 3457325)) (node (node (lf 88521290514576) (lf 94562832252972) (lf 88521290514576) (lf 88521290514576)) (node (lf 43435608825923) (lf 9150639015030982262860) (lf 43435608825923) (lf 43435608825923)) (node (lf 13208400242012121219142) (lf 6272613645666841002010) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342687)))) (node (node (node (node (lf 9518817198302440800260) (lf 3482023) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1351717) (lf 7896071249239915102252) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 8486529212276024311894) (lf 5436416069) (lf 5436416069)) (node (lf 2040037) (lf 7453313352777456877594) (lf 2040037) (lf 2040037))) (node (node (lf 7527046280383705464964) (lf 1053947874981527616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 125351037042740) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 1103483075184492586) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 7969930278730879074340) (lf 2023669) (lf 2023669))) (node (node (lf 83417800140907063963435012) (lf 954863182198259736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416639127) (lf 9150611981338590085174) (lf 12416639127) (lf 12416639127)) (node (lf 122610110881991) (lf 7969732107153134878732) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326221) (lf 8191264197013148352568) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 8633895967397272535068) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953509409) (lf 1026932871938015304) (lf 35737953509409) (lf 35737953509409)) (node (lf 1826911) (lf 7305739396888977145876) (lf 1826911) (lf 1826911)) (lf 3408193))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 6912663591) (lf 112161729380396) (lf 6912663591) (lf 6912663591)) (node (lf 129207314768067) (lf 1103463281961631756) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 7674593220167616217120) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302667) (lf 14228217940) (lf 1302667) (lf 1302667)) (node (lf 1450159) (lf 1117010363385823284) (lf 1450159) (lf 1450159)) (node (lf 1728595) (lf 1103500669115629636) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7453367402570055188518) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044238889312274) (lf 128649974579224) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 4362543159) (lf 9150503897146556252218) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 7969822179145682452492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293463)) (node (node (lf 990879889489084556) (lf 1026906483658915868) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161600707) (lf 1026940568519524424) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 6789122477532624715798) (lf 6913024067) (lf 6913024067)) (lf 3342667))) (node (node (node (lf 882795696851353733) (lf 918820095219302428) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 32438613270563) (lf 8634058105779951190060) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301387) (lf 1103496267847827476) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503516619794991923246) (lf 8191264183819008819232) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 663569) (lf 1117021359777448042) (lf 663569) (lf 663569)) (node (lf 12953460911) (lf 7896071254737473241142) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369429) (lf 7231790286609372577804) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130745) (lf 8191183124523274141738) (lf 16712130745) (lf 16712130745))) (node (node (lf 48930482233367) (lf 1117012562409111576) (lf 48930482233367) (lf 48930482233367)) (node (lf 12886417590) (lf 7822338327135587500096) (lf 12886417590) (lf 12886417590)) (node (lf 14564376788) (lf 6789095454835348815892) (lf 14564376788) (lf 14564376788)) (lf 3260711)) (node (node (lf 14966579355) (lf 9150548916650155622428) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 117661435084876) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 7453277321781414592534) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539285))) (node (node (node (lf 1663115) (lf 116557561364532) (lf 1663115) (lf 1663115)) (node (lf 8633913990596238000266) (lf 102259413696564) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854107422429315212) (lf 1103475378200330276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958125) (lf 7674638258362913259556) (lf 1958125) (lf 1958125))) (node (node (lf 1812127763) (lf 11543085080) (lf 1812127763) (lf 1812127763)) (node (lf 1387139475112869924) (lf 8043735279319965663286) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9003002018649834406084) (lf 6272586616372495335436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227907) (lf 7674737344151785357360) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 8633850931400998748188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953542839) (lf 119859653066816) (lf 12953542839) (lf 12953542839)) (node (lf 122610245066955) (lf 6125057704176870785044) (lf 122610245066955) (lf 122610245066955)) (lf 3391797)) (node (node (lf 105563922071696) (lf 11543150636) (lf 105563922071696) (lf 105563922071696)) (node (lf 12027736546106405347394) (lf 125358553464916) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15504007367) (lf 7453205266386399789082) (lf 15504007367) (lf 15504007367)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 1335429) (lf 1335429)) (node (lf 6778429477) (lf 8486367059599694495788) (lf 6778429477) (lf 6778429477)) (node (lf 50033081294923) (lf 126458467762266) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630363545429098570) (lf 7453376403172240179226) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385041) (lf 119856096297032) (lf 385041) (lf 385041)) (node (lf 1062946280693907596) (lf 1035940071326974004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 1103500667370799146) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 6789194543922755797030) (lf 2023651) (lf 2023651))) (node (node (lf 85771907383428) (lf 102259413696536) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388647) (lf 8043645209526441345082) (lf 12282388647) (lf 12282388647)) (node (lf 135804250415255) (lf 7969741114352389636108) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260687) (lf 8781623057767711047736) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 102265050841116) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953460897) (lf 963886874261880904) (lf 12953460897) (lf 12953460897)) (node (lf 122610245099727) (lf 7305793440084505690132) (lf 122610245099727) (lf 122610245099727)) (lf 3227973))) (node (node (node (lf 565253) (lf 9328558104) (lf 565253) (lf 565253)) (node (lf 1035927981061849222) (lf 9150503889449974857772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 1103473177566429196) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726093) (lf 7453277327278972731424) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695879) (lf 14362435670) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 15435874356) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1103512763877933126) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 7674737338654227218470) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 1035940071326973976) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639543) (lf 125356808634426) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882133) (lf 8781559983183671934988) (lf 66526426882133) (lf 66526426882133)) (lf 3244315)) (node (node (lf 2214846491) (lf 8633995046589074866204) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 15301640264) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 6272631657866327261206) (lf 15369789635) (lf 15369789635)) (lf 3490125))) (node (node (node (lf 139269) (lf 10470121500) (lf 139269) (lf 139269)) (node (lf 90068884532267569981440010) (lf 136350985551916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 1103483073842315286) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943847) (lf 6789149506826970382372) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805715085) (lf 864776894657298456) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 8486367065097252634678) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 7969660049559096819724) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 7231952435987167510576) (lf 2007261) (lf 2007261))) (node (node (lf 48930482233365) (lf 16643981336) (lf 48930482233365) (lf 48930482233365)) (node (lf 136352328261814) (lf 8486421113790339317824) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644776148) (lf 7674539170375017906196) (lf 16644776148) (lf 16644776148)) (lf 3522857)) (node (node (lf 1318945) (lf 128653330300956) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 8486484170782192386124) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 7305793441184017317910) (lf 125909316706469) (lf 125909316706469)) (lf 3277145))) (node (node (node (lf 81000833945388945089052676) (lf 128652189450292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 918839882200645684) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1103490771363348516) (lf 5436465223) (lf 5436465223)) (node (lf 1941713) (lf 7453313358275015016484) (lf 1941713) (lf 1941713))) (node (node (lf 14161191059) (lf 100059182432280) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112755220) (lf 9150539923744552026166) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9003002018649834291348) (lf 7453178237092054122508) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 8191264192615101841456) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 954848888547082268) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581239) (lf 126456722931776) (lf 1581239) (lf 1581239)) (node (lf 999920078253867210) (lf 6494001592850987663380) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522869)) (node (node (lf 2886000675) (lf 7084369473998944649260) (lf 2886000675) (lf 2886000675)) (node (lf 963883583311200390) (lf 8634103163766457532500) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 6272631660065350516762) (lf 16040911015) (lf 16040911015)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 9150404810258172526636) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 119861129461846) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 7969741122048971030554) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112710479126669) (lf 1053944576715079738) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510409228) (lf 1035933474257109044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 1103512761596231716) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 7453367401470543560740) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 125351036878872) (lf 14161240211) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 9150548930943806783542) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 48934106488855) (lf 6789122472035066576908) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 7969876246530466807864) (lf 3260681) (lf 3260681))) (node (node (lf 8043492070650799079562) (lf 1116978477548339228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532087) (lf 9150611986836148224064) (lf 1532087) (lf 1532087)) (node (lf 14832853205) (lf 7674593213570546450452) (lf 14832853205) (lf 14832853205)) (lf 3522871))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 125355869642914) (lf 11543314476) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385788735498) (lf 128658162139236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 6493992592248802672672) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647215) (lf 963882479772155980) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1026937269984591924) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 1103496270263746616) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 7305739406784581795878) (lf 1728691) (lf 1728691))) (node (node (lf 116558702747780) (lf 12885426200) (lf 116558702747780) (lf 116558702747780)) (node (lf 16577388695) (lf 963872580610621498) (lf 16577388695) (lf 16577388695)) (node (lf 122609976533143) (lf 7969759128750899150860) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227925) (lf 8781623064364780814404) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230797) (lf 8412580074508629049372) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 1053958868151468104) (lf 5033730115) (lf 5033730115)) (node (lf 14967038159) (lf 5903651740395191353366) (lf 14967038159) (lf 14967038159)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 1105944) (lf 4630814725) (lf 4630814725)) (node (lf 401447) (lf 8486457131592242069548) (lf 401447) (lf 401447)) (node (lf 42336231399437) (lf 1103492968776024076) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7969822190140798730272) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 1117012563684425818) (lf 1187857) (lf 1187857)) (node (lf 3288719405) (lf 1053968763756265524) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 5682263784414951669772) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 8781559997477323096102) (lf 2023639) (lf 2023639))) (node (node (lf 963870386419851398) (lf 1035944469373550616) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825639449) (lf 954868679756546112) (lf 3825639449) (lf 3825639449)) (node (lf 66526426865737) (lf 6789077440436839301140) (lf 66526426865737) (lf 66526426865737)) (lf 3522845)) (node (node (lf 6375596055) (lf 8412670146501176623132) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 1053967664244621384) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 6494001593950499291158) (lf 15772442819) (lf 15772442819)) (lf 3260753))) (node (node (node (lf 106507) (lf 981879286095626284) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 918834384642424884) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323533) (lf 1103483074110750746) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 6789167521225479897124) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 1035913683047514136) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 981884780365283382) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 6272568601973985820684) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023647) (lf 8191183127821809025072) (lf 2023647) (lf 2023647))) (node (node (lf 5973155865) (lf 6715389547731715719196) (lf 5973155865) (lf 5973155865)) (node (lf 172627285393434) (lf 116561118134336) (lf 172627285393434) (lf 172627285393434)) (node (lf 1558297154224209946) (lf 6493974571253223391252) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309867)) (node (node (lf 106113677910173) (lf 8634112140179386712092) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172895966150788) (lf 136353133035596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 8781559988681230073878) (lf 1892455) (lf 1892455)) (lf 3162463)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 9150422824656682041388) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 126458199326806) (lf 5436416071) (lf 5436416071)) (node (lf 1892581) (lf 6789194537325686030362) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 12886040640) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 117653516124212) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1103492970520854566) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 7969885242734605287460) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 864791188308672536) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 128655075131446) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110882003) (lf 7674566187574735667212) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244301) (lf 7969885253729721565240) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 7822239228152575868956) (lf 1286173) (lf 1286173)) (node (lf 1499295) (lf 963882476215304264) (lf 1499295) (lf 1499295)) (node (lf 14832803997) (lf 7453250299084138692628) (lf 14832803997) (lf 14832803997)) (lf 3473723))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 125355869642884) (lf 1116987273641525292) (lf 125355869642884) (lf 125355869642884)) (node (lf 129206375243971) (lf 136355146301546) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071986469458690250) (lf 6494001599448057430048) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302673) (lf 1053954472319729740) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 981902372551442484) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 1103490773510832196) (lf 14027448525) (lf 14027448525)) (node (lf 2007253) (lf 8191183122324250886182) (lf 2007253) (lf 2007253))) (node (node (lf 47830836371475) (lf 116553870278680) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655861) (lf 1035930175722291258) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 7231952416195958210572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211543) (lf 8781587038866296668234) (lf 3211543) (lf 3211543))) (node (node (lf 121506572181645) (lf 963856087936204828) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 1026938369496236104) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 7453178242589612261398) (lf 6913040483) (lf 6913040483)) (lf 3195211))) (node (node (node (lf 11074183301) (lf 85771235524636) (lf 11074183301) (lf 11074183301)) (node (lf 466993) (lf 9150548925446248644652) (lf 466993) (lf 466993)) (node (lf 1495237412451287052) (lf 1103472078591655956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076833871) (lf 7674737335355692335136) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 16644104312) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 864791188845625398) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 6272559594774731063308) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 7969786166841337839658) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346069) (lf 1026938369496236056) (lf 48929945346069) (lf 48929945346069)) (node (lf 8120705081) (lf 1035933474257174592) (lf 8120705081) (lf 8120705081)) (node (lf 12691760790363645214744) (lf 6051225691885624573972) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277089)) (node (node (lf 14966595743) (lf 8043744272225569259548) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115943860034904068) (lf 116561923440716) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 195719848542276) (lf 6494019608349008805910) (lf 195719848542276) (lf 195719848542276)) (lf 3424597))) (node (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 1026920777309929524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 1103492970118201376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943823) (lf 7231916400593078714404) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812111379) (lf 94562832187416) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1053942375476953142) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 8191029985643268849676) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162371) (lf 7674728336952530599984) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 7822194192156302082076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550758555) (lf 9150539929242110165056) (lf 12550758555) (lf 12550758555)) (node (lf 122610379350171) (lf 7453205263087864905748) (lf 122610379350171) (lf 122610379350171)) (lf 3522861)) (node (node (lf 105563922088092) (lf 918828887084269612) (lf 105563922088092) (lf 105563922088092)) (node (lf 56630687899719) (lf 117661971955796) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 6789122479731647971354) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 3557072931) (lf 8043645201829859950636) (lf 3557072931) (lf 3557072931)) (node (lf 5973286981) (lf 9150611998930776129622) (lf 5973286981) (lf 5973286981)) (node (lf 16644882660) (lf 7674674281662374150170) (lf 16644882660) (lf 16644882660))) (node (node (lf 7527046286980976582794) (lf 1116998269764829248) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 126450682888244) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 1103489672254357546) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 6789167522324991524902) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 963870381587218456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577405111) (lf 9150639002936354357302) (lf 16577405111) (lf 16577405111)) (node (lf 122610110881943) (lf 6789149493632830849036) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 8781560007372927746104) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 9150404801462079504412) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187618644951072) (lf 1035940071326974024) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 12913148743045081579550) (lf 7453313349478921994260) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3547567))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 10847144912193109418018) (lf 8412634126500250615852) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8043708269824413548682) (lf 1103466580496564236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071985919098699946) (lf 7969741125347505913888) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433739) (lf 1035944471856726100) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 14630469684) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 1103512763743715396) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7674728331454972461094) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044239291973655) (lf 136347495497752) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 35737953558553) (lf 116560715481146) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 8191183108030599725068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326231)) (node (node (lf 990878240020267148) (lf 1035913683047874588) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235342531) (lf 1035947767908483144) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 7453205264187376533526) (lf 6913024035) (lf 6913024035)) (lf 3391821))) (node (node (node (lf 1237127) (lf 954848892238331932) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 125355869110316) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1103500665894404116) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493627121710) (lf 8781559994178788212768) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 3288604689) (lf 774704900767711256) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 8043645207327418089526) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 7305577262904345001996) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 7453367404769078444074) (lf 16711884985) (lf 16711884985))) (node (node (lf 3825410071) (lf 15301640216) (lf 3825410071) (lf 3825410071)) (node (lf 136352328261814) (lf 8043699256020504772672) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006221012) (lf 7231817312605183361044) (lf 136354006221012) (lf 136354006221012)) (lf 3309863)) (node (node (lf 1302679) (lf 119857237147676) (lf 1302679) (lf 1302679)) (node (lf 125908377247941) (lf 8486466156383682871372) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848296484) (lf 7969786155846221561878) (lf 195719848296484) (lf 195719848296484)) (lf 3359063))) (node (node (node (lf 1155085) (lf 117657073008692) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 12482723892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898083468) (lf 1103478676735262756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958097) (lf 7969786163542802956324) (lf 1958097) (lf 1958097))) (node (node (lf 10134659219) (lf 1026915279751708696) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869908) (lf 116560447045686) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002018649834406036) (lf 6789095450437302304780) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260675) (lf 7969885249331675054128) (lf 3260675) (lf 3260675))) (node (node (lf 87421711769747) (lf 9150359765465805717532) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953542831) (lf 8486484164185122619456) (lf 12953542831) (lf 12953542831)) (node (lf 122610245066907) (lf 6272631656766815633428) (lf 122610245066907) (lf 122610245066907)) (lf 3424565)) (node (node (lf 1335331) (lf 1035922479140732972) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854519879) (lf 126458065109076) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15504007335) (lf 7674566195271317061658) (lf 15504007335) (lf 15504007335)) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 8633941012189639344172) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 128657491050586) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098538) (lf 7674755346455666966554) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647185) (lf 1105992) (lf 647185) (lf 647185)) (node (lf 1062944631225090188) (lf 1053954470104891444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 1103492971191943216) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 7305703377987562766374) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 12482723864) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388631) (lf 105565599039546) (lf 12282388631) (lf 12282388631)) (node (lf 122609976631495) (lf 8191102043237306908684) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293455) (lf 7674737355146901635140) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 8412553052910864777244) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 981901273039798344) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070935) (lf 7453367392674450538516) (lf 14967070935) (lf 14967070935)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 102263909990424) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 7896161321232462676012) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058124478159274122) (lf 1103475376589717516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 7231952427191074488352) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433759) (lf 14630871130) (lf 1433759) (lf 1433759)) (node (lf 1433767) (lf 15704342580) (lf 1433767) (lf 1433767)) (node (lf 14430150867) (lf 1103496271471706186) (lf 14430150867) (lf 14430150867)) (node (lf 2040055) (lf 7969885243834116915238) (lf 2040055) (lf 2040055))) (node (node (lf 118209782210711) (lf 1117004865827602456) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136281) (lf 128655343566906) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106603545) (lf 5682272796012252938260) (lf 48934106603545) (lf 48934106603545)) (lf 3277083)) (node (node (lf 2214846487) (lf 9150503880653881835548) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 15435874376) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 6493992586751244533782) (lf 15369789603) (lf 15369789603)) (lf 3539277))) (node (node (node (lf 204817) (lf 1026906486276390940) (lf 204817) (lf 204817)) (node (lf 96218878664867) (lf 8486529189186280128556) (lf 96218878664867) (lf 96218878664867)) (node (lf 130305886871693) (lf 1103489670912180246) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958123) (lf 7231871364596804927524) (lf 1958123) (lf 1958123))) (node (node (lf 11879456909) (lf 963856087935844376) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 9150449851752004452406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 8191020978444014092300) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1941725) (lf 7305739412282139934768) (lf 1941725) (lf 1941725))) (node (node (lf 3825410069) (lf 1035953265466703896) (lf 3825410069) (lf 3825410069)) (node (lf 16644571321) (lf 8633995066380284166208) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 7969687075554907602964) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 35736342732825) (lf 136349911810076) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276964839618) (lf 9150566957436944203852) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676933) (lf 7674728322658879438870) (lf 15906676933) (lf 15906676933)) (lf 3359067))) (node (node (node (lf 81000834017446539126980612) (lf 136348502523956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 954868679756480564) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1103492970386636836) (lf 6376005711) (lf 6376005711)) (node (lf 1941681) (lf 7674674287159932289060) (lf 1941681) (lf 1941681))) (node (node (lf 10403111059) (lf 105557411659800) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 8043744286519220420662) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 7674539165976971395084) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 8781560002974881234992) (lf 3383707) (lf 3383707))) (node (node (lf 120409073885339) (lf 10469408796) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581231) (lf 128655746220096) (lf 1581231) (lf 1581231)) (node (lf 999920078253867162) (lf 6789149498030877360148) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359031)) (node (node (lf 6644129827) (lf 7527091331768779194412) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177349128326) (lf 9150611997831264501844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 6493992588950267789338) (lf 16577781959) (lf 16577781959)) (lf 3408231))))))
set_option maxRecDepth 524288 in
private def p35619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cea0c3c071030d06160388184831701c40c5440180b61002201c05b08050ff602d83fc9ed30ecc7b44f3780b23cda850c2c32029427e0b281e2a13b072c3aac0570ea9426e03480ef032205ba84cc2471d35425e2e38032a12b0a14849c7790edb20543b6473b82b6064439d81e0a123191c370508f81ba07b282fc05703960502686c64b05351d963b28193032233623b2cd0d032a35ba39dc06b0e9e1d2c40788350eca1cec82f508d8bc60f8a845c7c10955422606e8f50880b016c202508789fe40a636b855a8e7f40a439f47b58f261ed239cc8330e714216076814b0261420e03881d520f5420607c8032a0e70164839507f839603127a0c0731e811c76249868481531c74054507d81ce1244062507b81ce41e624980c4a0ef400403f4729901e1ca283ac40f095141ce2fe823a8e2f1e8438046f181521bc438b46fb80da1bec82950719fd21e8a837c18f03d541b640c87fea0d70ea4825506981ce419a3d7c8350f5d419e03982b1018910ee03a843a9feb0b6c06247a581523fd4099471b81521c5c38d883310461c043d2906580ca001c1f9443f80ea10fa831c05905660312830c415094d417e12e800f02dd41762f5871ea0b711042545059806e01fa38fc0a90e3e415e3f588110cb141563828762a0a711ec1d49051881e0fd2827c0e105411c8639080a8a09b0544099504b8c36109a824c7050f8940ae0a8902aa08f1c5c0544819906e2064349504584060a82821c04f0239410613c82dea07f1cc439e47678fd61d9a7f3c0731fcd40f602b81d90a2e050a3cec8230f3940ee101829ca07303dc7ea47ab8f261eaa7dfcfbf202d400680080a8a06f080c11247198e3202a27a9c47f015212b47a98716a06b00e4068819100ca1c9408a503381be0b7a7f9c2011fe540c6368835a9f97015c7e5502f819201ec032902d8e0a1c3a7e6c0591f991dd641b87748f1720dc3c5502b81a206fc0f081310e621d32814c80f0ec9409e36b835ea04b1f243c98714a0471d9c3f58712a00f037c14882de93d326a437689e8929301bc06f8291200d242e474890b1556043c4c248e991d2043408889ca91d3252408988e8a0430acc11c501f8ef21d6e40a875a9f9b0acc7e647e1906e1f82414c82b1051407638f80a88f9b20dc3e6501b85ca0bda80cc2e506cd405e17282f49fa303747e847258e4a20d43815015892a0312806c16b1fc53f5602b81d71fa93f8e172900c8ec309640548fe30ec11d7e419875ea027076c062501183fa17ac11b475390461d4a382c8230e09403e0548ff50271403617a900b9f6e0d9a3c4c8390f11402607281f28eeb1dd417a470d906a1c327ebc6931fae1fc2803c04b0121401641a8760a00706f40c980a900fa400638b88330e151bee3d580a90df61c827ffc71b01513ff641187a49ff70ea428483f89ff301d47fbc48f01891dc63b880a88e63208c3984ff58e62208c38d47718e3a3dcc09846f98df21dc27e8c06f03523f42396c8330e593f4e0548fd30e013fce15f8059062608e27f8c80f0e7d3fbe1c981e09fdb070c0984feb857e0ca27f4c8350e753f9e10182768de31bc47f2c7c109511e8641987a09fc720d438c4fe18e92078a7efc0a91fa61d220c4c07103113f7605782de8eab03dc0a047338e66203c3aa4fdb8e963f6641a87249faf20e440b422f80e608ba7b3c0751ecd1d5e37c8756900f20dc4034fd5862a0502117c2bb04e5089e113801d045d063603880ff03193f4e41987169fa301240484fcf80b20afc7e6c20104713f2e0eb81409f93007c01882248f0f01c40c646fd8dfa1e1a7dbcfb70f113f1e35785510db13f16105820d0d513e5e2c88f969f87021c23b4fc182d606627dfc8271f7b20dc3ba46c38d861aac1a986d89f77081c0194fb9809608a23bfc8390efd3ede41c87729f6b12e426d4fb385c63ec611a83049037206c3494faf89621a123e7c82b0f9d1f7e08286a88dff1bfc3ef85628f231f943f787909f5b1f2c7d5c8390fbd3ea607182de9f4f1a543704fa58aca3e8e34987e31056206a285c50b0faf1f2c41c87d69f433e643544f9f85ee1d0e3a1877790561dda7cec2dd05aa03127cdc6750dc13e66016802f0b953e5e0f4808703693e5634b8f429f270aec1374f918b1a191c1eb846c9f1f14ec7c6c4b709b13e2e00d802f07c13e26102820306e53e1e1b9807304060aec1384f858a4e147c0844f83839a07b27c0c0fb023914d61d985349eff01d424b83b3087d3df607b811c9ef70474016822a9ef312740ec85270b553db67ae8f6d0a653dde02d83ff0d960ff27bac7a71ee7203c3994f7187fe3dbe2fa85ff0d513db63638f5c9ed702e405e8032840f081410386a89ed3016c24b83fc9ecf126421f4f658dae15727b1c4a101893d8634e86a30a613d7e2498f5d839e16aa7adc6c718253d6623d84aa8fcf072c0f641f590661f9a0f7c1f5015e07ba7abc6ab0d7e1b627aac0bf03e13d4e41987c08a6b01d424b84368a5f14d434f852e9ea3073c0f64f4b80ea0eb47a54f4f89223d3602d83ab07fd3d2e229848f086d3d2624883fc9e8f192c7a2c6991e8716443704f41857a09ca79fc20904dd1fce41b87f29e7b107c2b44f3b820e061a79cc4c3098a00ca79bc2090572090279ac4bb0ac53cce5b8854116993cc6580854115d10cd611a833504a1) (ReplayFast.packedGroup 6 0x13fc1f890f286c701a40de80f521ea39cc02580d1193e0d8c77d902b1b2206447f0872d0fde1bbc09983a309fe3d241f68ef286c7105c2088eed06c63bca815c6d706be0d6c18b839305fe063c815436380960d8a87ac15b02a2364481c8dd4a1df03440de90f51baa0c5481c8d910322090c739804b21de3fba87ac069055607f407a82431ce6012c87790f1007a3bb42f18227045609e401882590ec640143988719026611e423e84ff21e70ff477950f180ca1c0439687ef0dde04cc23c847d09020e8c27f8ef31dfe17ec20250ef993e105420784191dda3bcc77d85e30dae185c85e85ff09c643b6103822aa1d704cc7b98014a1d306b484c50e7892212ca84cc67d0dc107fe0ff9098a1cb185411350e38f26195a870c03107c507fe12381fea1bf1aac37050dd9fc604520ffc1ff1c09436e2848138a1b31fbc7f050d789ae045a81fc133207e05c286ad0870721434e1b08390a1a300b400d82248e7f05bc39f825ca19f0d840b750cd8b1a1b82863ce53090211fc72b86e91ca9430e103822ca14f034c20c90a6a16703740f9508f8dee1dca845c3910d8e421e16186eaa0a31fbc845504b874a0fd2761c39b20f91cee233809487831b1c3754255858603120ffd08f1c66093c75481ff02b6430a0ffc24f1d52035c15282551a36431c13e8193006e40e403d8dcb0e1e1c2c07a873103fe20548438ec284ab093c1258e6301ae323c152804b209609e416582551b0a203c113802d0bc20f040d786e087830244092809901c23e4212ac1bd00d6064407780390e76078412a874d0e921bbc38287270746019408b83c109a63ad42f183e4a0973aa4731904b20a2361481c8dcb01ea433476186d706b60d7c17f839320554146731904b20a11f663ec881ca0a300e40778ea9037a01ac8288dcb062a075c7ea8147005e040c0808fef21a23b0c28b86d70a363b1486790b31d7543467f090d108f21fba7f7c039037a0194383874f1fde0d52868cc8f08223dc475d5051807203bc75490cd1d861b5c867872d20a22052867c723022e134c2ae50cd837a07fc7f0504b80963aa4647818f03220c5c6c241ff8e5a07fc82550cb88ca1b8218bc8231f0204742ed80fd0d520c5c36a835aa19303d40de870f0e161c4439887390e9e04c40b781e105fe0d841c98390a18f035c68d827d032606f46c2803f00f61c44862c74f03c5430e6c281510a0340e46e543638bc6118c1d583e283ff03d4396875f102a096c12c86bd0a020d8c0ff83050dfa1a4a860c0e108c6025285fc5e3217b0eac1f250bb808207ec811c07b2046096285ac63f0539423e152908f1a3609f4066824f216a3aa285cc1170a7604ca85ac39b1a3600dc0e6806b216a40e46e5835506be070c17f86d71d8605647f6872f1ee61c3438380a900f601fc032818f094a07ac0728ec0a16b0e6c68d8037039a36140ca807b0e1e1c2c398875f04b60d8485a90b7872202c40f950b585fe0c546e5814d1fd942ce24487eea16311fc2408ec50dd23b1a857c0e503d9423e1258e63039a423a856c1ad0dc10ebe1d883af0d510a5e025829708d60252855c1c50fdd423e02580dd191e423c0d686e1052e190c04a50a988d61b82853c481095142161cd80dd20fb07340f950778efe1dca83ac2970dc141ae37082790bc2089a830c1230b1e06d282cc0e50965414627f855aa09b03dc821504b82a23fb239dc1bd0e75411e0339076a007032c8014f7180b63dc281ac0db20e91bee24186faa05f03548304ffb88fe12b27bdc06d209520e6036906a906f12147fd483581de40d2419c067205d20ae2c88f829047013c7bd48219e662e0240fc1bf2109206e02d907c902b06fc826481388fa4142408c06720b1203e027822482df01a40b7407f80ce01fa12cc06b04b105c6034817082eb01a40ba407b80ce01ea211c06d084510860368420884b01b4212407d80ce01f212ec06b04b9109e036842684b701ac12d417380d205ca406c82b1035200641588008f0720ac3c147f590561fd23dbc8370f6d1dae41b876a8deb208c37a472790461c9a3f7c833208d1bbe41986ee8f5b20cc406479790661eb23bec7970ef91dbe3cb876e8ebb1e5c3ae47478f2e1d1a3f2c7ef0fc91f663f787d88fa71fbc3e947bd8fde1ef23a2c7ef0e89202e40a880a9007205440147bb902a1eea3fbc8150fed1bde41c86f6900b20e440247fd90721ff23c9c79310251fb63c987ec8f931e4c3e4479f8f261e7a3f5c7eb10211fa640787e88fbb203c3ee474f901e1d3a379c8350de51e6e41a879a8d272084349481d903e1a4a40bc81d0d251bde40b8692802b1bdc00a46f58dea0052379c6f300291bbe3778014a14b0aec32f90a386f609da7f6c0f51fd9426e0de909aa04301648104fc78d823f1a7c9c0731f253e060278f809e93016c7a4443780ea10da04cc06f0131025603780948473016411c443980ea10e221ec0750879090602c8240847b016411e423b80b208ea11fc059047d09de039827684df01cc137427180e609c2139c07304e53cfe0398f3e84eb01cc13a44f78d5e13da1ffc05b07fd050602b8140828f015c0a3414980ae0522049c06f012502460378090812f01bc04b414580ae05120a1c0570285179635685e489fb1abc27e44f98d5e13e227ac6af09e913ee35784fa8db31aac36c4f3b80e2)) (q (ReplayFast.packedGroup 6 0x388c71c84a504f20b7c11480af1f120e42711c2b5039a0e447c4822a9c3f0e640c781931c72038c87e480f8732075c7bc83612136442471c431b84923b42149d04d009e03dc091858f039642740a1831b097e1b841038293101d129601b883300f612948004e1b873e42c2700c0370e5e3dcc3868fd90e0e01ec03e811700ca09e41e182270bc63b5a40fc0df21411cfe3b081ff00d607f415582b50e7e207c67e8037048609247008e1507323a446fa86831c3e386c03287010ebe09741b08f790cf236bc71181bf22093a4667e803701c60b7c34182791c36096482a8064903f1cfc15a82430492380470a8399200d1cfe15a82ab03fa1cfc0dd81bd0486092440f8e911c8634c4071839d05be09e483790229d231cfc0de81c5014a0aac0fe8e911d8239547bc83610dd2097472b90e30ed13a461cc873f0376442240fc81f194a39f48808e429c3b12742024d3d9d2232fc880481f87320ad480390851c551cfe15581fd00d6387412182490e7e34c473e8037103e02cc07180e71c863c440c9911f20463c0c13c80530bc608a40188d3d200611041f14d3d890211f478b8f0b0bf60ffa40fc2b500d6207c80e80a90ece1d3c12c827905be0e4c1ce8e430326078240fc6830cf23c442408f168e7f441c057881f1a7a449401b81930e7e3b1240fc399056a01ac80e8fff0ece1fac398825d06c23de41c882ff1fda195c33c8de68e7f441c07380b3015e0e6415a8d3d224a064c8118279094a3ca440f80ef1bc61cfc1b08f78903f03d439f836107223f8417f872d103d12962528eec9e533a446d28679101e3cbc01882270916183c1ff8f28a24b039c0718e53090219e472b510787320ad403582df04f209643b190050ece1c1438c87131a7a00dc408902300ca12940c7910703261a0c7294d3d8d0619e469d84811a79448e23f87eea193009c0a04e9389e61b8270ec0df056a090c1248e1d073232948508e7c9c43164432186e10d5a089a70ec0df055607f4035900705be09e4341867904b23a448648e929c37387c20c840f082a388470e8e1b0756014c2f183e507c613b433f8472a24300b408e511f806e1054224911d80ca446e816807ca233106403291178e121f2425651158cfe1b82889c61506bd44460ec8140a1ff19bc37550fb889212a2864d00509021c62858c1d703e541fe31c86e09c0b381416f4dd58c7237527bcc1d7056a0e6418a83909dfb18e4763c65f0c653b060de81c31b6d3aee08083729c0b09e412c4c8f80ae41fa3b0c1ff1d3643ec0ff8e051d361d8468d910f1c6606f487f80c9006e3bf47318c8f01ce3b0475d8ec59de6019275dc0c9006e10542078eb51d76014c2f183ab21620f8c385844100f9323e74d81ff1c0a1d8468d910f1c66323c0de90ff056a032401b80690cf23b1c16f8279204601ec007870b0e721fbc0b8848d0916157c7628ebb03b63de48648dca991f06f487f80c9006e01a41c981e10e9a1d2c3a787050e1a019403e8c8f21f602a2887d10d03fd1a0634086e0a16301a485887eea21b0734885c39d2213038c0f950ff831e064c71980e321fd43d61568ffea057030c2594c8f894a43d23b0ce0500d23a6c64781ff01be40ac71981bd01a21d8473190a19292012c8504761856a09340fd8ea907321d8416f502b83fe037c6479109035a0ad41ce902b05bd1d8613c86790d063b1c76082ad09021d82884c1ff1292398c1268ea901be441e1cf90fca20b12043f7510383b60e42880c0df1292012c14881ad06c6025287fc39d21fb07340f550fb855a19e476350f58d063b02878c2df218b191414f50bb86f2031285bc2b503b641ea850c291012a41ae3218f429c23076c708502b852a1b827f7c3a507e53a8633080c486c7190c37041ff83fe3a841b182491dc13d8e3c986549df7075c02b90a09df3050c01783fc9ddb078c03e870d0e953b361d783e49c7b0c9c18f86a89c230b0c7b14dd58b7618d26c8c7270e1d34ae31c8634993f0eac28a83ed893a0ff21b1c36303fe3a847088ecd193e34ac15581fd1df238f40de819301963bf473990f5006e408c13c83ed1b2240e40278dd501ea089c2f1902b1dda3bec20b8fef00c90fc639c817087db0aac0fe8193006e43d406581bd00d203bc7f0872d0dde1fbc83583f107da37527f7c0cb1de7431438343ed88f20e8c87a8c9f1fde3f541f6810302023dc477943f188f20e8c1f88814a0d70bfc18a81311ba93bf613f90ba9df33b347088d2b1df236440fe82ab193e090c739804f062e063c0d5906b20453be61cd81cd03fa0aac07781951df205840a68efb1baa0c540a385171dfa071439f8361216d3be615581fd032a408c13c82431ce60e6c0e68c9f1df2375418a905f028e0d74016801b020604043608229204f176c3544ef981de01a40e18ef9204e3bea77cc037019243c48048ef8a1e3106487850b98e0a1c9c39890b900c9408e01b80c9204543e61728364a1ef112403e50ef8b1a13da77fc4b7211d0d8e03781ff1d42384476681fd055601a48428e3d037a034487a90ef1df203841218e7321ee0d8c6ea805703ae40e46c880ef03223f843f786ef08f20e8c06282c31dfe12342458efd1de6149c1fe50f7809600f4776846321e7178c1f1803104550d8e07a90f501a206f4034836300ca1c0439687ef0dde04cc23c83a307e3) (ReplayFast.packedGroup 6 0x5ac0a88d4ca39b34fc66281931a81402e173883d108a0bdc0b5900a8faf21243eb88bca3970b9c195884910f20bdc3bd87d3235a22f48e4c4b70a7e136a3ebc6bd025a14fc087850d0fae136a8e3c21904ae39a620f8e689daf0f2412b841f1dad47162d88257083e18828e1c4db23830bdc8dfc77d0fa941860378027003201c483081b0a37b13042c151bb8dbe06d2864c0b5219117ce2f986a89bd701bc0388deb1aa2065c67951b980de006403980290dc237966f2829ea36f191414e478f84ae0da430f880b0f1d46d610d9134a36701bc039807119ea37b40cb8d52a36316c42e851af82d623128d6c07500e246ae263859f0b093b1e03a80731d8d46a603780711bde33dc0cb8d54a05b00dc032902d1021469e17b9077060d469636086d899ff065c0c88cfea347197c3424d11832a34428d0c2b9041208ea8cfc2b3232546760268094a33712747b851998f120d928cbc20f04221aa28cac6a904220dca8c9c201047546462f583f6a31f03d43d2518d887210fc2c4912ea31701b424287eea313075c8c3c31f0281461606f828b0129460e0e9836f0309460607181cd018945fe071917d839e03128bdc49f080545e6158828922ef080c1375175839a0ad41ce8390a2e7131c82651718b6217528b7c0531d9945b68a880c500e20dca8b5c445088633528b4c7cf1011459e1aa86d89b6f36dc1f9516599ba056466251638c6e18f421b5161893e1baa185c0e501ba336a181c3030d160c2a301c515076e1bac30183fea2bf00dc222807ca2bb103c1fb515b8ac210828acc04f0245455e3048240a2ab0ad41c8515381aa11ec3d250d7808a435a8a8c073057603128a7cf7f0a6a18f43184725882e135c3928064a29b04141b6859f0f0d1c96392811688cf119c3228094a297014c01951498d9a1aa28a3c2d70c964516044829ca2870a940fd827b04b145060e880ff029144fe28a913d893a100a895c497225544ee0e9836f05760e4289cc36f1f250a5614a80df012944de2c8808f037144d62d785d0a2671ff43f851318fe61742897c4c70afd049e07c81848243049c00d8120a25b130427a512b87660ffa894c5cf224f1fd440443e98c7e1b821efc3df003e0fa2892c0e10129443e3be82f4a20f161c26084f6a20b1a3c2e751018f9a1fcc2e7868d09b143f626084faa1c705fc0db50c78d9e14da858c4bf09f1428625f84f6a12f0f5c2f250859f6e406a83cc26906e541be2dd862ea0db1624218857ca0ab162c826c17f0afd40f63cd87c2a04716fc2de8032a00713042be4ff585a63fd2800c11303353f8613486309e5f0b643424f1585ca0da2789c20304e13bde2d886209db719143704569897215a2760c06f01ba031275dc5890b053a6e1d583fc9caf41b42f74e55809a024a729c04f045538e638687a29c37073c07290789c2b142441b8f7502713816396870a9bcf065c03d4de58d5a08aa6f1c5c10c5d376606684470086411a6e8c03d08160fd46dbc71700c936be6d78ef7082e3baa6d7c40b08223bc22cec59d1b2f131c2be4d8f83a203fc0c24c998c9611d240fc5771e7514060e88140894b03e40e4819d03090c6e1d5852707d90a4e0678043089201fa0ffc1850312041c2be405f83fe129402f8e9b19320a4c71c815b02a2363c6e880f7048639a4027904d103e4182149c31b19320e7c28082431cd20a4c1af8dd10dae056476d45019b1e05346e880e31c35017e252805f094a443c2808df502c6056c0a88e151ab640e46d74d498bd6196a280d10f03fe129428086831a9135be2e490969a930aac0fe806b056a09246a480af0376075c0ed8d9702a237646f28d6e9b2f0ad40358d971c8635be80e83991c0935261248d49055601ac6db8d6f01ee40e40a18f151c863c446f381c108fe146c3f78f0b0f82103c7fd4d6f84920aac0358ec11ca605446f18de51add394e15a82ab03fa01ac6cb8e43203a0e643b3825d06c20e4433c8d3a9b6f09246a48db701ee40e481e8de79c8605947894db7855601ac7608db7203a1fac72981510dd2195c6f34e53855601ac80e87eb0dd2195c72b4db7a18e05443748f2e9adf1fbc3e08063095935266b78d491faa3aec7bc4d979ca611fc72a4d6f9ade057c0ad8e429adf35bc0b18d969a933f846db815b1a913f860a681511add3f462e586a89c0b1d9c7024f2f9bc612046f34f2981c63f440d48049052a024c0938ed98b1a3a4635786e09c6701bc0db4de59bc611fc6f24e2b817e07ca711c58f0dc134ee36486ea8a03129469d8e3302c6056c0a88ea90a0236126e5c3b7076a1aa269dc4a51a763aa40ab8dcb03fe34f60e5910a9a7707fc637c39f01c641f23b0c465035a024a252c4a5019203540ff87610d0634ea3b0c4a501aa03443b081ff048634f4637881f1c5534f63418d3c9c3f12441ff473b852a1cea706c80d0fc6158a39fc6690dd5129639f81ff094a1d82700c2b505bd203e15a80e3073a0b7a252c31b056a38341cc82431cd2401c3418d251db200dc2528d8f009e387c88f8ed70bc6089c1158279006220cc20c83e509e23b6a252c399056a090c73490071a4a1a0c76c8e0d032a447c76b80530bc612946e88315101e388c7f48e390e9606f40f144a5848639a41cc82b5200e34943418ed91c1a065488f8ed70bc6014c0778e0100d2070c7f682ff0466))) (q (q (ReplayFast.packedGroup 6 0x14d24e3c1a3024d16762c484290b3925160e180f50322052c81f476984b23d8c3b4485f90be1952469c3dd009e1792466c6a9118b126c31383bb0871230e405861c918320143b948bf8efa20c436948bd917a22fc4728111138d22fe0868113128922f64838981021e2a9a45dc0570286009c06248b980b208ec01480c4916f0b9c0b58fa4916b16c42d98be891671994456c6c50dd522ae25f88a78d9e1aa217cc3c709be1f443ea87f70efa175434782f891370f1c442c5b10b9d1a26344868b238521f6263857d225614da43bc3c50b9d21ce0e6915090db1b7c435c1b50366012404a48678f7a1fe2432c5bb04c618c242ec6cf0a59216e3bb87f5220a0bda42cc5b12252187242ac7f1100a1872427c64b011e0a72426c04d0131212e752840b1d4d210e74b8ea90c363ac2420c5b1107f174441dd10f0ff51f5e454805f80be221233ac58d0d5e0d8a02fc83f11a2220c41e90c9017202ac037802b003233cc3eb805f1076210442191a5235a14e469b84b307c222d445188bf115612e41e184d90cea1f2c7d58563088a33b475b83011e09211673c8dc30602397a421d0c9107a220c67987d700be20ec42a8841817202d4037807300e2215c2c78fc7036a21942d58cef108621dc1988ed504fa0e74773483b80be1f5c41e8cf31106432441d88571f8e210442c483b90ba1f5c41e8cf31106432405a80ab004e006441d81ed023e216c0b58ec71089210605c80b500e222ec2d58d1e907720f467990c900de00ac00c91ad10ca22cc44d883b114e01e41e183e10ce920ee2c488cc8ceb33ac69783011a31017e3eb805f235a22f202fc7d7110620f48648675108222fc679807500e201cc02f80b50156009c00c8561109607b408f885b109a213c41d485b80e201bc6718deb23520c044398d3e90832104425cfc7117921064348257016a02ac013801903da047c420885c908b02d405580270032219c45d8fc703da047c42246759d8e19d42c8858f107a1afc36c859519e6220c86480b900ea00ac00c8073005201c430a861304520ffc375864d0cf20e840d585550a6e12d4435886d1172212c462805f10fa216c2b081111a9d21ae015801907ce0b9c460886b118622da435c07500e6230c43588ad1dae234a461c2e70d7616cc6aa48c19182230c2d886bb1aab08d472b46758d7e165435586750dc133b66aa8ced088633aa6aac445088e377a3ebc7d709fe20f405c80b50d7e1b6469185ab0dd63554355858f1f35355627f85549a6f16444664d2380de009c00c807110ae162c6b347d7816a1f5c441883d219202ac03881ed109204b4691885d02d622fa691cdad02c6369a68fc16b1c3236c41808e0899df34dc67783011a3d33ce05b88af805208e23ebc88300ea01c442b88af0b02160c2ca84b50fae22d2466c07500de00ac00c861507ca11bc33e84748faf13fc3eb885c915f20f435f86d90a72215c44186bd05ce01bc015801900e61b7c2c483e1114621a442e88b511560f0c03c84b71cce348c12b88cc8ceb19d437548558d7e155436c483f9106432441e8869115e355442e88570d5e355441f86e10b1a215241fc8570c72190c41f48af907a21a46aa807500e236a442e88b51d8e233412b8ed102d622fc2c186990dc201bc015801900e6190432188c907ce22ac1e480791a452156763883f90aa402c41f825719e52156039807110aa0cf445782571c15402e05b806f005201c403c823919c53b1e31c8ec69b5320f44348d551b5133ce037807300f20cf46904ce399ee338c1808cf29b531b7c41e885d1b52162445f816b1da23b1c4664ed180e601c412b833d1c1536a641e833d10ba22ac03c88b500ea01bc015801900e6348412b88cd1baa23241f383c91a5d35564418d55116a220c17386b700ea01cc424833f0a9636a436f85910b1622ac45f84b91cce233412b841f1da1399e03a80731baa18d446485ad079237b640e8dab8fa613626d4c06f004e00640388d67824606da6b2c6410dc1355603a80730d5e215c2c788bf10920cfc6aa8dd5119a095c768841f212222aa6aac879003201cc01488c9045a087c73382570dc218e44664d539ad235540c98cd29a9b1744682c7f70ef122a6037807305b246da43dc2e3021a0bda430c2e305ed217e3f5901c909f01d40398071109e375443082571b56354c0a58dec909f213c13c8019005201c4116885f043e353c6f4814b1b5121d66b08193199521ce0cb8da690ab21540b588a890b7086410d887a90a3086c8d8484590b6231412b884180e646cc4208193032a3592420d1b300de01cc66781911a0920fe8d78860905f1f4c41786d2907b20f41cd9060907b02dc01482391082214442e8857004e006408e80ab065602d4439883d107e21140b5887503da37aa43ac2431fc521ce086806310e5214642e884110ae0cac4418851201620fa42bc07500e2161c8de4851804e006408e80b7005208e405590c9016a01bc038885703da05446b3484190822144441485787364732420c85710ea20f4089884090eb043c086887490af20ec427811110ad214645a80270032047405b802904720cac6a688511076213c17382f70ee61dec3bf87d30736359c173815102ca0c1c34484da9acf358c12383991acd3536442802700320474055832b219202d403780712396402c0f691cd117e) (ReplayFast.packedGroup 6 0xcc17892b389961aa2958c6bf0e7d3eb625c85691f5a1362957cfa70e7d4ab635f836b0d514aae06d86f0a14b1ccc493445584ca098403a82d9254e10fc01283ad25564ab422a90a50d094ab623b84b121754aae16c92a700ea022485d52a7895e4a8e24d8684a4ff4a8c93f52a585ae0a82951c08f085201d495292a70b124a8a953c179254e4aa615d82769e2b3c547dbcfb7202d4a9e01182031fea0a82952c58902fe4a8e7a3857ea54320344048620a53f080c2f24f8f878e3e3a93fd27f0b124a762bf929b8d321b8294cc32d10c14a5e1998860a52b088c2f25293901a2022948c1c901894a3e5fd86ed16cd4a363768b7ea5171ccc498853b12994a1e088811311c5449e89385d0a4ff0dbc943927ea513082415c8276a50f02c40578277005a0612942c0f9024949fe214927ea50707240f85281840608aa93fc0750576460c0e98021018949f635686e0a4f707240f64d19890e3462301c5190c054236029908ca49303549244eed81963bb26f2c6db1bc93b5e06a8ed69a6f019c69b509f81a2427a918c1db229938560e38e14a06b120481a46fb81aa1bea901c63f246147f60779202808301048fe4f6384923d8a679c1c519e522ae35788aa88cf038423351918916464287bc0cf21ed460615a91809bcf00fc6f3511f819e447a7fdc0d91ff53dee2438f7a9073120c41c5011855a404241ac15b106920ce01b8832a4c3161c930430f84160c3a923c053248d48e623d9238a4f3075490e522d81be48b2902c03f240947662c891d890cb18fc43252758396050a768c0ff1da1455e1609156a2e7162c8b9450181fe140239dc0e10e751d8606e876090230324408506f8c7641ba917c5f7245d207e0ea881e9e7f0ae479f52698c8a18e4321926924ea02cc04b809524e2007c21e52758c8a18e43219269087610e4938801f013149a69349275012949de21d843909820eb427d504d887610e401883b9209a09d293ac01d003e09c40618438a4e71b7c375869f06de15fa731ce73048e398a938c6df24df05fc936c57f0d4e0dca935d26b012a02640599261087549ae00f804921fa10f2934c0b1016609c40188438a4cf128415e80c4a4cb0aec1385263843e0a12930c17f2481497e1008238a39304448e4525d843a174292dc2b3047d4966016801b04551c6e38d8001001a36da92bc0f7003600bc92ac3e523ca0f8a187c30f0479494e100823ca2c7458c318525181c2025a927c6c7098e167c296524d8b3e44ba6fcc04f024934461e491709a0334046888df89f0f0dcc1448f86a4972a545d181131369492620c84aca48f0a24922c5e32487080c1145241898215fa823c0cf0902411a91fc6a9075e48f62e28032a4770eac7a45239874e110c21052098bf636c2730ce61048e482269dcd3b072110be31e85c7085e18ba4b9d23912ca08744b952398432086c4c052378c8a0b7a91ac01f075a382a919c0f706220502918c269053548be34e86970d463f14159823aa45b0a2c915c04d012148a60ab8d4aa07b104c22480cf08fa0e9481e8e191ffa1f14253503d8826112402180cf0a7e0f2c81e84a6a44f16440dc52258d5e488e355855ca443163427d521f89721362776c03f1dd948762bc8186a43706fc06b87a4a43308942f2521789a21aa2680c1970322340290ac4590dc1484e0e385090265484630a85529e57178c1154f1f9e56106420b8f1e9e573c8420a8f2aa41f005c0118224a41b1624239520b88ca4262904c2431ce148160cb9204a40f01ac0fe86f2a40b032c03e5203807e065408b4eed832e3bb2685c03f0196342a900c6a309f547fe2c684bf09f547f6140807ea3f7165c3f68736a15311a48544d998faa1df417e4d959b2a103c6cc51f98d4e1a8429b51f7a3ee10442078f18a3ef3c3c20c8f0ca3eb34142eb4e4d9c8a103c7204e4b9c96103c72651f3823e47c635686471e8547be20c8ebc908f018c42351ed8da61bdc41251eb8f4e3ff47b98fff001204ca8f4c6a30d3a14ca8f3d1e70486092c76486831d45479e7328e95048e1a0c73b51e58b1a42828f1c455213137ce23090989b23102c7824d0b832e364267dccfb1be606546854cfb832e064467d51e18d5a35928efc5df0dc1477623486e0a3b710c431751d98c96023c23b51d7875210828c7c1c3231d475610e9016a3a7087c2eb4d9180fa364408b51d189da1b828e7c44107cd47362d785cea3970b641d04f01881e10547804d9d881e10546ce51bd9c7201f28d9c7c9095146be32486e09d3f044426f4dbb8a0e36ea6e8c3a51ba13986730824b1d3d46a684782f4a25320ec89a510f848e05846bc510585c608742d791350d763f5a864c79b07951cce399816302a2056c6a347338e6635a40ab8d408e6705340af8db4827308dc3998138a0cb0a2416f503f8b161b82805c11120361dec3e991c89f4b46fc80d4f63848e090c7364ee78c2a08aa76bc7070f4e103c8324ed58d461a9c1094ed183a2146c0a14e678b1606e270cc3a508120fca705c123023a38262c784f49bd7007c012802b00623ce427c4dc39ed60ffa6d8c49f07fd36b62e086369b5318048c94da7818202cc0f94d6788b635561d684369a7f03bc0ca81709a6f0aa40668ffe9a3f3f1411c4d19884619543f587b299e715840ba4cef838e4072676c4c919d70eec3544ce38af2)) (q (ReplayFast.packedGroup 6 0x25a45248c0115f62ff45b689a3843e16bc6a688b492d30dec1c3896916d2284c569821f10ab0b8c42a877912db0cbc17a4969870e2fd4521821f10aa1de457b88b585c60cb417a48558b624bda41dc2e3065a087c17a48178ae20dec3e7809915491f3e43892fa813315c43e7837b070e22cc04c89f9102e26f44ba89e7132a278c4d483c9043e16bc171832d1076175240bc7cf06f60e1c20d8a01102e269c4d58969134616c435f821f0dd634443268854902f106c1c3837b0f9e280450885b112da22d41e48111140a235c10f8d110fe2201430e864d0dd61ac435f86c7132e275417184b7102d28463e789d892db16c44b6898d137e087c171832d0d7e2d6c17a4a018dda269c4b48989934649bc4c449f992fe1f3e2c587cf255e413204cc37b116615c420d89f9013228045af8a1f170a2e241e4821f00f216bc433c44f10ce1752500c41b070e044c6138be50792296c03c844f0f722c3c3bb92988e8f0f2403c8746813315c44fc811306f60e1c43f841b2612026445a8a01079228143bc87d109be137429c8691096e493c17d821f142928062d88b6115a2284435f82e3043e1bac17d864d1187230c3bc48b5870e21fc45a83c9140a1de43e884df09ba14e434884b7249e0bdc17d832d043e2802502c7f7110922d62d8837b083628d410f8be70d563b9c35f84390dd60ee41dd864d0d52187417088090eee0bea04cc41b11660e1c1bd857113f2044c98488b5140a01e40c78ee7087200c4017801f045a02640928219199528165308a5f140a1afc2d98b5a916b22d45f58af30d7e2d6e9838778940b281494c8a1a95e72bcc94c8b5aa61322cc95150019a0a2212561cad114224a5c10f8d4c953f044c56d8a1b16b62e0c17186b7252e01e42d987730ef61bdc3a2900093f322cc20d9309112b2a7c4fc8ac3158e0f2403c85af11294c2620d8abb15360f244fa807925fd4c1e40593058dd6193430e53038dda29f454289eb260301e41e492ff889e4bf64338884a5f73b9c21c52f980960262937c21f05c60ccc41d8d1099d70b8c19982f48f9f162c93747bf877233aa3a3c113089e1ee43df87cf0e8e1374800d001096a05a42bf52f78fee17425e2c61317894bd658a832d170d4bce29e8c0c90e300c400f88709dcf030c0598ee6a5d301e42274895889e22543dc526d843e0b8c17d52198d3e15fa773c2df112121c61dd83ad243115ee1f085e48ae7012c049457180ea15ec438857124da437c2b9837305de4ba49588439004a007c7fa8ee705354ba605780c10872007c0498ee7053d49b6936889710e2106c1c3837b25ba4ba4975c9df134b1bb44d252e99166044c95192a715be2e2c17186bb046a0cbc182907710c14a9e0898c2d162216cc35d82e3065a21843bc877310161bdc30e84b70c9a3d6c37552a382261bb456c8b7d05c61adc94b85b30ef21dcc40586f70c3a12dc32683c116e14a763fc87fb0efa1f4c17d92858d22137242dc7d309bd15c62bd885b0ae249b61bd928e90b715ec2b8885b112f0dec8a2485b90b6183c438841b06f6094c96e838724da277c0899285185a2c442d982e3065a225c310528597162b7c2d9862110121ddc1978860a4db1bb45be89a515b216cc08992971182188242dc2530af621c420d838706f6216c8a2d28d185d216e96e885b119e044c4ef48cf97022c4461482e3065a3bdc44bc8c105ed216e37692dd16f6269456c8b591dee0f24089833310b6202244ac7f50b9d224624792a2911b133c0c1857e9117123c21c45718d561afc86f86eb06d615c4466488187923e3243fc3b3092e10e2438c58b10a705fc94e457b8b121154937801788aa005c96792a700ea0e241c58387228a02cc257873f25624bac35086c703e2006c1b9914106ae4a1485286ed00af1ccc4ae401788aa162437086ad25d21a5493681810af605a486f842900ea0e241c3914500ae016c00b853700ee21c442986ed119d214e448889710a62254440888b111a16c480082e30d6e12dc3a2881c90e321c4376887ea5d70e2c975818725e31cfc3508372a5df14f460852a785b20a6c14e92a708ba41d421f869b005e0dcc976c1d3030d005e00b802304560a7a975cff5228a0b0c34252e98b1210a403a86e105b2451c34c829b053a15fc046818106ee0314011822aa28b3fd48a280c4a5cf19dc375527f815e49fa96fc6c70d514b0e0ef8956a55b10fc2478476a10301d427a84f7075a420293fc187016600bc21f4455a4fe4b0c96f8455255a4a3a970c0c102814b7e22a92df04a6106c95688b325c21ac436386c925cb4b943768ad916e22dfc5be82e3096e16cc95052e5985e30846168b11097216cc17192a0a5c70b8c7d152e184c24b3c39f843f06d60e2c1dc83bb075a1aa48b686dd011212c423b52dfa55a4b7656092db8dda2a0a96cc02f25af007c09152d5803e08aa967c025259d4b4e2648032a5a30d7c63c52cf817a10fa966c3bb087d4b2e07281b4a5931a5437552c78d8214b2962c7d30ff14b0e95f82bb04ee00c421f80c1095e3cbc69d52bf89360af495f52c18d8a183295fc277006210fa95ec54717814aee0e880ff030d4ae64138fbd0f9a0bdc34884daa2d345a426d4ced99da10fa6ccc3411b32136a95bc3b9005e1aac360853719da0ba40a052ad8d561afc375849b087e0ee41dd92aca56b) (q (ReplayFast.packedGroup 6 0x4b743768aab11660e1c50c8b7d119e2b62509c3bf021613ea4cacd4d05f925ce322801710e3161c74844558b0e13040d0c053009e13ea00bc1a1002e2fe204cc64110e1005e22a861506f6005c4ca81a1013222cc20d8a130c9a2fdc2d9861d10121fd44b94a138c863b9c54f4017932a190c22a86ab002e1b824cac45501322606958843a92e72fd48da8a4288ab0dec22a4895942609c23f2c4bb147d1bf63228f2e88ab068404c889511660e1c4b98b6f16d62b4c19985b305c61f944ca84550df91f960d0838715a60b8c4598b6b0b660ccc04c86fd08aa260237ec6b716ca106c21d873f0d8e2d8c25d881d0d261bdc3f286fd104a158c18385050da525ce0d0897293fb087c4d3c9a7236125ce3768bfa912b22540d0c09906f606844b9899508aa265e21d92b1228925ce0d0837b070e22cc04c89970d561afc958843f08760ee41dd864308aa3d0c35482e1157e309c5bf89730ef230ac4fe8a5a93530b8c8d449978342225a0d3c4b7078e226c6d587f8834302640d3837b132a115421d92b10341265632089968343069c1bd86410d5a0e1c04c841b087610f4060873f112200bc00f83bb075a1b8435086c70bca164c0a483571f0e048c0b481a1214a1bb45f38c2117864a2c1e18fac834f0e1c45980991efe106c0d38455132a1aac35f92b10dd60e2c21f864d07720eec35482e1256e26a455385b10c3a2b0e40487f524b925ce5618973116a2642561c11306820bda553cb0b184a306c60686bd0b6612e461849a98d7e1bac32688b315e5265604c83871efe2654363873f071610fc01783b9154d265652f8099034e11541bd838711664b3c20d8ad5087e2a7c1d6864d0cd62b0c56d89df02264a9c4ca89a917152b6e95189a495ab190c7734ac38c863d0c34d838b22da12c42b44a9f887e00c432192cf00ea1bac1c4838b0d421a5413880c51e8649fc1b945698b223f0a22ac64301324b3c03a801708aa0e2c9578ff4834f0e1c04c841b087610f4061873f256200c435086b10d8e0dec96e81a70c8a09c41b98169158616c454f8ad518422c4425c92e30ad12b56376853d16e12a7e54f8be707923eb46104a9f8dda2dd454f8b58958730a4555c6ed16f52a7e1e48fac834f026421d92b106f64b7421e8031003e106c44883870e7e1b1c1bd86b10d2a1a8495880b3018622cc16f86e10b2608ac0d3829f04a64b920d3c1a705160dca53fc2390c1928767eb9170942716fc94f4a0582160bea00bc591002d27a602983e493cb0f2488049a3879228143e884d888ab005c22a884e932f21c4773843e931302cc06182de90b7087442d498581ba02423a3c6c10d51026604c86db0dbe191432086430e8e0e1c538837b116622544c08c0315fa292c5ff89a316dd26063768a1316d22dac56988cf843e0b8c1999128912b2ab43768a7e8e8f026432186410c8a1b7c36d841b116629c41bd8a9f119e22544f4928d17da30cc3a38a62912b22544c248cf813219143218a9f0dbe0dec36d8a71070e19044c08a1d119e26244f289bf132e26ac10f8d11134f341445a49898dda26244d34a9f8dbe49c4826849b24e5233e1c3864124d2191436f841b153e25dc938817f036e094c08588ce953f1914510c6ed1431287636f837b0db6190c53892dc9303026436f838b06f61b6c3218a71070e22cc43f888d0c82191420d8a1d1302288454f874717cd2a7e9538b869443044c3768a9f0b621d1c5614981822626045308a3d140e28841e49001253126063768981098e1b1c553c1410a6d287632186410c8a28749818aa126022b1250eca1d13f529c635f92b10dd610e446283b90afe0db43544a1d86f64c0a4f3c2531ded278e8e084de90b7044c94e917090a7044442d87f88ae30f242e740998132162493e80990b12278c1bd885316be19342b8841b13ce2da45b689691425279e04c89e310a60e1c459857113ce29245fe8c0113462bea50ac77913fb1fdc8da49e78b122d7c32690df0836279c4b486ed17fd25a62d8821f12d1279e3768a4a93c7214c04c858916be19344598571083627c45558aa90b66187440487f513c649f455349e3916646d455448538132162493e885293530b8c08985b30d7618744048777101a4a5c25b8b72932b2b7c56e8ad50b6612dc29e8b849303044c5108a1d13fa285494b86b70b660b8c77f48c38b662b6a429c0990b12214c1bd8387116615c44618981130a25d44f189a913ce268c4ca49818b122d7c326885306f6106c4c08a710b62187440487f516c2226c4b54a7190a6269c37690df13c92606459841b130225945388982918702641bd857108362d6c4619168a3931de43fb9134a2d3162486f9144a24f1aec171908f2531230e2c48b5f0c9a0e1c86f88c298634a4c30e4b85a2d2187258ac2e315b71aec37b48c3822622cc58a88c30b62187440487770fea2b6c510926d15bd2b6e089929716c227f2461cb8717062b6c2d988c3252d2c5608988b30dda2c542d8861d10121ddc3fa9299140e2d8610f91b0962b30c497a8b150b66230c4304b5f9f4e1baa5adc58921be297a579c41b13ea2aec55e8a718b62187440487f52369297e1bd92dc943f1acc5384a1185c60bd2500c547136527e6366832893ab2c4441d8a5c937b47048e44969a24e187240bc6bf0dd502662b8837b0f9e02641c388b3102e) (ReplayFast.packedGroup 6 0x4b841c3875d1187296c5bf8bf917ca2afc58783c9043e202e45a87790fee474a3aecbed0ac64b841c38f870b622de45f9822707be4b1440589f5149a280c10e875c901720fc2d8880b110a1fc43fc88050f7a2d5c20f88c31d0d2d5e603853b1765202e41f85b116ae202c20f82e11d0e087c98152c595e22a6c10e89a6907f0f2441f4b7994322a0c5b88b6715b2087c3ae4b57980e2f6c25b83c916ad20fe1e38b928db31afc36c832b107d1d7617185b1096e1af498543358ff61d7419a4b57843613649629170942f124c2d545d596ae2b5c50b8b7915022d2c10f85b105c60f142ea87fb0efa0bd41988924a62b39b41238e5c8dff1bfc3f84beda5c22fb28d3c10b025a469a989d171078a2e8241dca9b16b220ec5785305a60a2a92988c0a90fd2165a987c10b02d23b9a986cbdb078a2eca985c6f70fe246c25f9cbf3154a2fbc57b9305261312ec983c6bd05c6423a982ca4316ce20ec57b5303956e29b45588aa5152612ec35e853b078e37b2980c11105ed284e25a8a12a5f71b042c784bf0aa22b4c27b805107c604641d58783222214ca97bc55121412b6e8a08145005a0bc456d52f58b1e2b4a502c373036e0b845024dd7829a375a978c3bf0ba94b962d8861e850b0a1497191b0a32b465456d52e38ede1fea970c6ab20d54b5e10f8840a59f08d42f7526b893216aa880c03109a13eb620f844a93cf087c508480b883e0f2490f8fad0fa205a440589e706e5415635f916697db05fc2c5910124d641542c18adb0b461694178843925ae2fb2938cdcb08093eae7d5880524e14b1e1e4921f258a175a935c01d005a49aa2b1c6150ac54ade5f392af8dda2d62956c1b3036a4a9e0248122a5471ae425b8dec929b25345d6853f12614a7e06084b2a52f152454952938c9a165440b528d82060512945c4c925bd49fe24c843aa4fb1324354494d8a7615244a6526b824649aa4b6c2e3043225b2880c17f0b164402939d26b009a06da938c41f1e7a159c346861d8b2a18743268816937b04444de51018d4e133c56d801d2201158e2b1858b23c1454e24c8438a19b1654982482f8c9a1baa3ccc6ef0f320f322b1ca5f22a647c41c38b61105e2c445f38bc3219a308461782e30786158c8d4921e9187113c13f86208ac72f9c20f87cb1f56158c2ca88b3118630b2417c82f17662c24528854705c61adc199926f8da6209c7de8b5e905f1bb493792710d6e0ccc93286ed105e0f0c1bd8b4c905f20bc90f527186f62b62937c37b16b1454e1c38b6117f62bdc5d082e30d6e0ccc8a988270da649b62a68942a2a73ef48a982f4a4d706cc0db80dd012949a600e803107c1452635685b9229145ce2cf9172a35346a44ae52658a8e49762a5893086732a0c19c8a6ca3831adc3598af8a35315245e1516985c61adc18251538432290a880c1231dcd433661084b917f542ce56090a59526151c552504d95ee151c57450019f8623f447f833912193ec682690011f6141365f78bfb0a822e82800c53d0a8e2eb27e1c34517093ec65e1853b18253e7e75682471dc93e1e21d8f5b8932126c40b4f2f8ab613d277fc9050a8a2ac2773cbed039a06ca748c4bf25bd38ce05580b503e641826e1cdc30a8a15345d64dc3926215044a64dc1816616aa6d5c2ef05e200ca619c0711c6530c60369152980316fc1094bfd9efe10ec970853697db06cc85981b697174ab423a4b87865e246c1a18ad8970b2c441968b8096df0ac41384b6d8d6a1adc5804b6b818616aa5b4c1171fb6078a5b2c3ad08712d8e199834b12352d862c791e096bf086417a4ad58b7e16e46e14ad3897e154427a434586660d1456c4ac3893e0ff24cbc2070449260632385e4911b0eb421e4783897e1e0a3b5c76b104d0d664468ad306b20dec4cb488d802e161c357888d130129c632190de93030dec8a2835986b2005c5388675130129c61ac80170d5e161c446c36314e11e0e2a892c686b30dec96e888d15a610f4017843b01820e1c39f86c702920dec3508783003e00c400b86af1586163c37086450c820d641168c2917022974588895d1eb60cb456a49d593aa2e02561c43d08760eb41dd802f0936123c060841b030e2d7c32283730d0a094c14485e5185216c45618ef696bf00c456d4b5b878a211257dc68f05f52bce017801f02392b7e2e286a88f071e0c52f4adba4ca0dca3c1c37b111a005c3c18ad3087610f4018802f003e0e1c060873f0d8e05244d2858f255e19143208359045a1bb45558ad9124e2dc450c833315ab04b410f8dc08f07223420d818f15aa2b4c21d843d018200bc0c388b3070e1cfc35086b106e6094c77b86ed10122df456c878305c60ccc7d84ad5831e2234569843b087a030401783bb075a061c56a86450e7e22443508f870bca2aaa56acad3087a00bc0c7843b0182061c01880c304e24bc2569c675002d2a9e32190cc953f1504606488d86f62232509c7770fea0bec50985d492e70b8c08683311f3e066a4b4c587098213d488383ad119f01441f147cf8c821f3a446c017111a1904438488d802e25cc46792dd153e22342c38a5d0c86106c5af864d12d1223600b9261119e277c4678b81002e13042c39261111a2a7c2d88973119e4b7420d8a5d17ce087c03c8867077e49ac27d81ef12ba04740ef84551a052a7e4678c28947f1b2c35448cf92e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc1b9457b8c8215ea696ced31dca09f469a4d2780ea4c7a68acd151d9e34b413f8e769a2b345413d82811a4d345668a827d1cd54ce686388a6a66f02ac05b82de97e705f45f95335856209ca453c4c7114d4cce04c843ea663026421c532f85620adc318532d856209ba995c25706c94a7e057929ea65307440a14fdd817e3f7287bc04321ed4c9e1018274a453057c91453258162030c2598684a64719042dd93218cf218c278ac1d30f0d302e12b8f1494bf302c52f8c18a63f0eb4019531d875a224421b4b6396c64c4a98dcb2b0a8e2cda6dcc43d0b7a0eb42f2457b803a00c42bd4d4b9b7235cc0a88d4aa63303b4099531785b20a826dcc14d02b636e2778ceb9048e3bc298ac35b23954c4e1a88904a61f186c12c530d877210da985c32903ae050a56dc6a70d4a2b6a984c2bf047523fe1a4835111fd4c1e24e83fe82ef05dc0d981cb02114c16284918ea60710b42364ef5a13211b2777ceef08163bd2743c58b099e05f47438f6ba2a6160a743c58b1d0e15fc21c817d1ed54bf60bc857ea5f7224421d52f18d9a431c35452e38072019268cc61b1a314b1607681bf0f493d8e7b19314a4ef086412852618432405a92ec329247f040c354523d8d9e4aca8e9c6350cc609ba863c2eb218d430602690c0a38703041ff51a98a3a144c35451a7898e3a1a8cacb8717f53d8e1258f62a19b125425950c785da00ca85dc49309654006160823a9d0349745d04ddd9d5a090c7404bfba3522fea6dacddd1b693f0e36784cb05da1aa25b3cb670a8e2d327b1cf631d393ee617986a895132a241a0834712553eae09f90c69e7b03ec07e86a89933164464c4e878b1615f2739c2e505c62b2a6efc1010a6537761a08349170136d6560834f1505344611a8c2c97fb02140da4bf3899e15fa422c33910892fb6042829c97cf18fc2dd8269068b197c3184339868a0ce25edc6ad207d0dde1bb90ba97b3021416b829c970f2e1c2a3854b11dd2e1e512854d11e12e16171821f16f347d417a4b5b9bbe103c6ee4b578a6644442964a8995120d344864adb877a36aa537c3ab0801297e20f8bd8946b209c36949fd879227f217cc11105f1112e1e292fd089528769718286940b1ebc3e149fd878e2e6a3f2c4bb211d158e25c87e485df163c27b417f82fe158c17789d598520dec55548c3869229bc19f8906912f080c7dc46918d222d7a0bfc2ef02fe225a3aec8f50a9a289a0bfc75d06f627540bf8a208ebb0bbc5608a5d06f605fa2b3d27f17f90c1e7ce83a082ff05fc170821f05d20bbc7e1884082ff0dec17791450eba05fc4ea858f0d5e0bbc2d883070dda28645ba906b043e4adc20f88c3097e1b1c1c391951f86159a461c6ed16ea0e1c5b884bb11850c1e2d8875d02fe27542c786af05de297410f8c2120d62f9c20f8307097e1b1c1c39195170a159e0b48566860f30842d88c13070e12ec18345c38d961aa42e1923c93ab0bbc52f49bd87a213ea4d4c6cb247d1f8e3e487508acf1ddc3f18809219a159a417c595105d1dde3fa877705fa0bd4085868f25e213ea4d3c12d1b6921167e19001069a2a220bfc17f0d5e130493086e7232920ee32184768ebb0dec3ae856315561d742b182ef18511d761bd883b1442211441d875d22e60bbc8a286ed25ba16c45ba821f09720e1c461cad91f861adc4d44867a04a129a422c37b05de4a3a41dc2ef185e29741bd838717022c444fe8ac090171e5c38547e18b4e1baa3aec37b05de451494792dd0b620e1c7e1875d0dda2db450c8b7115b2087c25b89a88ebb304c25b830796224c1c4ea42ef86f6158c1c392e1060e4bec177856325c22f84613830722e6306c20f8bbd1f0e295c5fa83df07862aec11382191d0d1756088854923850c1e177856325c22f841c38b0b181a17542c78abb0eba306c25d82e30ac62dec19686bd184e255c09683070f023ef43f082f7261e3cf23aec2ef0ac60e1c5858abb05c62dec19685d50b1e303435e817f12ae469c77345d585de158c6068b7b070e2c2c5fa8abb065a0b8c4de895685df0bbc8b992e10ac60e1c7c392fb11864bec3ae85d513ea294452183df043a202a2ead2fb0eba175441d821f07be211443387fb0efa202c98248679a224c4a422ca1d161120ee97d875d156e2a941ef821b10170f2420f82271d0d1d7651a883b179e2a6c10f8779107e1fdc8b845d58b6228645ac8a8316ce2b645ba821f07920b8c68886d90ff214e43e9921e85df4b841c382ef14b62dfc5f28abf161e2f0410f83c510150bbe97083870b620bbc42285d513ea29445268a03144e0b8c35e84bb078a1bdc3f888848bab4b841c385b105de21143ae858f0baa2c245368ae9083e087c1e2917110ce1fc43fd8077100a3eac3be862102d2094c50245d5a5c21aac1c385b105de21143ae85630b1e1b842ea8f87134d287655b930d043e22d46829170934f089c10d89a7083e086c165867f1ce5269e4d38ab6908b28d441d8bd515e22f6c9848a9a8bab16c450c8b5915062dc456c8b4d0baa087c35e84bb05c60f1450e42ef8eba4b842b186ab0b1e1afc1c3817f098249842c191950b4610e44b4927715b60bbc1c48613003e0eb40858241045a1b5c5ab92c5108a086c10e89f4908b46c442287fb14da1df45c382fc908b21144d383c515252d5e5ac8a8315b208745ad8b4c8ebb) (ReplayFast.packedGroup 6 0x245408988daa81310ac31754078d5e1562630c053045504ce07681c70265317e16c822698b7316c6308c5f01aa3742735c69b005201cc00c806f1cd6379402f4c638af23d7262dcc630d06316aa02cc810d0631daa01cabb043627d2a00c21d0432295a9f2c68f05e91dd63ba87809faf1e843ed434f869e3f5c2a5854d0d5e2e827ebc6ab0d5e2fea1a7c34f0d56257226ac053045600c41f2434f920a0d3c3578942869f135426b8fd7043a0d3c4ac86b30b5e174c37687f127ca1bdc172891e9faf1ab44ab47178e2e4dea2e7cfd70b9d4ffe5d0811313654ff604482a0a7f7116c1f353f988c639529fbc0cf26f611148de53f58e1a01f29f9c0d51b6d4fc608989baa7df0d642be53ed8b4e1cfa9f5c6ad0d5e42f24e6c54b12b1261e4e68111130d4fa66d88536a7cf0b9412b8368a59f1aec967501fa03e49da9f2c37b124d3b4e2e08ed2a65702141504e238d5e388a42ac21d10a94c5617188409d1b1834746831d0d51438628a8f689d1b0afc68f4877877215d421f484988223a323fac01d21c10d3e309895d10ee246c35b8849077e1fd42e0895b0d46183c4ab8931078a0f1c1a7893b1286163427a85390da6209c3f991b1043a2412424c61312ba1fd42e0895b0b8a1a5c33288b30c1e255c4248847069e22143f887f70f1220b499588f50c8a21dc48d86b70da61bb46e189270b4e1bf416c837f06f61b849ac827701c24f6a43bc61312ba0df49f147f58fea184c4ae47f58c1e255c9f2863912b616c4321893b262a23d4995878d0fea21dc49853e5a62a23d445981db0cca183c4ab86c51092211c9f2895b27a60d149ef91510dda249c1bd8f9d26aa1a141d98f6909624e329f2c21b23621fc43c4932b8dda249c1be837b1236247c173932aa62b1994459861312ba4f949f386131166199432281db1092211c7fa868520b22574376892706fa4c529f3c84710921914309895d1166076c33293e71fea1a14258935927c54f9e309895d0cca22cc9f2c4930dfa4f8e3768926a7c316341eb84f4a68f4d1c019434f867a0d3c48d837d124d4d6e250935aa7bf128424c8de2958f131c9864a79846a0b9c18249f793ee29e412b8ac6a7bb42dc40b4b6981da06fc5b453db8dbe0a729c4c58f27114f6625f90a109ea3df60288f7c8dff12e42d883c90b9e107c37f53cf80a213d2285cf8d096e142a95fc051023937be2e092be99ef4f3c67b81951bdd4f5e22b804922494f562c784faa7a719746f153d18dba06ca9e7c19719ed4f3615f82389be30af413b4d738922100a684c58d09f933e667c81950322342267cccf9032e37c2683cd0719ad357e66e8d5f032635ca6accd57032635aa683cd6d0326356267bcd07032233da562c21904362b12452c61b114922be45780c4a79700ec0324dc582ca37129e4c03700f54f1e07a8132a78b465c13753c3893215e46aa526f8a821ad41a4926ea78312646aa53bfa32e3e4a4b4c9690b054ef601b80648293040c0a453bb80f223ea9dac01b27690d9e1738366a77307540c253b783b2051a9c9c05300660f549c953b5805e0f8a9d9c031005e0bcc1d753b18296054c66953af8f3e1c529d6c0d903c54eae4c8823513b50ae610482b904714ca607f9328a753125c1d98404a74f12fc29853a5875a454a9bac63b26e94e8e322829aa74310c475d539f81ee05129cec2c1047d4e6e0eb8146a733044c43053978b0e49329cac47b09514e4e029822ca7231a8c2bf85830776454a9c7c58b21bd4e3636386eb0b3e4e2e24c8436a7133ce427a46619122198431750138962404a9c3c4cb0a654e160298d268f23167c8d345658f2215929c1ce1b092214b27fbc1c900e203947fb404781b612a200ac3a7008e00529c0c1a3030d4dfe7e2823ca6fb18047a65345807203bc0c880d102e24d140324e1988fa141c70c537b89060ea41f9537981de06f40b8511d882e111c88e421184e609bc108862ea13f070484f537781fe49e2392c0390e49436e0e390daa6eb16ec31852418b0e49026e2c1511b8914362e0889e897b03b425e850ca6e718ac21c5371898e167c29b536f9d4e1424757536d8d4a1a74194536b85ca1bda9b4c50910293f8632f906e913f18fc7f04847908e227a800c60920013b5e23e8ed6a6cf052c9b352bf8c723b4a64cc08f1931425e31592be819b191c84b4041819a01026f3c0cb1bcd2fce2c58bf2a25b161c896523581ee49d2887c3b9246942e60a790b888e3090c887446f88e21b7c2375367837e4c626dbc415007a019240ac1511dae103c7b988150022000c6db518f80d2463a168c2d705a203129b2c8bf2035421e35f9086a6c71564654536187de3c3a9afc11320353f067e08743203509563348254a6bb10a42be535b856e45fa9acc38106fe031295ed2bd17f14d5e9148d9b029a376a952c08525494d563188f3f0c194d4e037807508e94d4603880750b054d3e09e8533269b4c1c298534b827a0ca29a4cf1b0a123c3a9a3d0c724794d167f48702a687413458846678cba199c13b4e2b816238aa9a0c1c90f0d4cfe0dc81b501f2456299ec051024515ee2df857aa67713241de527d8d9e49f298fcaa5243e2ada959c29f05420b4c13b48ff869e23fa141c257050526a625f89a88c3f095c93088c10c3d3b961ea84c309f53b4e32e86309d9f1b2c9594e6b80e2)) (q (ReplayFast.packedGroup 6 0x1b7435686af05b60b4c3228093088219e485e8c8708da120415684970de206ec76040258cf2009205dc0490249009661c829118fa103c23e8c37051631d46438025017631fc30d83a9017a110461e84a8817b1ab435783de8177013435686af18c90096148828b18ea321c32286970c6230e463e840f08fa128c61b806f0ea61aac16d82d305b231ec1d28c3f18fe310c0128059017602f463984390bd64764a1c8dd098874b2424c917e987f110c9ca861b187b1f0c3d7842298730a441629404986f0a4416280d528091d4e16982d90ea603440648c69200e30e23a9c6ad0d5619143418c470ea619e430b8c37052231ec64093eb281930de36e86ad0d5e09e446c8c7b1902321c1ef8419081e11042398c8318fa438430090bd190a31cc1578c3b006a411c0e08c6891b31b7434b8279051250f43188cb308ee325c65b840f055a32bca1d860110fe1c2c6468cb10ebe07f49874753988e1a0c00a86ad0d5e0b4c16c82790ea632046598c71200e0a240299449189237948e7902c8ea7311c34180150d5e0b6413c88d9189e1d4c6368c43289220cc0c781971bf2314a3a9c2891bca1b7435686ab0d5e0b64322805307ce11cc65e86ad00a608ac10081f700461abc1448de507ce110400a82d904f251243a98df9205a30fc61e8c35055600e403287010e121d7c3e482591ff612a464a86191896029461b8f670abe4d123a9c6ad0d5e37941f384410dba1aac16c8279031e06d44198c3f187a32543e287530492310433c90bd06ae31346228d1985fe404264acffb0952312c23c81d51929313e3578c6918f630ec9688833031e065c6278cbf80a2049246ccc470d5a1abc1488c7b009a2364632c3ad27f52366623829118f60b6463492d1002a1abc63f8c6500ca00e446c4c6588f61ab435787090f9212a422083de988f1a0c16c803d1a32311c1488c81082a4b4403287050e121f14632939518fd319616c829125a2320414580150c8a1f247fd8c850932319465f8441095212043748c86997f1a5c990843a98cb157c2bc8cbf18c94b4635592d0997f06f43579345254e313a623c2d90d06346401e83bf002a1b74357864508ee32fc6248c3b082a0a24a248de500ca1c243e48ffb1896512c2509395188e10dc2af8579186e06d40de93451bf230d29cac4432729512e34b8c4d0c6212048a984a90886311a65fc0150d5a1aac16c82792896105420586170cf232046618cb90bce0a2464d8def055a32ae43f8cab197d512e01e86ab28963204149870f0e0a0194968c16325a1512e01e86af289201944198703031e065c3868df905263152a24c6af02b645646284d198d5632f61af8db518d532ae1d384471a31325635682db0c8a3fd48338c5980de424c14f48d9a67a313a00ac6ab05b20d7c35582d91b6a236400d8021004e0b6c00a8ff518b2035406880c9194e31ac62084af0352024a62cc021004e00547fa847911b203dc62e80f918ce070c03480eb0dba1a6c35782db05a60b640f98c6b02a204840da828b06e632541c8866905fe32b41568770802b030446c80f718ba03e463381c30d5a496463c80eb005e006c01080270dba1abc34c81db230232ac2bf812118ce01a436e86ad0d5e063c0da828b011e32541f3843703f6328465280150ac23fc40b848d98042009c34d869905b60b4c46c810918b2074c0624c5991b232f416c86ab1b6a0d7c356925918f21a0c65380d501d600bc00d802d0d5e0b4c1f28c5891b332f435582d906be1ab492c8db518f2314407f88d90396512246ccc670d5a1abc63593d1032222f410e88d8a8930b6416d81f2997b0b643558db506be314401382db05a605340ad8c5d18d6369c6474c5b8396402262cc4790d5a1aac16286790c2e316462d87012796090c6db840f191a18046574c5b8d561ab430b84790d2a1cb43d6824318b632f4a23c49d0e7d32f62f386970d2a29fc17f813101461962649c6ad0d562f2410e8a9898b7179c65b8c931ba2180465e4c598bce316c300824318b151163558357108a32a2628c6ab06be36d4628511981aa4462a21c35f1915510635686af053e37944f4543fa342467c14f4de58062007c6f253eb809a4faaa1ec6dd0d5a1abc1ef805308e60eb41f2543b894611dc6218caf10fe20442228cb0a8731abc09081eb06be36d4635815b18a150de3d291eb286b00441f9543391ce272408889828adf07542b78188a863038423290baa85f1aa41b58634a85b04140c2542b88b215b49e05429897e28fa26dc4b70a7a136a6afc6472851223e376888e99eb095c03a806f00e601c403c8d2519ea107c0b588869a0334046af4cfd832e33f2a14c58d07ae4d4a862c06f00e64312849c019005208aa6f4c27f04fa35e26d6c64b1e85358603a80731b59114603c84509a9f01bc0399093053921d643a8d4e9a07340c6f481951ac1424e037801900e600a4324822b0531341e9309093050533ee67d8d06a84f02dc05a805f072150960c981e2a84713c41f254218f124062838c83720e233caa0fc4c70b095076018802f05e5506e32290dea40316341eb920101992b7e3628adea77300bc2668ebb277215f2a0cc07300ea375294ac64907ba4a52901c2692406505e14f80df012550562df82210199504e2cf83c0a82346849178630a81f07040f2540d881e31f2a05c8fd122b) (q (ReplayFast.packedGroup 6 0x325c2848836992f321466d81cd1992325623e80d9102932362448c8d19ad324e1238cd0991b12342428ce119b20ecc9044c87848e3332642c061199a091c63e4c7f81a631f63418cd098f7465c13b4c758c0208ea638c03b19950186478806098df1cdc3d583f695bf122c6704061817e01848c9823f02a7332c126831319a501862e285fd19c2180466b848b02a6018441bc1db19bd054e05780bf04720ae41008ccb04963344878824d19a6092c1cc8cd080c3335c2848ce10bce06ec06080af05fe04dc39b8f730f563b5c41b820907f2336c66c806108160e8c00680110ee2335415482ad08a633446678153087123c647881cd199123c60a885c583ae3312105cc6919a1082628483f6825f0bfc11c40238412333c03582011996331447882bf0a12337c0ed81f70bce30d46378023041633640978cdb01ce092c668420b8166082410585c500622b7c43bc57522c621da011cccb198a142466f81f70052008c06284930932336c66c812f875200ec82986fb0f4604bc3794c6f8bfa13fc018840519ae1424636c6e919bd23c61048ccf0402332c27f80310052008c1568ce111e2384466f850919ae1824202c49f080923c61568ce1054a33442fe88f098d70a941568cd119c2039c24a906298d31a0c66d4c678566467c11f8769199531960718c8e98bb03540b1940e98b711ec1d3842298ab372c1ff41398cf23342005c009001604e2629cce1091612342438cd719be33646f7859f1efd3146080923e989f039c66d847b08fa11fc2408cd919ae337c67083b30a4e2b0a478c0e719b602c41218ccd189e23c411d4c4f848633340588c5119ae313c11d4c5181c633240a881bf00d6039c66d80c7081e205428493cb19be1c043f782ad1899313e01880b307fd23c661a847b08fa11fc66c8cd719be23c49d44c4d8dd23382302c2bf186a00b408286050d5248f436582408c0b00b415f86050475312e30c827698930bfc1898323198a4ec47f64c47854e0aac6689069199d31161d98f488ed309341218cd306323332333c3af2295194e0ec81428c4b0ab43b44153a3420ae402c83130646189466981531989189639a87eb057246842f38209070a076c9448cdf0cce1864670848d0ca5054e31286cd05fe31140e981cd198e33240a98fec988b419c9ef873e98870bfc667913b198d31062bc8f7e987f092c665417383763104664905f005e03ac08080ff187e051c6638cd109fe071466f8f850a2e0e6c7618cd719ba1ba405880b30616103467083910b3e0d840f7818f1dce164421b8cd926f61e8c3d48ffd1fd21fac3e281730cae107c81a4c41837a1404663405d891617ac03582af07ea091c3d187a91ffa33443ab901105fe017461f8ffe80bb034402e8cc9240e03ac82f4c3f8a02331c0de8c6f199117e684290188be717e42f9486d8c8621b238ec0c504aa1c7439f4c3d8816103c7924bfb97f630e6740926524d930de25f93e88a97152c5fa49f199ee354a4b2c5190a221aa2478c51f0a4a3f1246cc15902c205946a048d7990231ec2248c3a84f7235c13f827b19d1235e672827d1b7d14ae29586a88ea71d4c46b896f0222259246bc10d021e27c23a9c8f111ae044c47644a58b164bf21a7d16b1b410a461488da5088e336a148c449088633620afc47d21f5009635682010455005e23e840d0959005635582d906be005c00a86ab0d5e0b6401292a718a20d3c2ae8ca8804b1aac16c8db4802f0b640af8025002e0b6c16c82791066063c35586af06be36d4090829118a1005e25280d5004a191400b803b0d561abc16d82d904f20d7c6da815f0ea601ec3878ffd0486322c33c943f0c0232b42f38ca30902324c1fb84ff0a8a4d8a3a9c6ab1b6a0d7c357818f287204846288197029a31ac0e58c5c894b1aac16c835f1b6a1a0c65343e7891a1fba148c197032a31ac9418c66804b005c35582d90d0600941268c3c804b005c16c840f0d561ab430b8243049a0094300835f194500963559442802f1ab43558645004a0a4400b84a307ce105433c88d90c2d0f9e01282d902be005c01282910512379435690930ea6005416d82d305b209e41f38c3708921aac2524c3781aa1aac357902d10221c541af8db522b230da1f3c0d50d5a1aac357805307ce110481688110e2a0d7c6da933d186f31443e4814d0952317423c8c8e802f009414882890c8a510400b4699819240b200bc01705220a2401286dd0d5a1aac32286170d0619e42f38def11b2312464d84771986102c1568cab1971005e01280170d06312200bc2d9002a1d4c148869904f2032400b902c8d331aac357835f1b6a45646288ca7029a316c62e4017804a0b6400b815f8d560d7c6da8c40802f11040128291051237943a980150d560b6413c8c39002e057c22384a586be36d4650415f8d560d7c6da8ca4802f1b7435586af0d32454c21e888b186e005c2bf818f094a20cc62a815f187b0d7c6534c3985121a5c3229320986f10e48a9843d0182005c0c2857e85230b6405ec6ab06be36d463c4025852230e401280bd082a4fac63d40bd804a30e461b829105161ab43578645017a022c0478679217a30f463d40bd804a30e461b82910516191405e808d009a31ec33c8c3d98ea1a5c3188c8710fe120463f86f1874e30fa05ec02500b630e42518c3705220a2c63a806b0ea6) (ReplayFast.packedGroup 6 0x125c66c806d201e141466e84ff0ee2055c8148cd2800b0014668802f07fe091c09c4005800a336c01783ff07fa008401380610be6039c62e906718a5001601783ff0bce0ff40ba80a101aa181c66f851519ba182409a91650832334439a8f730a561d5c3838ccd00ca001411b4609805e0ff43038cdf0a2a05d409a8f7322ca1c1c3048c868c0f035401783ff0bce0ff426584ff02ea331405080eb186a071c23f900f00d2002c6638ccd020a181a304c0d31b6e4df466a452b805a01842f982b30a5504d60ba8cc501d613fc28a9165026917ce15a8175198a0284075802f0042009c0308c35018a031c0718cc902a206fc3b88069198e166608281071ee114ae6428ce10c1208ea212c1f3199107e606a8c6882eb05d40fc82b519a107e60ba8247057e33320bac1f9020604040178c3502ea3dc466b4175804e008403081f9018a031c3058ccd01fe331c03480a101d600bc2128ce10bd6091c2458cd12302039c6648cdb049206f466980a9203a1bec7bc8ff10fd633641b081750abe196c30c843e884b00bc07f8101020607e4013802100c2031461a85f30a56031c663806901421b9435486e919be071405487e9084a33643138740884b07142b0859883f3182c66680ff020210940fc824719a2092466983731ef1109e24c8cd8884b035463f8cda83f311e43058ccd014207e4124817319a507e623c860b199a03fc6638069014230d4054901d1ffe1c847f887eb1ffa1ed40fc8ce1084a125c2478cd719b617ac40983a519aa109c30c8654884f03ac017802d04ee09c41b081750abe10f43259214884b03fc6638069014211e43058ccd01523fc439087b503f233847ff8ffd01d600b466c842504ee0d846798cdf093a124c66b8cdb0bd6414a212ccd919c211e403480a10e421ed480e87eb0c3241bc212856119be12746a48cd6884b11e4017801b084e10941d3844107c633520fcc47901d600b424f84a10936335c66f8cd90ac233cc1d481f88e8310fc21c85890afd14ae61a874119be12242428cd719b21014659852a8e831d0466b847d19b625942418cd892cb12c432f91528e83149c20246e38dc61aa2314c021004e018406380d5018a125466d460b86461d02303c6070c161aa20fcc42706c2312a050c0a103f23382302c02d0475028631480a1054600b43268605047618e46f1460581420a8c01682390c520ab4667862d055233443028cd70142029c051809d054603ac0168c3505fe0bb4191832506261aa46628cd3099e08ec2f381571ba204c466a8f731e96491c3838cdb1996103c9e546058c52028461a860519b22b0c4b28ce0958700bc01691570c12189c1768c4692cb0a8c050802d0472181466c84970c520ab4667862d005e30d4176923d07f9181631480a1054600b420d8ac305da0c8c4b2860519c20ab46678f930c7e378c11d4605805e182420284cb0c0a0422623d23d0809259656180a106460bb4017802700c2259466d8c6b0922333c1b7810909960ff24b2c0a3158602841918cc505fe03ac1898cd302ae04c47b98707064a0bb420d802d12ca400467049658c52028400d802d0c9a0ab4154906f199e33441348965045a31c2561c0a105461d0601682388c530284151802d047202840fc8ce1055a333c1c3928883f30284151802d20e502861518021004e00b40308ccd054e0aac6688ccf014207e47fa827083f333341578ce118da33341558ccf055e33843158cd90c3207e41b78cc706c2029c05180eb005e158467987410f6a1fb42138597075213fc5618cd683f333341538cd100c2009c15180a10042460466480c5188e336c1558ccf055e3384053809d005e00b461a82771f2618a416b839105da48f43748cc30cda337c0818405198a4da466b40a1999a0abc670849b19b2127c66b83a90942337c1558ccf054e334405082a301d600b4337827104ee0a241b0836f1996331c0fc8cf30e7a00ec37a4c47855e33840308495188d31ae63582ab1999330e37286290d5132f6375869d0c5d32de40b835c9967126c313918c9963028c0b9c31502e532b623f9118995701840a14ca788322f02652c1c11ea5323630d8cce990b1204245848719b6335c66c80751035259606a8c351b6e33541d78065081e106466b8cdd245e18044b2840098cf0934665416388fa03546e8816302a2334c6628517062a4eda62ec2b720291da6068816500c9082624582ad00d608240e08cc911e201848844209881e035424582ad00d602a43908f730f561da410485eb199a496c17f8c67198a1424a1a90da841301ac156848b0ed2035480e87570e421eac207806104120fdc66284ff18ce333468c81468ed3035439087ab081e01842f3820907ee331427f8143028e0bb408187692292496466548f1872603541ce83991992334c0e08fdf18b920de156930e8b8b47ac1f941398c023332030c139190a336c06a85c519ae018466680c10832105466e8cd51e9a3a6c64f85fb09fe146c66f8ce1198a323447882af231e329209ccc8519b604e423f8836827304e40348ca583a6331a09ccca519c201846668247027132966428cdb01aa171466b8061199a06ec06088f1055e3ffc38282431b6e01946658cd5006a000c1d585e307fa42f41f184ff23ca1e94651c51b198932866688c978cf233822e2cc970b89326e2038fee992f)))) (q (q (ReplayFast.packedGroup 6 0x58c1298cd705aa336c02e8cd920a61e8c3d7801700c2016491782b3115e041c831863706ea338403882ad0c3620e466386fb02da221a0b1c25300ba336466b8cdb081e005c0308163199a48bc08390630c6e2294670416385aa414c3d1900503fa19e46708837056a410202ec01700c201d48318ccd19ae090c665805d05b2483c7ce405d8cf2338466d867f186a1b841218ccb0562333c1048cdf0492334c23e840f01aa0b54030942b19aa0e946e8805d22ca058c21242b18562419200bccd705aa11e418586df084e19e43418ce119b61034666943f0c1e005c66c84991159005e20780d520a63ff43e293950952335422083df09da005c66e440d84f211e41218ccb0512333c10481fd0819109e4c485c5199a109c665824d0b31171612485998732334a213d19f0c1e089a206c62519be186c213430b986a445216acc6905aa0c2c666840d05620b7c144852b8486332a206c0d505aa19e4670830b199a17ac66b85e722563364243806d055e333c0fe861b081a33541d58f4d08024c1c061898919be48dc13c8633106e329c3b38cdd19de328a206c487082a1bc216ac30b199a179c33c868305aa338466d82af0bd6335c0308c85081a44ac24e8cd919be01b4478440d80b6031401583fe8617179c0a942c19f8a08ea0fcc2a91ffd055623e81bf02aa103428381f9001a50da0fcc155081a07e211bc005195507e60df85070b8905f623e84072095054e92d919f02a505d601d87691992092c0718cd0827344ac70f83b70cfa18ba09ac5bb0bc904be1d59208820f0b042fe88b881430acc11c8323198a0c4c66981570142335c11d85e700c217f46708c8503f23742050c2b318e9008631f82a0801707048c54005986a00bc0028cd7026a331c0828107001611e424584890906338466f8cd90af210fc31386e2801704d46638175198a02840758021004e01840058cdf027205f42cc8ce1046e1284062812f19b60c2c8418cc919a2054490d412f8b3233842958ccd0016337c0108027025e33249ad8c92825f05f40058cdf025e04e40028cd702ea205466245998016337c0be812f027204d4663800519ae05d466280210b3233448418cdb0be6205466445f382fa002c66f8021026a331c2cc8cd12106336c09c852b199a02840028cd70bd6009c8bf839d081e12644c49191048633643d48ccb0fd60a2464686548b3314ac643417d8a5617cc66641398016337c0be80d501a6336c09c8cd082fb05d466284ff0a5633340058cdf026a331c01080270b3206fc664817d048e33448bf839d1b4d05f605880c31eba0dfc0be92828b3314ac66685f30c0a08dc2cc8ce08c0b14ac666800519ae002c66f80a10e421e4c30286e90cb23382302c5eb189916660028cd70a5633342f5864d0016337c09a8cc7005e01ac03688cb199e336424c8579087e18b4960452b857e04d46638107005e006c0108027005a30d411c823b0bee4bc20bdc49918c504be010802700c2031c06a80c50926336a005c02d0016333415f812f0016333415f8175198a071c0028cd70a1204d46638107020a0284075802d186a436c39b87ab02f6403c035806d001a333c66c83f906de179c94482410c5a0c94354417b805a14ac2f3823a801716641238cd1000a335c0bd8ce10bd60ad40ba8cc5038e142405080eb0a56002c8074599848e33440bd859502ea331417f830119a60e6465b417b848e33440ba8cc5038e001466b8509026a331c05080eb00c20adc3148237201e166417f8cc9073a038c1c8817b03d508de09a8cc7005e00b4035806d199e08dc66c4599848e334415b862902ea33140e3800519ae142405080eb02a21e9211bc49b0c5609dc0c1843e826b04d411b8ce102ea3314034800519ae0284010802700c20adc3148599018a038c0738cc919b6054423e930518d9166611b8ce102ea33140e18069000a335c05084790936128424a872119b2337c66d87ab0752142420783f2826b334409a8c86846f04d46668c93056a001466b8135199a17ac0ba8cc501d600840138061046e166406380d501a614ac0628cdb19a20c04249848f19a6337c66c839921a641c22ccc175198a04d4666800519ae122c0e180a100d2417211bc00519ae122c09a8ccd0bd605d466281c300d2028407582ff0a56407439087710eae1eac11b801300c60fd2295c00519ae05d466280eb0042009c03080c701aa031466d8493091e337c70a8cd8826b0afc302802d057e04d466882390626082e1278cd2826b00b4810806902ea33140e180a1057e04d40028cd70d06336c23e80a91ee60184624910b199104d62f3800519ae05d466280eb0042009c0168061018e035406980c519b63344249848f2042337c66c82ff1c2900160ba8cc5005e30d400281c70386337c663849d0b3100160ba8cc5000a14ac666830119a6082c09a85e705fe0284017801b0042009c0308c350be6091c668881b0732336c1c880d50d8a36ac2fa85fb0d5233840838cc700d21c7a2f9c2b5192514ae3008134841704d430085fb199a33841238481041504e60108027216d04d601783ff000a0bfc0ba8cc5014203ac01680c3016611e424e84970922090466f8cd919b633340e3806d01aa0c0466981350f4a3b0c0a88cc8826b00bc27f8400800b001424e8cdf02ea331423c81c70922336c06a80eb0142) (ReplayFast.packedGroup 6 0x312e02683ad08b60f8a624c5791ecd311e15e862b1e2530f678f84111879310e7808f0c987f167c2c3924f10fe400a61ac55107623f1a5f7c6451c452de66d6817e8f3316bc2db879894f31aec53c4afba39607a49ac4adf9fce2f62561c5a30e7d1ed632282d90f6a4c5a51fc5b9019928ae36b91ca943b18541ef45ed8b5e17b226fc11309bd06660898198939b174468282fa8c6f169431b81d30b0107fe06285a30cde07fc31bc6df197907fe2c0857d03fe1a8c1bd8387227618da2d0c5a1094926a637094310541265635586c1158e1aa24a6c94d1742250c2a18bee92cb163427a46f189e21bc2371c051284509ee371827b19cd251e8688df891e316e451f48efa83a372a465c53301ee2d5a17dc2e505f522be10e88ae917327b447786150c2628a410e8a2b068e042c457d1c905f90afe19482bf0581229615f823e914338c40a88dc88ae316bc2b843b1897e428427a805107c600bc1d883ab0a5a14cc0ec8141246622aa443c63d1e8504d631d81348417082c318486d85ce206242fc3eb0a6520e623e84a8902b010c1e593af00f9204e57d85d08fb7087c3f98fbd27ca17423dac2270456191481d47a99ade34aa3c9c51726511dc60df81e28eaf05749d6474182ba435a39ac15b26891c9628b93b68e3f2bcc2e58f99003a0472349c5af0d721a4a38dc2e516f117f62fe939c8df719cc375418b830a062c0ea857c8de3014496c83e48dc701dc13d8dbd0502373a331cdcb07f9196e15f91028cab02c47aa462d80a23b32314d4330c52043c08989088c53251c0868aa88c4f037404b462588ee162421f846e8c17122428183f31fae153a04fc7a30e060fcc04f80648c13123c21b460782ba4eb47ed90d68c0b03bc39245f3890a456a2e2c0ab016a07c22ccc0fd25a514ae31f90de8a1b1914438449f81f2061a213c0dd084b0124049440d9b9610021ecc6130ab50c9610e8994864718d414f849b1acd0c8631e91da8413087410482fc863b1b1435f8616863310c477e430b9dc6105476e42d585aa092c1218e2e85ab389c1238e24856f191443642b1943a1742157c63f04d20a7a155c58d14e10a9e32e850c846f198c750423387b24882105c25306c9082668285d28403087442041fd8c960a820fcc48f08ae10ea0bac9cd17ed05ce03a849922f905b60ea926a82c707543c34035a6ae00d40ac81611a8d054e35691ae82630b9410f93e704ae498c0ca82fa822f12fc9f040d782263e9426f40ad8e4e045a053c58f1e5d028631f82690c6901860708090806b059c914402381f24e0200bc0d703f1002606c9122800b00240028ccd054e0abc65040058012029c0118313000a319c6694009802e33441238ccd002e33440048035187d005e0048017016201846428c96806b080400b80b1047636a42fe8adf19ad001600b80b1040208ec36680ad0156001461a8313063a334c333824f19aa02846684009802e02b40558005186a0024666802306260c741928cd3049e09346688ccb040204c40508cd4804700d46628017018e02c411c823f1f9e332c1258cd101ce038c3008cdb1992335c0118814801300d46628017018e02cc1238243049233446658cd301ce038c1cc8cdb199205440df80090fde3ffc3808ffd1b6e054c66a800700061dc43d2823509fe204c74d8cd6801300d4662801701c633240df815100d601a4621800882a7005c06380b3015a02ac0028c351b6e019466a8419081e178c0298cdd19ae42f436b8f4d1d360eac1ae90c7135104c610086668013005c0738cdb006a3314063806b0012333c09892471ee633543838db6806b054c666803504920c546694153864600d60b18237006a33340a986cb02d900d600b816301c6332411b817319ae149c66f81c101ce336c23f851b19ba106401a80c715d2228411987ee82e700d43d0801702c6039c66d823709fe103c8c88c9682db00d43d0801702c6039c66d823709fe02c461a81530bce347c2918cd7189e457201ac163046e30d401a8ccd02a61b2c0b68cdd0a263f148108035064633320b6c237002e058c01a8ccd02a61b2c38080e31992039c66d80c7015a02ac0028c35083205940ba8db7199633547e682010642199a01ac7db0f821c0400b816301c633240738cdb046e13fc06382430492332c669816d19ba10640b287691b6e153c01a8cd509a6491c2f18ccf217a0aac66b847d02e61c6a0b6c01702c6038c66480e719b608dc28d851719ae337c2078ffa82c733446438cd1000a01840a083190415041e22090e680bb145402cc5fb22f5005e00b8059190d016e0298f2a80b3005c125824f19963fcc669401799a2005c02c8ccd0c02054a02ccc7d19b6334400b805b00c2041c02c848108f6338466c82b700ea031202cccd1192e3344083801700b6018402c8cd900ea0ad4062405999a20b5402c8ccf055631f466d80d500ba041c02c8ccf03fa09246698cd1002e016c16a8061014a0ad41cc80c50cf20b7c03a8ce104f2336430d8624820f016466782ab0492334c63e8cdb01aa334400b82d508f2127424b849f19be3364670805d1962071c662405d8c3601ac42f40598492334c1218ccb19a20e6415840178d06005c66b82d500c2336c06a840f08fa017466c90531ffa1f1402c8ccf00e6418c66684a922d6491c295405982c601642e28ccc80b3)) (q (ReplayFast.packedGroup 6 0x1a1480986ea910b324c30b482f95a60bea409c7d10faa1fdc3be88128f97094c318461b95264ffc3e58fb486873da49aa41998686077c0cc452b905e2214295861b17322e445918b8d172a288c1be8ae0944712e45cb904b0c3a1aec511461b905e2214295861b17462e9c1be8ae3113b2154546461b905e22142958f8707be2f141be8847209e2f2c5dc85b10d7e22741e486ab15ce184c5db85cf046a473425a84b70fe24dfc5d587fd1d6a325c9ac92cf0162186c63d8e9897970f2437f8bcb06fa2bba5e5c4b90b9e2f2a5e2cbb5165a2f1c25c841f178a18741be8aea8c3b16cc30e452b908e1afc355865f0c723b1c40b837f200e247429582d91cce1bf42c98e1b135250c472992591b6d22164428b92850746d410d82cb05061fea706d00b15152e5e3098b96923b0aec1089029277d22164428ba08c3b0b9c35d880d1c1a202430e4885905e2ef448e904f20a62d2c5dc83c9110a1fec3be8cf71521414e1e486ff16a2414c5e5c6131795414e49a834d239a1fe43fd87d30efa0bdc55f504f96521bfc598491d8792197c0128817200e094c48e90530fe2413c3c490f91521414e1e48a97a39a175c10e8a96a09f094c3f887f90f121f4c87c83d1243d24765948b2f097247343fc87d309ba29d4088891ca00f3bf48038344905f20bc5c94a238b6220343c68a230c360d92825c2e51515288e40686f710121fc497291b104a6095c10a8cab1445009642388b303b6199436286390b82324c6f793df0a6a40a421b915125824d54746801f05b600948278684905f41045de86170d8a1994459837d06fe29fc5d98ba10d8a20bc5e04a7f8c72170464993df0a6a29fc21b45cf8b5e0b9c35d85cea08f197c1be86170d8a17044598c93271614d41bf8a7f806229fa820cb4d0dda2f0a57dc84715f521660808fd48dff0f2420f86ff25262162417c41f07921bfc4178858a06b0cac8058a94a05b00b488050298d3e4c3478f90fea04b04444e647a9908e4e840c1906d086218e41b787a90c6638442588083241940861ee88d309f527f65d489fd179140662ec86a8a02b1aa46b7c8471add40469f88ba8886710cc0ff500f82da18ba803c5c72715400e2cf86ab07361b847ab85870aa922b633688aca0034d040dc4e2f8a1238ba7f6c0f70285314662881429fd7102c75b4fe5874a0f2a7efc5eb1e393f6e83f817e9afb18fc3184d799afa090c6bc4fd78816393a29fc53f1f193f3e2c390fc9baf375c6c94d4582c205646a24fcd82ca0b526e3c2431b8d3efe2af81709f77192471142f782224a1417b4fa5811e07f27c2c09b00c93a0e0e081e28f331e6473d4bfd9cf639743ccc5eb1d0516d62da87988edf07a45fe41318fe21fec3c4876f0efa04c21b8c6a906e24f127bcc2bb19993d8617382e514d93d7673686d71ced3d562c784fc9ea741dc1844f4399ce14ca797ca4d0a7a290a795c445102135c66138257167933c6a00940290eb33c443a4d0f9a1e06540c98d709a1f00140c88d0e9a0701c49484cf19a06065c0c88cf085071dbc1414f25892e2b1c7b44c6f983a487c5fb413798de04da78fc57509324c32786c6cf0a6647a43538ec29dcf11ec22284a7204a01fa771cf3909f53b0e93e93469d431aa426784cd006537e624084ac98df122c6374cbf9bf232fc2f24e8788d23952740c0a10936227a733c63f0b92099c3184e3989364dca717cc9b1c720a4a713c07324cd389603490aa801711ec06c800b1fc92fa60e9836d28592f465cb8bd1078e2fa22e9c5af043a174a70acfbf0da537a61ac8ca08acb15947b04de5898e14c26f1c4812555373e6f480049b5336a40d84db7836206e42c58f149b53399c0c64da580d60a947ff4d539b862f0a6a4c21f2251351e165821b056135062dd861683d702cc06081ea9a57126c6aa4d19a7c21a8c0664cf78682475266ac21d0db12b4e8df8fb487a3241494b8aa48763185436084bf0aa22b4c66a8fc727b20ec41e8934c822f045c8594cf383aa0622674c3551f8d339e36383ab19660ffa672c5b3259d338624d84368897107c2254743805e007c0924565a60e47a20ccc16b26be1d0c0cc43678aca0d9a4c3c535261a14ca05bc0b7218e261a556c053217d261e3678fea92973e947da47cba8421f2a486c90d130e043c0868aac921b252c47581131219337e35282be99bb50b47d0818499b70b941004cd9862214ca66bc4c70b3e49343638d8f0a61335636093d90a65334e5bf89dd03be256a668c87d0a2e363c8974ccf8cbe504a666c6a10d361a9c63d4cb38b4e4582629c1010289062e0c5858296f306f46294887910e2de239ac1bd0e690eee1dd8cb282ab03640aa4ccb8d5e50a2664c42d2771331e0e781f2808f120402346618c72198263ac02d18e9331624191d6996f110c62d4c9b88fa326a44bc28f112d26f62c689bc996303249de4cab85b24e8a653c19126f10d1631c83449947191498b4ca18b0e400a213c1a9084d325e36393ec992718e49e9418d83a20632646c0e127f1321e07690b8862f013c18b4c8585da497263fc63923a531f632292b298eb006c7434c718b124c0a56ac5bd15a931b6199916898d7124482c4c69a3f64c62239cf69247611ca633c2270456080c9ed4c6381ba39520b6c57902d931760278fba98a7032ca124c4f83864f1a626c27d2791) (q (ReplayFast.packedGroup 6 0x12dc10e8d989103167c2c48ccf098e4fba18ed04103322ef45498b93107e220418e917313664ffc1c384df15d21f543be9298863b2e4c5de831d1766349c67892c691032eb4440821d0faa1df445a85849a4f197c1349007102d340e2d580b313121c7254bc83f152d0c7618e8b92908f211c7714cd7908e389a668c8471a0532764238f0c98bb211c7504bf3908e3b0a5e5c84718b902de42380b682e7211c0b94599908e16622e1c8470b8508de42382369793211c7fc4667908e199a5e2c84727091c76423871c976f211c9784bab908e408a5d3c84725692e8e42393dc973f211c9c94b9d908e4e22168c84705a12e3e4239358971b211c7fb4b6d908e4e0a12ac84704a92b6e4238ada968f211c6934b25908e4ce21bbc84706ed2c8e42390c6860f211c1834ae3908e36aa51ac847210121ce423887293cb211c8bf49b1908e45424d7c84722d9268e4239180932b211c7fa48b7908e3b02451c8471c3522764238e1090ff211c85b485b908e41ea40ec8471f39031642380c48067211c0194637908e3ce22e7c65f04d2133a2c2c38715d114fe32f889f04d21a9434e8efd06e605b437544cfa00e1baa219c113021e24021ddc5c725150c765e086ff17650c661e4892c833314fc0cc831d063210cc1dd8ba316562a343098ba50b5e087417285550db110ce42386bf15861aac263859f235a333c9ac88b306fa02bc267894b0b0a162443f84390a6e00bc0a043bb863a0c6429f819916560eec2e7858907be18dc40e83bb0332173c2c48b2b063a0c641ef86370c2612dc2194637908e184c2c486df0d7e2b0c32f8ec706fa205c1c0837f1f3a08fc80183a10dae22744a683c91de1173e1dd831d0a7e2cac2e786130c6e14ac098c9b317822efc5138a93026246d231bc31d0a7e184c2e783bb0c6e20764d78bb1171e0f2442d8a8e8c6f12dc2e7831d06320eec595843397822e4c21986c30a72268a2e7c31d0d5641fa219cbad107e2ba45df84b70b9d0eee451831c86332e8429f8199063a1afc56186ab0632162421984c70b3e333ca0988b3099e16141dd887f0872265429b802f23110c6629f8199063210ca267c1d3030a133c66e4433977a2cac18e861308662d3229fcba1063a06642c5941b0c6e4b843b7881d116e4b84513883f17822eb410d917112621fe43e9853e916f066418e863725c22074451c8a3165520762cf88b68c6f0664595831d177a162ca0d8b4d144e18dc5e082830c262efa31bcccf0c2610ce5d68a93096e20ba18ecba103320c742c484330632066418e843303fe2cac5de8bc3175a2f0454984b70d6a16c417293ff103a136e3e984da8867211c820831d0c8606642c48f450dc24d4434a8ac30866167c3c89359116610b489584b103d2021c2b4924f0dc606e2219c199063a162482086430dc21dbc5698b2b1f62154c5de8bc1144e2a4c12b821f193a4c9c64143198b3e22cc4a541ff908e190c32f8ec708620c6421984a50c6e098c7fa8faf03fd1296321865f08620c6415d8210863b2e840cc9041094a0c744d884c70d8e167c459838112961b7466e858510fe157492749b1863a26c4820431d894a41041ef81990cbe18e47638ccf08663ec42a98bbd063a26dc5c9883f1366289c03c8d38936f494404b80df0d090c764238ccf1d8e18e432f86fd253e416425980e1060e328c7f9831d0c2e18369e985c11ed21832252d0410332162c4db84c70d8e167c459837d17e612940a0887c936f0664820876f13632cac7d88bbd06fa2f0c41f8bad17822ba45b684b70b620b9c6f6476f908e162c32f86391d8e41fc34a869715861bac31793590af20b740f493d10ede06d49eb86848867211c06180b3018210ca4a5c6c719a2335a45bc4c707020df440b86bf0b162fcc45b8790913b2e3c44e892c916f437c0a0862310fe14da451cbaf0aaa24cc81a8f56913b0cac706461b93ca28d2295c64b21bd0666423852b0c86186c0cc92e106fa1f5c30988a312962e7c5d189ad15c62e9445b84bb173a325c9ac84b105ba1a1432f889d174d252e451852b0c3606641be894b1779228e4518b2492974b84309894b13622a445db821d022616bc4e6494ba5c22ba425c894b116e2efa4a5c97b220a26da451c61b03322cb4594861309722cbc53a910506fa2b220ccc61b0a5606645cf8b2517462d1c45189ad02d62a3410e83411fc5228e3098ba50d5636b45468813144906664518b2b17662d344d98a93033224c245bc5af05ce1aec11a88b72526395a451c61b0d5614ac6d68b2b177a2a4c513821f0c26228a417c2e5177e20bc5d648a3977e24c42d79024905f33dc3be86929027285467b461b97424104295861b108e3ec464b864311464d6425882dd16461a1230dcbb3171a186c595882f0c362cac5c6894b1366289c4098a92905f2f245178a992022087c417494b952a492c1a4894a971b14ac82086430b221b8430d8b2b171a2f245178a99043e15741138c82971b2ef45138a93043e2e3435b8b97866638525c6c37d15d1204e10f811310263ed230dcba10a5641045c68ad31656186c5d94b8d908e22a47d88c9726b212c45c6461b936605ac30d4b91908e22a416c86430cbe1a1425884af26b12e3637e8b238cca185a569cdad002a3e9442782032552288e4238dad002a353c42786970d2a190c32f866104c6) (ReplayFast.packedGroup 6 0x3cf408f487d8b3e161c43e49b58b3e365a159c23b05660a6a4d4c6ad0b763f0a4d3c6cf269d25ce4ed81df12b125a68a98358926b15cc14e49118b7a1592480c4b1095e0312114c031003e08a2460d241093222e2435c1e70b1605e443545a1898e1682108c2110c6522e62608587031603e42c148b5a34e363ca0f482f8d5e1aa23bbc6af09821aa21c2c38d01890e0e1c1838501891b663498a348d7b04340ef8d6885f70a6c17d829c8d274f3c27b467383b6031230ec13d19390ec607b8328867f3214985428396461aa20ccc4c90b85052e0a58b6882733edc87c4131811e16440da412d85060df4141837b03320cfc1558199067e0a0c35f812d02621f5c5618ae5103a130430e8139044e1abc1d886131a5e4dfc3398f6287631afc572858709821abc30986d719ba25a2098c61d02720cfc35f8283044e1f5c09681990d5e04c47e38613097e0ec4443832b26fe1b642c680af1a5e062454586bd0eee2b9c548869313da05ac57080791bfa37ec4b9823513ed1dde5968a29176a26d454a807902d625ca35ec199067e184c2a888b515d504c630e8139025a0cfc5de86130262284a30ec139067e066435f86af0cbe18e440b81b710e224720dbc6391db104e614187d7067e1afc0cc86af0c8a0b6409c81b7097e221c0588c7b19560cde14e820705f7012c11541b783320cfc14186130a1a2ef450981390556187209cc6450c260b6428686bf0d5e197c40b86fd070204e424989a90b5649642a884bf16ad04b60cc86af0b1e2fbc83f817f03321abc2c7828320fe0cfc97086bf186a2fbc3eb8227066e13045618ae5036e20740a3810b11721b64417821b118204b442a8a75151e1ddc480412d957e2cc45d8893505ca0bec19786bd025a1dcc6df877f048e0c22460cac914ca244457782e50ce64b5a417c1990d5e0cfc35f8bef0b1e0a0c83f833709821b649708227036e22e461a8ae5028e2cb45758933178e2ebc5708777825a095c6de46d9a32e09d219bc33f0d7e4b840cc8bef0b1e30d4357907f177a2cac5138bb3175a2ba45e08a9319e22e4c7b086bd0eed0a0e1418387066d1a4e4c5897b10aa26e219bc33f033233a41418199273638345a681ef06aa0cdc4d389b285ef372c7b8428383320cfc14189cd177a2304357858720fd0a0e19f81990d262ef44e686af105e3f1c3098551097e2b3c1418b1914f62d3c17b82e50b5e1b62567cc97061a0c5496f83bb1ee247a2417c82f1183184c1418b1914f60bdc5a8892305ca0d1c420428385062caa417c6bf0cbe18e47638817071e0e346814693977a27340cc833f0d7e1a4c572882f118229ec567885516a123060cc8bbd067e1afc3498613139a2b94417828315cd20be2528cd48d27066419f8ce9177a2cac5938693105e2d245a58a7b11822d3a417cbbd067e2cbc5938b2b066e20bc5484283944e2efc1418bc099ab435432f8639072202c415a8bb9a1761a12597c65f145b34cc40b49ed93da336c516491d8cbe18e448e4b298cf2205a593cd33116518765c98bbf17662ba45d68bc1083e12ec30e49cd83320cfc5f78bbd0c262cac4d98bbf126227345494ae794ea2b2442a8b3095cb16940e99240939b08742d789cc905f2eb454984bb105d1a4e5678a6515ce2b941728cf709761df43494a1394262b22548ca9119b62ee2509cb27165229d459788c18976441245acac915da29942d782e519a9202616e8fae8eef095c2d891c5083e202450992a0867f2f0c820837b20820df419f8bbd033222d45958a2717663d845748a931182087c2608587066605a43bb8d49272e160c4048343083636cc5e048b5833214345d9433fa0820df45958bbd116a0cfc0b58ae91183289c5498333043e3f8a19fc9b3177a2cac45a8ae9067e066433a86af0b1e41fc5138bc117262a4c8e288c113cd35265138bbf1a922a4a45acb2b177a2ba41738e2d067e22d45494e2d8332191476c855f1c4f009430b43438c72197c36285c10686324a19fc33f0666240270dc2572541384617191289c1b2fbc357858f1fb5247648e9006939b04344e64ded916e0a626e2c7f1100a4b9219bc34114ca0cdc48049a792622eb457481df134d36ce12b8ef69a67076c698cb6b0721252e2cf894a9733072c0a34b959b8a38b40ac8db295c3086410d8a9495172e545708a8b10aa2e62697c9331202244442a89349a0b1b5c1d04c339866341422284431a5d341678184491a6130ce6998f11088e3c12339c347067629920dbc6bf0b1e1abc9ea81b71bda06e20dbd3d5276a163c61986af03d238340db867326821f7e2d18b8e8ce71afc3578817171e3d6c33786731a0a3e643ef4e0d8d7e37b602683e3075e36ae1be941c9b330df4a138b8e8df71b1c2d386fa9a8f40040db4d398742349e1be835a9a0b328478a4a9789f63d5425f855a916b08045e0469395da1a4c57248af83ae14da17bc21d14f506660cc837b05ed221e64b8b8e85ef0bdc5d0488181be025a41fc0791a8d0bde17b8b4c863b34142e942f783324104355831d0a723d5c309832b05ee221c5de8bbf13662a4c08988ae8b0b086c19ad1b505960cd217bd041063a14e47ab832b0c262ef441f8a970ff21fec3e9877d15260bdc498431da0821aac0cc831d110e2ef4549861327fe2efc45a88810b5e2a4c9ff8bb30972449c2c248b5975a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27f632280b105a60aec545829d08ca1a124e1c63f27a622b424c83810b55270674c86e0927724ec4e084bb1385273e5b186d2927712e425b89ce908f2d34423490fa5de2fe2106c23d057208341a248d581ce12ca402cc3d2081151646a91b10fe220142a2891f11ea24ec8e289508a8b2f542a28a4d1672471460348d5982215144ad43959a8e395c9394301872a33ac180890e872b0d3c5dd839518850d3e1a78eee918f0fbc49b42b18b5e0ac2458cbf118060fbc5d4488997a627f2236c65f08d921be31a862f0ce245da431c8d510c6222443788b119ea231a6acc72521a933e667c8d5900093af634e83449d73007c00e86710cde09bc21b86349d6f18c431985c7086d3ad60e981888b3300cc2cc80f70a612e2e45c8049055d11b688186ea80c32e2c0248061012211b405992cc9aef373c6bb4ea3875e485a750c02b07ca4d4a74cc56d0dd526ae9c58437018234ea42bc857135517be2d785ee9d2b01842364b37966e14f459c4e57809a395a4a5c5871295247632f86c7199e2472733c65f123b24743754e4b8b5e21b20efc1df13bd31fe73389de935735bc3bb492b9256399c4d54bbb9c9610547eb4b9b979a2e6c20f8bba926713c474a42418186090221ad12b18fe00c421a4319925e0c644994e958e86375a746c5010e4a490272bce8d1a8d38fe72b8e3e9d1b025405787868e8f13243a34e7fa26617421dec6a7077910d62e384348603310c1808d2097d7505c14d4bd397a62ffc1e183c717d52f4e1e283c717a5399e0ef8b809caf102c7204c7f87fe36c489580c3042110d631c8c7f0c5d062e0178587086a062a3f0c6c70cde1f825eac54517a9386e14c82a10c7e31ea6d1cdcb0a652fd65fa83c317c136861e283c7179d33ae6758c429b3f12c406e846e9b33178c30b4d2f9cae14c249ecd2f1885244e48982351279159e70d8d98887b159c017843c9b3b104467d4d6b898e4b7a473c23511cd355e67d840b19f200146b581931aad06667678199006535b66ce8da10816368a1a7c415081e3baa148c291069e367a6b5cd6b081635b2665c5c11995396e03c841f25fd395e06087549ca700bc1f24e458c821792717c58f0b220f7a40dd29f103538b674686169b9b13cc8f04b5b8c8216fc2f2430186022d6a6a9c05307c533a66a98dc319d1059e2c6847482af055c75681591b91055e0b381571b99387609a8b471ba9386e20c84171d6d37e6753840f1d55378e6f18243048e39da6f1cea3049639926f0ce95081e3a3a6efd1e7048610547454dd780a20f926decdbd048e375a6decd89029a37326d9cc3d025936be73d840f1cfd366675c84151d91335666a8e449b2f0dfc38e4d91882247ba124cf9f0492093c7514d8f9d7e103c7644d5f9dbe102c76e46638bfe198a6a4cdaf048e34d675c840b1d7d34ce05880bf03d934b66968ddb1e3634d47878f191c5e3c1a126c24f049a092472d4d2f849234866908415081e3aca690cfeb1d79340e01c80370009079606881e499d7055c5adcb5b082a102c6f04c4398863c046c84ce992ba150c60943bd8d4a0ef2673d13d22f6205a66ac4151c7d33269848328998f2eac59188aa908f48046af83d70b1a191c7728b8b0096211ca0a80910166038421f8f908b4345cc2d04cb38b664daa26ec68d09b93276039806f053d168636385a098b319140398c58951f12e45474bdb8c922f6a643d0c5132a4cac0624c85900617c263ac41f25d12d361eb8fce834f15040d34339a7c61bb419c854d169931c632383d318e12a4610e8a1086730ce45484c5385ea1a2c3694c358aba2d5a19cc339186931367b38358986b1b4419e92dd0d6e1b4c4138fbd134a0cc49f14bc7a4b64e743424119823604645d54bc1a4b608fc9ce932486731bb43688bc706722d8435b86d3104e3ef45e04bf78b6621b25e3c3390d6e1b4c4138fbd178d27ae10e821b13d52f1e36892dd155608746754bc1a51e4b745e08926829703640a54bc185c64c020bbc145028e04040bb4b2d93b24b0c5bd491181862cb2460c0c91181180e5d786028b7316e448848098c8620225dec37b1b31036e06d8df8976b339c537487b819231322cdc47f0b350ee624c83b886630cc443d4bb18b16438a5d7c6c719652e4e2c48cc896db03946634b6b805e31d25b4c36b1ef12d4618f8c52937b130c4de4b4f835613bc0904323864618c25a5c02f221d2d263608c34864b0d241924b318552378a596c0b916d92306021911c90ef00e4643460582c21812004c1c10011166e0e0859a87730ee443b48b98c7e480a093c8b90872030409388c092730f1c1e28938935f0e2c1c489ae8b4f169c5c7486b815e21aa593cddf0d512bbe5778af69633124c24a86ea96071ad435b8b02962716a41e04b018d6e1acc5894aef8a7a2c020c0c18103b6160249ac645126a32aa575c10d1f811e3e2d9878e95cf325c44380af03d20c1a547c41f151d16862d0859f21a92b869798bf4943f1adc50f4acf97ee136c607454b8a96255a564c02f09922d5a54ac1db03ae14ba548c6ed15b12a3e1738e1a951724d414d49e38226278a53dcc8d054129d606e829c94cb192c76c4a3581c20a72514c2571a41136e9af811309b61dea329c0f70ca5284e05f8b6a93ef1ad43598ab293db101470e86ea939b4dd46ea866f086d0ace8d082b29373) (ReplayFast.packedGroup 6 0x2c2c6128c1b181a259c17185b30fc922e603c90948a7b14f425b91ec855f22e41578b8b0036007c7e7897d0d4a4bb483c497d81423a0421b496f8da2185a4b3ccf115762844585494b8cfe388a47ec3c5025922fe2058e7a917736845fa4801a83a1efa3dcc07100ea1602143c60f04eb20043dc82870da2190413a8bef0af60acc2ae835f17f6377213ac7b916c209d2441c13d057d09d613a87b902fe0a1c3688bfb0da21bb496e8a2116fa2c7c10c86b31c2909d613a81350b7618ec36486ad071a113c32f862f0dd60e1ca158f1f02a64f12434c0cf1dcd1ee63dc8801850e23fa3dcc7b9050e1b449f1854d20811eee0248ec88f7309d414386d10dda4f8c96e89a516fa04343599365070e2c7a3dbc94b0b3e37a23bad419026a26a41fd476b896e4daa344c6a90a6f40a431741198d4604649ea44d98d46337a226c1d91175107e25f83d5134e0fee1ee83d5198d0cf679e8cbe824f049c7e74199833200cc35383fb0a6d0c8e1ba92a8850f0df413ac27511fa0cf413ac28716c20c8c19c857b0d120c8c22686ad050e190481f8db90af605fc13a8a6d161e2bc45848a03238e2b2a191c2870c7604d42dd876b09b22f9c1918263083d1dae143858b02a6136626c8286883f04d420f897c88a30dfc139444d850e2d8414386d10af6113422883390d1332ac338c37f21451146307857b047a190409a85bb083e2f9c1ab8f6317b64cbc4be444d8d5a0a1c26c8641207e05fc307844d0ce211445c3896d0ee61e2498d825721f1114635b86d30eba209c5218a5914a211445064671850e13642268a5b257a1d7226cc6410d5a04d420f903f1d71114625c8bf6889b0a1c5b086d121660a1c32086ad207e1adc36988270f9a2a9454d8a9307864c7a20fc63b1c4604d431d86ad207e197c75f86fd06f619c2143c41f11fa0a1a20fc33d050f0a1c2268af70672107c3b5844d050e1a2430791c108a2272c4e4896f046a16cc3bc88030be210444d64451850e11345e78287089a1a2426c86d1232a25b43bc87bb08a22e823b5c689050e0ce436881350eea16ec320865f0c5e3ec404c938c8d2308d4689468986721a2420fc60f050e15ec16c823d083d1a2626c860f050e11348e086d3104e3ef44b68a4289b30a1c552844d889a0a1c3b5904c889b0a1c307857b047a0ce4368844d09b1137e08984de89b31edc3b5860f09b2137c089898d0786262a26fc68925721b4a26cc4d9104e1b4c34586b313c6264a26ccfbd0f9a137c26c869112cd1ede536876b86720a1c307876b214a2af435b86d3104a1dfc1bd8a7914ed1dd616c8ca3191a2ea23b5c2870c1e15ec11e83390ed61dd416c8f631eca378a3bac75d0d6e1b4c4138fbd273225c23b5c60f0a8e26cc5df9399046a3b943b9428796c60a1a3adc35b0741107e368841e850f1b4419c82870a8332ac15c844d85b2107e1ad8f62850f2d8c20f82c50672113430782dd0ed61d6c1438a2710d215044438a4c8eb73cc44418886850f08644b687790eb61db493b8287046a4eac03c8be28ed73bfc43c8886889b1dac501876b089a1adc17186d30c1e3b0452c476b889a107c16282190eba2bc44c8860f00f21edc3b582868ebb1adc45f896c889f197c9ba444d93ea107c440833914da25fc54d80790c1e496c55e82350732345a20fcb63089a1d74307844f0432107c5df877515d1107e22782190c1e107c5788be30eeb0b8c11a877518d9107e2268541089e086430785390d5a1ee479884bf192e1b1c767937f161e4cc461f8b09083e398a3dcc53912da1de43dd845113a23b3c4ee8c3f082e10647d689d688a3105c20c8450889f113429c860f0c821ab455e8a9b1dfe27d425f8a6d12fe2a4c64b86c7046a01e49bf844f0f7220047678abf266230fc6728ab70c9a107c4db8d1a9d9f190409a865f20de333c98e444f80f214e47678abf187e2adc20f844e889b183c22689f5140629643db82350da62094772c77f18d911363078339089a08643db8e150da6209c7de896d06f62b2a3dbc6b30d6e2c32226ca930c1e1904536897f15362af435b8079046a1b4c413882d0f6e200c7678abf19ca16cc32685f10d0a0fbc2518ab1089a504c20f8ab69d9f04d45d483bf1d9d3b0611a88250efe0c12227cec1089d3b8e2d9908e91fb0d441a488fc9dbb1924150412795e6049a767c4a308a13b06209844c964f132c4d542af91720134157497d8cbe25f41d6906e93571b1c593497d8cbe26ac837496f92fa25bc4b6898e9d73197c7604e1d8c76197c4388ec08ce318ec09a85bb24d23e2c74c86711d7209bc70e4ec997d6109405882769d8726243424ec1a0de18ec75f86851312355275fc6771e9641ba75ed32d264531a60e38c6886cf05ac1b34e99a6ea41bc13780c31aa9395e04292ca9c9719dc61e4dc5a05a3f126e0c5f71155351e2fa91e8911f223c4684cf58bb622aa109c2130d5133ae2c483628427084c31b4385871e0e12643c65f1d323bf246ec6ed11b9301e0578dc09807171c32f89ab1df925564aa841f127d2fc61b781b08a633cec95d85308c1b197c362860c97ab1624848492392461bb449b4bd39b8a46c22e7c2691d7a173a3b5c76b0da52eee11a891a948b081c7e84a418c8a321a2b1ca451482291c2b18e4a975318e48d14b4da32e4aa259cc64b05a2451c04490452551)) (q (ReplayFast.packedGroup 6 0x25f41a68341120925f65418347124d25d60028dcf05023632415c82b0dc123b610d821d11d9259e176934a927331447cc8142926b2bcc4de491d853a0a841018322867f1a8c353833e92131fcc89a48fd8a923a7a285c3c70a1522e687783e309f117b629d92a28a170fbc35c8f8d0a161f442ca88030bda1baa239cf6908e611d244bc5c70ac90f262e68bd1079222e243cd19717d5059e2c68e9502cd21564fc80f7261517b632685ec9083089c435435186a20d2448447a9871e240232ec3c7078a2d5230dc0191d410c8632f8ba90dd6076c48042738672048e5b1812283cf168c9ae412385ce048c357906b04e5048e17382730cba0dec091864b1f2a16448dc808f03ce07a429e8b8e811f1644325837b1f2a3d1c0479137036a03e478a83210dd241b2091c61b073a048a30dc84f0c363e92091c5910c96023c89b81b501f2048a32ec2e704e6164436885cd044e0d6c32e86e119e231e232ec64304e518f63068bca82474cfc091801d2565082e1058cba8c1b00c496a427385ce1b442e680250ac6424c1bd837f07021834139864505b21c745ec861b84064aa2306c76f1c4d158e11380248a7b18f411b940885cf2d8c173444b84a63b4a1a5c65f162641fc4fe839085cf0b9c19c41ff9d8e197c0ff844b06410b9e173867506950b9e1bd82e70a7a215429e82e713222bdc2d88113064914f62b1834b05ce16c430c8a6d0d6e21e45528a771ec214f430d8ab08ac70b9c2b1860d10aa280a306ce7325ad158e173805f0b620d2c2e68a6d0d6e27d45528a7704ae3d8429e8ab1110e20243268cf117a50b9e1a582e70c963b641bd82e70c1a158c1a588a917f2277459f84db1822186e4438c97015e2ce2306c2e7157e158e5c8834a85cf0d2c33a82e6868725d426f8a4885cf0dec30d82e7068617345fc828502590d0e02f834b0b9a197435b87a90c1a197c404888706863cbc26f86d31416158c413460d85c61adc02f86430fb6279c10f88270ef244a436987f70ba216b432f834510123cfc443860d159e2cda3d4c1ff0695197602f834b0cbe20244438aef09be2bda173c05f06962afc53686b70cbe20244438343154a29dc55882e71579186e4bf89910d6e27144b8899d043e280470a443188620284225c6a30f510d2e2e6834b255e112c1a5886b042a186c171833322522f8c32e884117c919766f78c930cba089c44b86fd0f6a007c30494131269186e1a58af088972a6c1a5c33916c60d2c435844b044e085430d850d11fa247449c8a10923b2c34362837f11660dec3ae8e7310822c3a47ed12906f639ca30dc8fd0da22bdc9a184de889721ac10a8a6d044e186c2868ab7123a2af433286c506fe22cc37e875d025a128c2258abe923b1adc2d79135046a1fc43fb87fd105a17c436984110259186e53686b70da22a94859861a869725fc1a589a512fe21ac10a899105c6247442089dc923b21ac10a897f123a264417191290d5e276c31c865f11661b141bf8c9313821d7248ec91d06970ccc1a588da923b264435b89c51402186a47eca110ef21fdc41885d690d723f44358287155514de35185368f771eec95948fd91fa1b444358db491fb23f443592ae91fb24741c386ed10d60a1c36892dd043a2c7c47e871a92731de43fb88fd0bad24d631c8def0572183248ec86b0671243e601834490d70df443548b9878a2e9218cc939063121f64398dec90d72d8c01248318b9a23f23a3c6ab0e8d062e260818a8fcb0cbc548476d8d5e3a421dcc6a307711d7632e8a7e8d230364652454585b224d21b3c6c710f9082e2058cb4837306d40dc80f91e2900961be8287004a1b44105864505b222a4952838106fe1c74139c6c50c2d082e012820b0cbe199413983670eba05fc2a286908ebb197c48742738416197c143802502fe19ac1398669123a0d9e32f817f0fae19a4368886b10620952105c02506ce05fc10587e5121e1db42a2c17f043a39cc45c8841161e15143ae490f82fe017c368835b15cd1db63b68abe8fcb0d9c143802502fe082c11789670fca22cc93f890e92cf0a1c012836702fe082c1178c97123b10ec487ccf114ae2f8460d8c271ae239a2105c02506ce0e040bf805f0da2082c3628ac3171e20c640e81e90eb51db64fa885114ee1fc47b0854184ae4662105c02506ce05fc2a0820b02fe1a4653689f514ee259c55e4541850e00942c58367070205fc02f8abb0a8205a434685a3171e07a481883068d1b4864375454199e23f8c59e420b843a39cc10588b886cf0a1c01286d10ede411a142c54709bd00961be86d10a820df4012420ba5ae44a461540258d220dec142821d1ce6210489482f50ef21dcc3be87f70eda1e2441885d10bae16b4343868d077e1b4c29c820b123a22cc012859f225a0d0c4874025916616540128c1f167e2c3c1b389dc923b24745f189db068a01e41299262841739cc50688b90cbe18e410542858d220dec4fa821b14ee2a6c4bf8a6d00f2259c55e88b312fa167c1a18abf04ae0a124bec97f14ee009455b8eb5157e08bc0b582571bf9259e8da87f10efe29e248ecb0f1c2230aa45cca0310aa296a173c2e70b5e14f2348c37d06f60a1c3488a5719e22f844ec89671ae222e2348c2870cbe18e44db8a5719e22f844ec80790d2230ec48e83428d232c2c106869118491f965808abb184e) (ReplayFast.packedGroup 6 0x212c5878b011afe065c6f382cb03c12c060728e310382038468b8067091a039c74e82a911823ab41148ea51a6e1c14057864d1ffa0fdc4258b0f049a02ac645804f160237246ae84ff0a22146490d820701d600cc1d98d589abb3d247b48d599d52376413c8fc8960302cc0578b00961f039405980af11422c0628d8ef887ef38c465888a102b635fc7f684ff0a360fdc75348c184523a940738e9d0552038468b803700ce039471880c7082e1da438088c11d5e12340e087ee9183031c07380e11a2e039471882291d4a00dc20b8769049a1c0c386870502ca3a7405980b1191617d47018193037a230443d807d00f634dc7548e97088209e42458f1f22ee3a9c1b583b31ee117d6381870d0e0208a475280e71d3a0aa40708d17006e019c0728e31018e17d43f781bf1b9203fc33384471d5215e49bb818d031e21ec4a2c36f1d2d199e03f807d04fa063c8c18e968beb039c0708d1701ca38c412687030e1a02cc0558c8b0916121c7538ea90766338c2bc8441240a301c8958f771afe147c2fa8f3d179508a60738e9d0552038468b803700ce039471880c719162514753848b04523ab420887690e021fbc0e081bd037e3abc7018dc9049a03fc055911126521b3c18f8b0f0ccd08a64a28ea70916039c74e82a901c2345c03380e51c62031c58087190e1a08a412646e39fda35fa114c053006e178c371822904f201fc6f384411afe13c466f4b0181ca38c40e081bd037e3abc3c9ce030f2637224e0c5171b911b8e1f186e3088248146bf494581ce3a7415480e11a2e019c0728e31016602ac64583ab24763ddc27f8945193e146c2888eaf1b922284246921b049a03ac10389c0928b48ec27f80b307563ddc7a780e71d3a0aa40708d1700ce03947188c8b1d5a05946ac831b1b922c042438ea908a63d2c65f855f1c06251430788cf1afd2c0627f83ab0156486c12680eb160227026acc0e51c623ab40b284ff01ce3a7415480e11a2e019c06380af1d5e12340e090d92622063c0c9855f0a62380a6a5ceab1bf210547a68ea49a3738c4450815b0eaa35fa689d103102d323e52489b09187240490641eb9316048c461410983d619546688c8f02110d16352836b0689343e1ad8afa9a0f221c32f880889bb1f4c26e4d03854a1a4267fc0dd0fcd33de06890d8951b14b429784cb20bd25ee9048e4a88674ffc4bd84331519337e2f183de933b044c4ce4aa5954a378a663caa1043228f265fc5792715202e06581e28be70e9c22385f3101601f2339c4930ce53296278933c92eb25d46bb4c6d803a448261fc06b21e930ee61d840f0822396261dce4f0832394260fcd911b1d2b162ae8bfb1b350fde7f783f71e1217ac7524a6194c22b1410e89fa94c32b145304c0384ca05fa5a4c58f16912fe617182351ea625b2196c235065a25b4165901e804b08540124bf785962f925fac5cd02592f9610c8d0697c318440964bd19bc2212620c8848979f39c42088e769763262c1af8c42974b088c11080329747340c0324b2582862c940a04b8ba51a15fa5aac0dd0ae52d4e307912a950b01b42418ffe943703dc1d78bca93d727ac5428219143525ce4b98b7c967f146c0a2465b8bfa196a126c24d1ec52bde35f8af6872b014c02692b285df163c88382ef1eaa13141ca4b3da3ee04b259ccbef044d2486849863c901f080c49086391c423e4c40785db23c2197c1bd862f0b163f24304843713122ea2407c2031f2644e4710892121ca490c00f804f00962ec40d8880f0c122212407c6390cbe203c3424b379312198258fd1e1044d24860bf9326814341e435280a0863b0c7467b48fb91f6095c49046818d020a82587c5210a52081a580c5250a3e081a502cacf140a48e202dc7f500b52bde0eb8d58930316e44c04aef8c2a04b2567c47b088640ba41cc4071071122639687a10a121224a1a9212959700f403293f301a238d2558d02d040d2a965528e610496091c6dd447182c211c40ac8d4291b323646a54aa59cc2141c6e38dbe95233f346f14a8384c60a7a53fc145251a006c01788b88cb7196c40b4a798cf62e8a53bc8e70dd529d66d3905891cf301c85d42b991ce236a14cc2b924b60a62526c01b1ca5292605880af0721290e30a835c944f02c481549bb987a1b5420646378c6e13e249bca0b081e33ea495ce17081e384a35ecb53137624dc35e8a9887632bcc08e8b230761231e89e917b0dd5077e674855b03be2bcc2008f0e83bf33a42ad81ef1c8e24ac60981df118e25ca45fc8bf1cf109d69008274867f1a7c19f4a119d4e12247574a0d9ae6100c8bd8ec29417343c6fb8d0f19fe35724d6c9ad0bc9220e3678b23110600ca500c6490b7e08842f249f995e637aa4f1c3491249272e53a8a8a8a57162429549678d9e259a141c6c90d5a176414149c98d5636b21a4c349262515d635686c90cbe113c375906f071e0e1c9df84990aea16aa4e2c4c10d5e11544cb49c180a600ca08cc5d90231062e26085870c7616ec3bb818b20422c8a4d6c0551755215642a823a934f240441d4855a05a0b02271c3d307b62c8a141c3dd09c60f5414146cd8d9a21524ced29d0bad21461be92dc8fe3214412b87f10f1243e2492cac1068e25721a6c34d12070d1c1a08924869b2a041a6890290a7214c8e640e9811203a24c6c21d043627ca4c5c37d12fb))) (q (q (ReplayFast.packedGroup 6 0x241148eab088a3aa42248ea5274a50ac31186668d2302bc055805101ee2c92333cc8b0dc1127e01b815f1d5a002458082291d561da40b287030e0e1c24386874f0f922de4701849f1d4a199c22084450d21199e58082291d56031c057920500fa129c6bf847b1a6d127e0af8ead006e2c043b487090f921c0c38682291d560024057844921ee2b3c9028d4a884310846bf42f7893e380a0becbf50799057e3338d1705ee3a9c0048b01016602c4055800d1c6227940af824d02fa1c84752417d842a02ac05980b11c62279474e82291d5600dc58083a510d21c3c38a8ffd0f3a1f2464d817d079a011c35c85ef226644d2434c0ab016602c44f28e9d006e031c408807d04f209f40c78e9703de0dec8bb4767a3661c22390c5e30259057e22080090cce345c1148eab088a3aa42248ea5274a02ac05980b105ee3a9c0068e3113ca2ea2006cd1704523aac23e8b01018e077400683f70e9a1f140af8ea5094e2de422084450dc7380c348d3c31d51199e00482f701ba0fdc2cd8ea50cc7037c580812d0ca7178c126459b9d4e2c04063803d00ca1c0438487050f9208a475587a1193613fc06e8e3101be3a7423e8b01018e4e54754816d1c0601a40de80170a231ba475843f78ca638c217bc0090166322c28a866322790a9628c851105ed07d613c828104fa397474b8053248900261148eab1d5e2c043908ea70012345c0fa8e3101c63a7401b800b1d520dbc16388688017038c74e800b04523aac23f8b01018e0a9425387c3049a1c34408827904fa0fda152c0e31d3a019c1148eab08fe031c05980af0156322c22084490b3623147528e97075a355415284390c32199c80287670e3233bc12681c51b92014c70180ff1649199e1d69143211a39722cdc441089238e41d68ea483eb08a4755847f1602031c00687c50959003601b81dd160208a475580af1ffa1c1465887691142056c7568d7f01ee3fb427f8c9b194a3a92005ceb100163a740718e31160208a475580af1ff61f143e0870503ea32c42cd88a102b613fc371400b80ce08a4755847f1602031c05980af19160b1415480db0f861f0438687ef1c4a09340e38e0306de372401b8ea901fe199c220844902824ca47528327158e081c5e240098e423a9c7578b0104523aac06f80dd1d3a38c40048ea900da002c75882a90d21002e75483a901ba38c406f8e9d04523aac7578b010c9a002c0068ea4801700f456784430f8a1f0c005824b0f3a1ebc15283cd17a632da006cea900da037471880df1d3a08a47558b01001a340c74b400d809a037c126828f248900261148eab08fe2c0406384ad01ba38c41148eab08fe2c0406387c50f823ff4587800918ca389400688a11c060fcc27f9328961f037c74e80b319160aa41528eb11d2e18ac58784390dca1efa587c0df1d3a0a9474b82a91ae23ac2390ceaf0e42357475483b3161e345c06f8e9d05520a947588e971c7235c60448c4704992c3e75782291d5611fc6b887150f922c3a6b8ceaf0e42357475480a31602031c6bb8e9d01c638c46b88d7f02b6065c7798cb09aef0ecc15482a51d623a5c71c8441058e20426b8c2291d5611fc58080c7222e38c401b8b01015e35dc6584d5d84523aac23f8b01015e35743e287c30e0a1e743d7870d1ae23a7406f80e31a2e38c42229205006e32c46bf8d778ed22284756851b1fd935c615482a51d622c041148eab025e3a9401e8443074e32dc1e6824b17a5357658082291d56031c25384450886345c75280df1d3a0aa46bb472184523aac757847f0e42345c06e8b0f1c6208a4755847f1602031c3e08c651c4a05944508e031da23ab2632c7c50f821c14004800100c92c3e58082291d56031c256472184523aac757847f1602031c0598067161e37240e387ef0e421f043f684a7088211242228ea51d5214d42af859709fe3a6a587c2291d563abc23f80c7016602c40558b0f1c62319474e836f1d520ecc6b88e251aba380a6bbc12f1d61357607f80371d3a2c041148eab018e02ac1268d7719621c0c384870d0f9235743334d7781fe322c28093290d9e146c2918ead179605846bf4d71960208a475580c70f82129c6aec0db08923ac46acc12f1d490dbe01b8e9d04523aac23f8b01018e02c42228869094e09e413e87c1049a3a5c712917706de380a587c06704523aac757847f161e13fc0048b0104523aac06387c1094e11147b48ea8961f3abc0e0806704523aac23f8b01018e1fbc98887c10abe129c2208445161d2c061148eab160210647564d4b9afe34de2108ea8961f14d47544b01960208a40598b0f0bf6352a587cb0101662c3c69b8ea51e9a17fc3754d37845210547554b0f84523aac5808c9f082a3a92580c2291bf1230620b84111d4a17d60978ea68843063c0c98e0301f248721fbcc471d2d08a611486771d6108a60708d17006e039471880c70452230475683f71d5e108442585f500ca194e450815b0a2e194c6bf45f588423a9c24583f71d5e039c74e82a901c2345c03380e51c62031c38085f50fde06f4701442191823ab41fb8eaf04523a940738e9d0552038468b80b3015e145489f83fd142e3da42f383a30abe3aa4243844708421ece82b87b287ef2304756822901ce3a74154864d01c2345c03380e51c62031c057848d038234dc38c87ef1ffa1c14386874907ee) (ReplayFast.packedGroup 6 0x3aa2004c0031d5e000405980af016222dc0718d171d3a028c6bf800b0e7a01fc13c827d00123a5c70181c5041e09bc0ca80ef219d01fe005870f015e02c405988b71a2e00dc00382291d56031c1498f2b00fe3a9475484411aa9002e0518d7f015e02c405988b71a2e000c757800116023ff43828cb1029a05846e48ead020249d401d84ff1d4e4dec00540a3815e02c405988b71a2e00dc00086a10d4e2c041148eab0156322c07d80a3017608145e583a3045608942e685e304f23a942248293275e0f3205dc0e30499028e07180dc800f157c00380a31c0602ec68b8193032a38c46bf80e301b60376027824c81b700042af80070146380c05d8d17032a35fc0019241031e1a943508c8b137102ee00180010abe028c9208e03000e063c06e8e31032235fc07d80ba8147001c0c78be9000100ee080851b24e9001e01d8e3101c6001c68b80031d5e036c051836f0017002c75440db818e08a47558b0100063abc23f80071a2e00ec71880f5010e3a94000859709fe036c6e4810124e903d63f487c7095900ee0038d1704523aac0018eaf08fe000458080c7015e07740e0803b1b92021c75280db0b2e1fb43a888a103c5036e0018eaf016613fc2848480810f112443390f6800f00040578007007704048c3400784523aac0018eaf01ba38c406f8e9d1602031c0598dc911421dc43a687490ea21c1424487c915963a9c06d8ea51e9a17ec758400380022c04114800302aa38c400680071d4a057c56587010e7200ec70180f503ea345c0aa8e310076380c0c88d7f0092000407d8087023900ee0038ea5160208a40aa815f15961c043cb808700023aac0578105030e49e401d41f5800e3a94580822902aa057c56587010f2e021c71880011d5602bc0c984211c063aa408281870abe48e2043c0871c06063c0038ea50002000c0aa8e31001a2c04114815f15961c0439c80f5980e157c5a8817101ea3722043c18f000e3a94000800302aa38c400686a50d421a9c58082291d56031c0588c8b02be2b2c88f87051a2e037c2cd8085010e3a741b88ce31d2e3aa423d8da4801b06fc5a88dc8800f0554718800304523aac05980071b92003475681f509033a6c7534421832e10820fac507192900360aa8e31193e3a9c331800c82bf055400180010d4a1a840578c8b18a222820aac00300021a9435080af19160554752815f18a237240ab814d1afe13c42aa415f82aa3a9405580b30162279474e80af116e345c00086a10d4e2c041148eab191632c4380875f02be11042228ea9075a32fc8a98e030c3207d441981951afe03ec02880331796083c72e91431d2d07d600080b1015609e4140827d1cba3a5c102805315c609ba0afcb0119621c0c386803700021a8435380c7016202ac6458699008201f413c827d001239740c78e971c06081402990c304de065457183d50e8635fa0aac1551c0602bc05880b3116e345c1148eab0892019c05589e51d3a000c00086a50d422c046458c511b92070c598851082ab02bc05880b3116e345c1148eab089202ac4f28e9d00060024408870b0f2e301c0b6803b8abe057a004c0010d4a1a8435380b1191609e413e8154800708a475584ff00123a9400193f30e021e843968c9b1d4e149c01d8dc882bf48e475440038002000c27f80091d4a08a4755815f1d4e326c3d1870d016602bc05880ab114222dc4f28d17049a1124434415f8a2a149c0ab400984523aac004848108fa17d4758415586e23a5a004c4ff000208a475580af02aa3ab428a85171d4e37240af8ed71ee600220afc001029a35fc07d8ca482ab000429c815502ca055c0b08e31063e42746bf4155800205540018dc882ab08a4755803b0e6e1f24924403b89fe000462792311c050026627914d1c05001e0008003863e0404888400184523aac00481f51a2e127c75281550002322c240847d08f63ac47538ea90a3e149422d88cc800307d468b815f1d5a0374718816504523aac88c815509fe127c75281f51a2e0374718800904523aac0558c8b007200ec6bf8e5d00023ac40018ea7192a372429485211435000e24f8d588003000c003800102aa13fc0af8ead03ea345c06e8e3102ca08a475580df1d3a002458082a901b6486c3e28dc91ffa149c1f98ea682ab127c752815f1d5a07d468b80dd1c6205941148eab01be3a740048b01018e02bc0558c8b0c463a9c23e86571d620aa406d815522321f046e48001007200ec3f781471afe39740de80f7064e380c1d78bcb0aee008a32bc6e90011188e24f8ea501663a6a24fc15f1d5a07d468b80dd1c6205941148eab01be3a740048b0115961c243e480db0a2107d60af8ead001208a475580af03ea3a9424f815702c240f46bf8ea70a4e3fb224fc1f51d4a188c05580b3001202c424f8e3113ca3a740af8ead160208a47558cb10d321c043848279050209f43cb87c91cba3a5c8538f131d6218643158cb71d5107d631180ab01660024058849f1c62279474e8b010cae07d434c4657815602cc00480b1093e38c44f2815f1d5a02bc645815702c235fc7f680f70a5214841d78bcb0499188e05580b3001202c424f8e3113ca3a7458082291d56110422284491d523a941d693a5278218643118eb109020aa43488cb10e021eb432b469182be3ab40558c8b02ae05846bf80510d2203dc6b746238882)) (q (ReplayFast.packedGroup 6 0x13fc0058eab27e61c043d0872d19363a9c28d8dc9189e380c0ce927a8017047c02080dd020638c42aa84ff00fe3a94000803d01ea322c0958ea700161c043d08fef26f611e475491e30965002e001800a8257184c30a8683049a183470f411f820638c4000807f1d4a322c20a884b1d5619f441590e68207040c0208120820703d403f8ea50006063c0818eab023e447c68b411f83ba00040d181af023d040e0ee80d1020606bc023411f856e437a081c10300fe3a9401e818f01ea000c0008d17237603f403e870f0e0a32c4425861321ce44ac2c884748207322c0d2909881fb00042208447253e289c5e48ea881eb0374020855c81bb3ab40208bfb234a3ab4020894c80ff01fc06e8041191603f407b8a4d01ea040c2dc89aa820703d40208a4d0aba322c36080fb8bb23cf207ac04101ee372406e8ea701ea155475640f58a0e10445d640dd80fe010402890bd0bb203f407d83ab19163cf42ff92df080101fe99e804180060104755807f01773ab420c8930814713fc28283fd093a3aba03fc0411d5602ec220807f0aa2028a05dc0411d5613c4752841509a6000c01e93f30e061e6c5fa83ce814713c475280030002112468b8427009202548e58415124501fe2788ea500823aac269800300fe3a9c7b48ea9082a00f49f98443074e028a03fc4f11d4a13bc0208eab080e01fa051d0c90e0501fe0018001125a156c2248d170092506c04a40418002010403f8ea501463aa41d390e7096642ec24a80bb192e036e40b855a81773abc75384d300063ab4204860a81470104043c001091e12ca03fc4f3008d01ee341824c80d71c5c65840418b1a011a005ccb100ca345c0698f291d39000e00080031c62002c75580411d5a055c0b081cb1afe48d484e86cf03e61b0c5fd84bf122219d482c4041800638c4000800b1d5601040f68c8b039637240a68d7f169e0d8c94f4041831e010468b80370192019c0058eab000638c433b86831d623a74154806b00f61c2c38986f9059e0e4c8048b6d03760f9c757406b84f209f41408e97101e397202cc55d0b1e2a5a021c121023a03f427a4041800638c40208042808f322c84c4043800638c400081ed00060734718400b800638c40008f830016000c71880418002322c0d48d7f029a05846e48ead039607cc0d681cb0dc234f4020851d0a26093402585e120ea430a020c37d028d00ee64586e1009a000414b846b052a0932005c0031c6244340058ea51a2e000c71880370082063c01d8ead02ae10640b08d7f246a010c27f8b4b07563aa49fb8ea68087000c718800b1d4a00ec75681611afe055c91a909d0d9e03dc64586531bae13ac490824c8077002c75284a3000638c464580431b92072c0238df9075600ec28d8401028e0cfc7b74047849a01040058ea5008e3aa41d680530bc6089c1f19281109d011e020818f1a2e00dc222847b0045010e020818f00163a940a68d7f09e2345c01b84a300863a9c6fc847d0ca60f7c220802280872ab4126404180163a940208ead02ae05847be8d7e808300040058ea5000638c412685e3126635fc0a687e71b91008e067807e801710540058003221a38c2005cd171d3a008c3ce8e9d1a2e008c22483bf0946002c03a846f1131008e224870f0f621f144088041008e09e413e8e5d1d623a5c1018c47057a09c4754861918b5002e74e844900860efc03380031c623ff4126824b001635fc027802300d63a9c02c92350a46146c7054059991637240ab808716623ac490480590746132428c83cd0b9a18f2043c1c702563abc28a8bac80d735fc0018e31074a11f41fa8fe519360f3435c84d309fe16bc08f9235226206746e487ff1c06070c59885ee804735fc01780eb01ee03e46e48e0303862cc475892091d4e0e9423e83f519360f3435c85b51cfe17ba005c0031c62322c0b0814d1d5a37240058ea70076146c93a802f02063dbc200400b874a326c1e684ff0b9a496493a4009a4ea3722003c4491029000e0ee815b02ca22846bf8ead01ee000c003851b167e050c36680c10805001e0ee88a103ae002c0ee81651d5a0fdc001815b1afe228407b8c8b0286144c8d480071a2e01bc02485c317564a9c3c18616800f380c5088ea71d5e07040688193006e03dc0a184ff00d2000465280071d4a3fbc2f987a31ffa0024754400b83ba059475683f714223abc0e0815b1afe228407b80d1000201c40e88501265213fc0118d1700ce002c0c792bb030a460c2af83831d2e4c442cb82ad0fd23ac43e38efb09363aac6fc8ea9088a129a011c071138e068c01183830b3a1092005d32909fe3a9c07b803700163aa465280071d4a4dec22391bc8017019c99484ff03a203dc0008ca5000e3a947f787a31ffa00263868fff21ee0a8c5e48eaa800f03dc6528ea5006e212c20a851b1ed23aac7a493291d522bcc701818f0be5000e0ee88a103ae002c4504001800e345c06f8e9d00063abc0048e3104523aac580806b1d2e0004147824c80d701ac6814001800202c4107836b04dd002e18f8d1a800f000c75782291d5611fc58080c70016129c3e1870d000e00dc03e4007810e35fc0048e31000e02bc0c7819305ed002e1148eab0892002c752408784523aac0018eaf001238c423f8b01018e00fc0cb80871d4a002c03fc86700f9002e00382291d5602cc22084451aaa) (q (ReplayFast.packedGroup 6 0x157c30c84170e6a38c40b982a304c63a5c0fd82590ec61c1437a93f3074a3aac0568ea6802f01fc7528f1f0932002c6bf80131c0603bc01f8d171d5a000c0008c8b0126063c86b87230e72005c71881ad029610ec5b593910abe05c40e18dc91c7a417a00bc00b1afe3ab40098e0301de000c86b8727037a181c755801703b206720a5cc8b07d101fe01f8d170002322c8ce942b07d24e92009c03f1a2e01d400081f51d5e12642bc81d5018a004c0c79279031200b400d802f01260244624845f04c2227415a886505f5004e03f8eab1d5a00fc68b81f51d5e12642bc8d671d4a104c0058d7f09ae01140ea800100ea031400181931b9203b486b87230e561d7c3d0879f1c323a9c29a8c4108820f2c00981a319e6067c0a58e3083471864151836104d6097474b419383ea3abc2bc849900ea00040aac0ff031a0e0c888407f800200fc68b807f021307d4757407f88ae01d42bc81d5197e07e4017801f0b8e1e1c04a8237113d00fe756800b1afe000c0008077007e38c40cb81f5000e3abc247807f1c0615e40ea8f4b17923a9426b81091b9203b4685844102da1b1c4c341098af2123c0dd818d087609ac803407f807e38c40fa8eaf001635fc0cb80071d5a03bc0de819d03b2005c393874103463a943a58f4b1fd23efa01fcead00ea002c6bf8003019201fc7538411196200fc70181950c0a055400381931d4900fe0018ead00fe3a9c2088cb10e0e1f7420d803f1d5e002c6bf857902123d2c7af8ea509fe135c2a74109883600fc757857900fe073c24c8007031e3cec9bb8f6c80ff106c01f8eaf039e000424c8ead00ea002c03f8e030af208a4003818f1e76061c0c4810506ee0422114c07502da169c5b6407f876603240058d7f032a1814138807f1d4907d620d803e815b000422b8497096500fe7568ea9001635fc01c8003007e32b4755403f8002123c2598c8b23c500de20b802389ae24ba008c00b1afe00e4001848f09223aa475384110a061c5c03240079d56033c0058d7f007e000c0fa8ead00463a9420984d721ee001c38780110159008e0fa8ead1d56002c6bf803f006e3aa4222847b0832008a01bc1f51d5a3aac0058d7f007e000c01b8cad1d5d00de114807f1d5609f401b8e3084fb08a403f83ab04e301d40058d7f007e000c6588103088214d465f855f02aa380a114c1f5001635fc01f8eab1d4e11f47568003223107d6755800b1afe00fc001911f1d4a07d465881030e021c2422084450e721f247548075029a3da475382291d5e05b49e08e030abe329c0aa8e308453000c7fd84891c6207946e441f59d56000c88f8ea5019e37e403f8c9f1d523abc8af870f0e6204cc1ec8a6e8267002c6bf800309fe146c0998dc8829b13fc0058d7f0006053403f90e10a363abc6e481c726323dcc3838cb0829b0534755816f88a6021a0a6c0cf029a3a9c23e800b1afe00fc1d684ff00063b5c03287291fe21c0438187090f421c343e483f3002207d46e485171d5e08a470181c5032a47f469f807d106605bc269855f088209e41b0888d24d20f7c6958e98845313fc1d68ea7029a033c001800b1afe00fc03287090f9211f438087a107e600440fa8dc90a2614046458e3d0bb204b20fac0031dae3dcc23e8c4f2426380c757905b197d05362518df880ff07d4757807f092e3da400082290a6a157c0a684b31d55053627f800b1afe000c251847f029a31a46e442299ed213fc24b844108a6116c7558d17019e11fc102814d1b910816033800b1afe000c00080ed038e1e9498c82a30e5e334438692051c6101fe0fa8f6909fe002c6bf80390006380c102844108a6116c755814d1a2e033c6e4819500fe01f2102d12b0a6a490430783de83eb00048708ead08323aac22990ba82ab002c6bf819501de1c0438187390e1a05540b841f3801635fc701819500063a9488f8eab091e41620aac00b1afe065400081c51d5e126443989a302a907960e5800117320df40f941bba44e4aea0c2c00b1afe000c6e481bf030a110477641859b9206140d4c00121ce42ec9b74185837e002c6bf819700064d9c398874d1015032e0058d7f08ae06a468b870f0e221c3403380cb0e621d3c0dd8e03030a3b446228dc909fe4d9a0ddc00316f106160058d7f030a07542bc8a1709fe145c9b38dc8830b3a9c0058d7f000600047578a110382061438c9319054637240e88bc88347002c6bf819103463ab20d4c00b1afe110422b81a5a40a345a00bc0011792005c15a8e9c802f002c6bf80ef037a1cf40b8855f00022f241618eb10576005c75383b31efe453c2e08e1e802f06f4034848b002d068e0058d7f037a1d5c755819d01a2427c3028eaf1d4a0c6c7a58ea70abe104439a419d837a002c6bf80ef1b92034443b86050e7a3a940b881938abe3d2a0c2c4ff0a124ca46e4415f888211141f0804d1a2d056e9f99049159d00f601e876882af1a0c74e40378192000c65880370e0e3abc3a78e8282ab3a5c43d8e9c829b3aac20c8df90a363ab2095ceb105523a7208fc5350a59040e65880c9223503d615180c4806f0364001803719621c0c383870d0e9e01f48af8b7908821b8a06ec1c101b2000c3e287c718ca1c143a78cb12796079468b82c91cba252474e407f9c0a313a020c001002e2274758400b8082000c000807f1d4a03740818e310aaa) (ReplayFast.packedGroup 6 0x1a2033c00d00223724023800b1afe03b40048ea9090a0704036800301a21e92023c4ff0a12019a008c00f00123aa40068485038201b4001807d1c0601c40e880111d5a011c2af818d19ee01c400082a3018a125475882ad1289004606880091d52003424281c100da000c000801101ea33da023c04700fa380c06880091d52003424281c100da01fc753809b07de021c80e87eb0cee1964758409b80fa380c04380091d5203440068485038201b4988408783a201c400082a3018a125475882a902ad01fe28d923a80fb03440058d7f001e0024754800d090a070403680030ac2329c7f8873901521d24034c1e10592055a033d23b1d4d011e007800d0382002c6bf800300720344762400f801635fc0c78197191a345a006c0091d52002c6bf8eaf001a3ab40078483090e3a9c758804700721da4380872d00ce3a9418d83ab1b92028c9b340679d5e00340048ea9001e121c75880471d5a002c6bf80390ed21c0c3cd84790002135c1d383cb088e107468b873500de380c0ea82c30189011e4608eac807b118c8734017882e03447e9803c801f00347568eaf00123aa40058d7f0002076c00b849313623a5c0078ea5008a135c1d3841701a200f438087030e0a1e5c3cd83cb088e345c037889d1d6230fc7bd81bd037e157c70181551b91003e75781db0002005c24989b11d2e003475680091d5201b40058d7f00060344007841111823a9c758923b06360ab427f92c51b91003e0058d7f00723abc0ed8001002e124c4d88e97001a3ab43b487030e1a003c68b819710f6055a007c7031fb21c043af870501a2002c6bf803903b6000424989b11d2e0024754800300de4304646889d0ce621fc13c818f1d62210c1518e9d106e30fc12d9143001e06f486e4017801a3ab40058d7f00063aac01c9118801b3abc00b800d1bf20034757801710960106757803f892600042598461008d0036757800b1afe000c00080670072034403287030e1a003424984b30882118c0d2400d8006002c6bf8eaf0072034403287090f921c043828067002e3a9c75580071a2e01340068dc9037e076c020400d9d5e019c0038d17009a01bc755803f175a005c75380091d52120c1d48003001635fc01c80d100ca1c043d083f50d721c243e487050a7201b40008c8b03b201040de800d1c0603fc8a0889d064e3ac41d785e9006607dc37780f101e61f6425e404180de0024754848300da00043f782a30082031474e84a11d6230fc74b809b0951001e0058d7f032e001a033c0d100fa002475480171d4e120c1d48ea500ce01b400080690e320a8c03f806f0ce501fe000803f00fa124c75280091d52005c75384830752019c03680690e320a8c22681851a2d01f60048ea9002e3a9c1d48ea500ce1f0c75580d9272901a60de81bf0f25019e3cd800b1afe01140048ea90002019c7558493096611040be40678f36110c0be403f802e3a9c0048ea9001635fc27f851726f601a46e44017a27e184c28a855a8027184c2a94009802e345c0048e31001635fc0cb80070026032c0434017802e021c75580091c6200fc7528013001635fc03e806709fe145428b8ea71b9211f42038fef00d33dd49b34067815a021c755847d007e3a941d2806700fa16540048e3101b2002c6bf80450836000c9f98dd10e021e8439c8c9b0d7205b4701806901de06f40c8883502e2426c3778f3509760b942db8fa280fb002471880871d56036401f8ea500063abc0e0807d03c6063c20a80dd1ff501f6001803f1d4a1d3438293f280cf00fc7528407015900260338d170012123c22b905880133aac03e80ad000600fc75293f30e121f2438280d500fa019c68b80010012372493a807f0396051c00d8e0300d202940e28eaf071a05ca052c47d007e3a9403a80011ffe0a8c062849b1d6230fc1548e9710723a7404dc4412309002623e807d0012000c01f8ea527e61c04396870501aa00049098eaf02da05cc70182a300d2070c7ff4009801635fc07580ed001101f601f8ea5000601f438093f280fb13fc01f8ea500261e843968c9b1d4e14540998eae80cf026c27f807700ce004c0058d7f00060004064807d032a380c05284970766145428d8cd11d5e372415180ed038e1e9424692091d61029627f803f1d4a004c0058d7f00063a9c4258ba30e021e843968fef014a284498c89c080fb03240058d7f007e3a940228003000e01f442580fd020501f6003809b001635fc01f8ea5008a004c635851508823abc03e8e050265026e01f809b1ed2212a04dc00b007e35fc04d8e03032a3a940228003020611040f9409b80ce002c6bf800300fe3724076817b1d5e071c04d8b8d05463da47538a110a1203243d2409b80fe37240bd8eaf001635fc076803f1d4a000c755809b015b3da4753409b880e11f404bd2130a121cdc3d58fee807f004c0058d7f000600fc68b814d1ed23a9c0b78eab000e033c0cb81951c62380c6fc8ba30e0201fc6e4848902f63aba03fc0ff24e900fe026800108b6024c8ce83ad07c23eec62540138212004c01f8d17002f117c22e8666802712640058d7f0026380c077803f1a2e3ab4001800100fe3a9400b8097012a063c00f90d70c0a10dc391809b0abe0fc200bc00b1afe01fc75280450932004c70180ef00d200fc68b8ead0006000413c8017003e012c21b91531cba))))) (q (q (q (ReplayFast.packedGroup 6 0x32633b8816817700a400c8d4f044902b64aa89628153178c1de8ba4814b02647b340a395f22aa44b68a46813f2ccc5e68a2f153202762d9861e8137331c3cc40978b7a1792041c93f277623aa03fc0b1015e020c4d3407d80fa162458f807e812b1ab4478407f8b12478403f408784861e6200bc8ed002d01fe2c4864300fa29c4370837b070e36d41ab8c7914c21bb44f5407d8c86162403f807d030247843708c59002a021c150829b0112098466b89010d09021e03e86430b121b848f08c59030201fc0438261051e230a043c0150d363164321829d0112227434284af135d01f603f86430b1215e421480870dc21a6c00a81db06e626c404484b100f9021e03f84290af201d432182f103b60dcc4d8899501120a842c491e124b101fe2c487b900fe1624321929b0af901fe218835880fb190c14e82a1107609945e2407ba73e4a340bb4073821e0434534406da3e20a1a035c6d717a101a633b838d0c861ea4342406786b608d4032c8a50001011e3218685101212bc5c740458c2a22f2020c02900e6006403a822d0c7e18d201fcac7023d00f64a18063174100ee17290170a821dca01cc501276e2e2a01bc5210291008e20b84191cde3d3c73a401791ee086448340139b6a2e046178a5d16822fdc56040119bf6091c6ff400f847e1b1468f400d880a5074938400b976e347a004c5a70781001e61683510c5205d46cd4003804e00b430e4001801a0024754806d001635fc001800f1d4a000427f80071d5e12140098417082a3ab4755851b1b9203b40e380110d061e940698e9c8027001c7578001001e3a940058d7f001a000c00981331ee61c1c9f992e3007e3aaa009c001001e3a940058d7f00063ab48588022800f00040078ea5001a002c6bf80030a2a147c75684f9006d000600080171d56003401d83fd076a100c0078ea5000e38c400584171d5a31ac91080128003005c755800d00760ff400f80071c62000c64580011962345c3b09098800300247548001001e3a941d3800b1afe00e4381879b02f9000600b8eab001a0004083401780123aa400780171d4900ee0078ea5001a002475480030922056c755400f801a0eac00784ff07fa29bc006849d1165003e0058d7f001a001c71880091d52000c000812f1d62121c0078eab01aa00ec01e8c9f0a363abc6e4813301da071c3978731186230fc38682a305523a5c74e839d05be09e41458f2b1a2d00f60078eab000602ea01dc00f1d56003409783ab07fa2eb424e841901b63ab2007c00d0002439c006923b0922001c718800b088200ec6e4807f001e2ab403d403b8002003401e8d1709220024754812f1d62121c02080c9001635fc01c8003038e081498c8e030e5e06549fa400fa3ca4162006c03b1916003c4258df3001a00ec007884b0cfa1a0c7118cdf049900fe0698156801f002c6bf8039007600340c7800f00123aa475383a9000e38c40368003191601ac9bd809f1a2e1eac7ec819f0e12380c97180ef01a61bcc08a8e9d042e42b472e804b0e7500ee6fc8eab01aa0024754800f1d4e4dec3d5870900d100360038e31001a072c00081ec801f13fc0038e3103ca00366e48ea700123aa40058d7f000600e4007800d00764dea006c00f008a002c6bf8039001a372407680091d523a9c1d4848300da000c6fc86771d6200fc75781c7242643ac397873703ee1ebc3d5842307f2186442186510f4a034c0648e9d1a2e0a2c5b7400f808a00346e480091d523a9c24180071c6213fc2848eaf001e37e41f78f5f0abe19dc0088cc50f663ac2007c00b1afe00e40048ea91d4e120c001800f1d5603543b38064801f3a9c0038e3100123aa40018f5f001e157c2318cc51a2e1ec43828cb0808b002c6bf8039001a372407680091d523a9c1d48483000e38c40018ea51096025c0228eaf09fe011c7558f5f0abe33143d8879d02f9011e0048ea900064fcc06a87090f924e52007c001217500360058d7f1b9203b40048ea91d4e120c001800108820034755800f1d4a212c04b90bb1d5d01160228fef00771e9c3d58f730e123e1498c400f9b92003475584411d4e003c68b80c9001635fc07680091d52120c0368003000242ec0d48eaf038e00443d2400f801a3aac0038e31191643a4646400d8882002475480071c6211142218d171d4a318c0d6803a800f000c000800d0382003c755800701b2345c0238ea500ce110472a818f03c61d3403e800f1d56001c68b80471d4a000403384411caa013404a80091d520eac0af8fbb07c5019e006800f1d5603640048ea9090a07040369051001e001c68b80471d4a003475580d900123aa424281c10006019c03e812f1d620aa41568e9d1d2e48b40c784ab0fc6078a03ec00f1bf21c140078eab01b201a60058d7f00064b8a033c00f1d5603640048ea90f8a3d62023c00f1d56002475480178006056a007c00f1d4a00340e080091d52002c6bf8003002e011c68b4017801e005c753884b00d1005e00b801100123aa40068485038201b40008c8b00ce04cc7b980d1015101a6008800b1afe003c7528045001a07040048ea900060344542870500c9019e7a4801f08ce432c8734047888e3bb200bc01100123aa40078ea5001a12140e0806d002e3ab2008c6830cee04aa007c00d0382002c6bf8003001e00446e4804726ce1cc43a68067013a) (ReplayFast.packedGroup 6 0x44ac067893102fa387c1ff9307018206540908755274d06566c08d891b0e36146c581591a86281428085611aa105f60178af31b1205940ac8d6320be350a067c5671c3e2bcc6c084171b11010e3618bad181e033c48b8235114a010c537822880871b0c0678917181e08d44528bad04123d5c19580cf120a00ac361891702fa21843bc87f7181e08d41df85d3129e22947ab8bad032a010c2088d82808704842798042832b1aac6c481210daa0f5c07d417d981e1b0c0678917046a00ac46f8905175a042c089894104ca096c12b8261191a05f468e8197032a38dc70381c903f505f679b925324b605f468a88f284cb10045378dea84af3d5c01580cf181e1b0c48b823504b60e6c12b425b8d862eb44528c1e84af2eb446f810b120a044c4a086c304b6095c646826184123424513823e84b7237c0858905022625040e981fa84af042c6ce41fba20e061c79d801b005e185445c41af905e176445c40cf80c62eb2015c6c30056184c0678ab3160a4b845eb8bad0c2a03b460a40cf80564b8430980cf0d82095c7ab83990c2606bc12d837b03f506be3608613019e14cc9c3852f098e09941bd8613019e15947ab8615035e089c36188a507320e6c5a48f15255a1b7c3748de3152218bc1e880eb12be25843f888f8835f3d5c1cc839b0c2a2d243608613019e0904a0d837b03f64e1c2978261035e45646514265898e3c949c5852e849f11c46f141ab85c61aec3bf87fd162a0c242f884b50252217a015c5e725c200ac36080cf04ae06ac2f380cf049e2bba12dc6ab20fe185436086c3152a050426581011f4106ae7ab837b04b606ac1cc81fb8d863d5c36f86c1152a1d540a084cb0a5a0e6c0fd8da88357096c7ab837b0c2a2d241ef86c10a5e4e1c12e839b04c245640d542618dbe36dc0fdc6e928621a120d5c5e70d8606ac45286e91cc22a446f1893103f617ac104425d87323d5a12dc5e7019e1b0412bd30724121baa120d2091c3e1bf2067c6c10c2a1b0c35584c9159218341db8dcb283a033c36f824102fe0dac6554241a2561aaca1740cf8d5641fca0d817e8057179c12b80cf04ae007c36185e7006208f40158bad22f629bc6b98b9d0dfa159c30a894d044e05b2067cf570d864b845d686ab04b641fc8f0941b04820f7c06786d502fe034a12dc6c3006208f42c7894d143a096661e86150d0618346f142578bce4b845d68401049e162c30a8f570bce4b845d68401049e163c4a686ab1c5e30f436a8683144e21546a4424f8d5641fc8f0941b04820f7c46780ce8483426461e40f781ee159479e42379eae0e6c1cc8de324b245647ea88d8846349648ac422d8d862292114cd730acd085e11a832f0001082669a841708223aca102c1fb1e5a102c79341fb882e104479141f98802100c018824083ef13fc929840105b235220fac93f15422f7c5758b3483e7191416c91cb123a3b6421341e7953e04b20f2d01b01d5018649a806083c7095406282b50d0907866a28dbc83b335e412582471ae90756123824f0001074619d82350dae00020e7c4bf1195071e5d78c5480b7479402d90b0838b19e415a8d1283871914058908705a619ac5dc41c195d2018c48d41bf8c8a089a004c0b3017219bc00441bb8052006411241ad9eb610e20d4cc97070906962d787e5043a35320d1c6ab17a2016c4dd419f8226067610e82fd041213743bd41998a9200f207dc05115e6047407d88ce832714ec285418d842a0a1a06ac0d512d1000e00d800283133b1c683418586822fda0c0c63f150505f6929829882f7170444b415b8d3a056a0bbc07d094905d607290ba82e707ac47f41718b12079a01bc1d9006d05be365819882db08c46ef415f8992368a0adc69709b1055e31c843482ab044c0b585f8829b19dc53b414b941225ac5178b8701ae28920a4c3531f8d019e6888b1080b318543078059124a2c440338c2c80cb0a1401e405996c61b4416c810906b6183c452806502a605245868bbf12b21adc2a6824d139e09242f188270aba13bc02c8fbd06624eaa0a4cbbb046a018c574413389da0f7a097cc970cbe2c4c4fe8995064104ae35685bb0cbe1a2208fc38f13290426549810780c6241203cc109020e01e496d844f06f6043408bc287021f0dfc8bb410d8d5a197c22791e120de478c22c8ba922f204d203cc6d125ba01e455f8349021225fc0878abd0d661b444fa837b021a209c3698539022e3bfa086c8070f1616cc35980eb06fa3d8412b8369103218840b4816b096a106c75d8ab680f327d455f8349021225fc3688a9b050e4be403c92dd1a4e0dec075932714510426368810d022a4b741be8108822b113c407806c821b1b44086410f8da2183c086cabb0206048c96e410993ea05fc0758273157629b455f81090c1e2af2084c6ad0d6e16cc32091f116c240fc54d803d151e2ada083cabb05ce040e368885081ff262c091884481fb16ec31d801f07ba4a544e6813522ee21bc06184368077087c01d40f58d8e1abc61b80f3a83a0eea078c32f17c903be02c81ee81d703ac59540ed878a08748fa87e481d7018c48f40dd843a242206dc35f199103661be87d6819b033414340d580fa3132069d3b3119d010e5b0804281a30e6c7ab40cf82fe0bba021c6af23be14e427e84f500861a8c32088d28107258c04180ad11f63492065c37d0245)) (q (ReplayFast.packedGroup 6 0x1427f812d118e30f2007cf570736184c007858f0d5641fc048800f00e638247aa811b20c22e7436188a51daa300c048800f00e638247aa811b20c22e7436188a51daa388c261869f000a13fc2c7807b045e0a344f68aa480e7003c03985df1c4501ce36180cf008a1fd403940cf8c26024400786c3000a13fc2c7807b14de252c55240918122003c05dc5e11c45024659c800f81220114007805321e501de9768f88801f1854361800509fe0244007882314fe01da007c9f9001e24c44bd88168123003c00284ff1eae1b0c35586bf102e0dec9cd83990bfa2a94a2385fb0019003e022800509fe1b0c35580910b0e284c05d80cf114a18040078be109ce239c61e40bb8122161c7ab800509fe301c50983991eae01142b982150d563d4400284ff0d864edc195837b017619cc5c78317093a236448280eb05ca405c3b9878906ca094c9ed82270bc630f449840cf9eae024400284ff0b0e301c35f86c3276e09741bd883d01ed02463559115000a13fc04884c11426130c36180cf24be08e40688c6d09f9033e04884c3098a0374a0d80ce81bb001427f83ed0d864edc55240d1800a13fc36193b7008a0fb455288a50c220dfc3fa8238819f089c82185e309f9024627b84f5008a1aac35f80fa808b0114084407781a22362022c07725c2024433a800509fe1b0c4a690e504ba184c0678d7b008a18a421983ef046a3a3c0fc8e64819f08643a9824b1b2501de30a80cf000a13fc29586ab0cea3d5c36a8ab10c1a27a4115804b00ee18344f4909318be04b47258046819f192c64e852b25c2024433a800509fe1b0c35580cf276e1afc60380dd05b203de0028aa5288e2e3a06ecdc52799033e0678611000a13fc7ab86c32736339c45283991549033e00284ff1eae1b0c35580cf0d7e4e6c1bd89c3102e0e64452866f001a2a92067cf5706561b0c40b83990bfa076445e80451216087498a40918cea4b8409040779ed23d2423740738c2608f202dc5eb1e41010e25f8b5700ee14ca002c613000900ae1ef83e5009a07f2008c8d9073e093a002c02b0d86010c002810b045a004402d8073216218a42198045046a159c0ac820880e7178c02987b5044d016e008810b0096016c2f1860d24a9016e00881bf045a042c36190b10c5210cc02282350ace03842b9846521bd0116a058073131e04444bc401180220b6407b810b0d821b0c022805b25ee42c474380af028201de080816480b7011411680f71bc61b0c314843300b6502c2a48073131d016e09486c11eae378c19586ab046a1aec67f82d502ba3f544828303099604043c087850d52037440185ad117a17c42ec83eb041101167ab86c10216033c31486c3045a093c48289150d760b8c11a832b060a1e0406e804480233d5c07b822d02161b0c03b8de3029e1d4c008824f00b50046195809100220b520a7d0b123ca2132008c62900221d4a048c9850036417a008c5010252057448282190022064446d86bb17f101de7ab807702161b0c35582c5073e037c4408091245647943148433029e05ac9058c3c829f042c8f2875311b2260400b82b1117903de7ab8399194608b408586c10d8603dc067824f0ea6016e482805b0ef225b448a40f78d863d5c360822d01ee0dec085815f1faa00b4017816504de10cc0618de307fe104473040f7845a1b047ab832b0d8603dc280814f02be03ac7ea810b0d82378c0b2875302fa05844824165899600bc00d81af2161057e3538101283a05945ab414f90b20dca07bc10b0d823d5c19580cf0ea6345413d814f120a05f4075815f05c203dc5af415f8d821aac1bc837302be159435484c71e7505f693080f78ef2016e3fb805a819f12fc7a190b080b718a48da8044800b1b0c45280430d8200ac36186ab000a033c02d80f7037e05f45ab85330202066a0bec6c10d561a9c26584bf032e3d5c86f8fd50d861b040be852f286235b4498908911b103de02d86c30d8205f40ec80df05b21854341922b1b65016e7ab83990d861b040be86ab03b206540e5805b0a5e14b435381c880b71b04361817d1592016c2f181cf21a22d5c888881f01ed073e36085db0d862b243558d4f164e2e9202dc1bf0d86089c92c805b053a44444f4918301ed072e36086c31ea22a320dfc5e1037d03de46c893101ee0ae20e4c6ab0d821b0c7ab819b09963f520cdc19b16ad06560be81d9015e06540a084cb0202066e8139258832b02bc0ec85330d4e131c25f8f3b032e066c49881950571066e12381e0832f178c8b741959ada03946ab40cf80861b0401586c3019e2bcc09083ff260e12fc69740cf819e3d5c0ca8197005e09020cbcfd51ead06567ea90d1073207620b5c01b003e05968e18140819f3d5c067839b11b1056670f86150c19033e7ab86c30056001415c8043176a1b0419586ab06f6033a07bccf9082e3402067d12b019e01dc4778e1f052211bc48940cf920a03ac80d877b0e8a23bc9838de5033605ac4a982351231001602186c100561aac00281591e9e0eac06780f7257d033e7ab86c31b12361c20c80ce82b33d5c36086c302fa36246c18411019f24c40b281591ac6350c1cf905f03b2178c92b400580861b0401586c3019e0824498817d1b1200140b281591ac6350c0e590ae82fb073c09040058d821b0c6c08d891b0e360c0b2903d1ac600148448a8c819f) (q (ReplayFast.packedGroup 6 0x1a9494a8645072a012463e804f01de0b6409b40498092020404580ef1a6633342a2414b897e192c0468233009e4aca0a4c4bf0d261b7c2c7839521623e043dd40278c8a009c71181ee804f299417582e90016009c3228e231a6633341158bea826f0bac174800b0d9e12fc3578e2305f634cc63d40278d4a192401382ed07f617945328fbb16aa002c095c2d91239009e454802682371b7c020c22b1939009e71985c48017010400582ed0c7e009c711811c8083009c31f86af00a2013c02480410b1a1a0423b4041801601041868fc68083009c027811b10d6262c028863f00920a84651835f03de039c3418cd51785009e31f8871004e18fc00586a5097e010411985350c5e007c9044027801601043529295097e08cc00f863f026e04ac02a8027051222143308436804f18fc00586a50082007c25f8233025604dc4358027010201345e181410c5e43344c5830d188505064c5938b0c1247e41888c4280ab18c46708634804f12fc0208233001621ac09b863f03020a84013805500321b3c4c584bf09da2f0c42e8533027e0c4442d91f6825718fc43841298c7e388a020c63f1c46010206dc2ed05d2058c7d587868083002c17582ed0c7e010464e803301b60eac09b86a5168e18bc4de886b025607bc5e180e7025104de36784bf0aa233647e3412b80160bac176804101b62d1c3ba8149110904a631f81290cf629ea094c6af1f3613b461d40db80160bac176863f0082327401989bd0eea1a9425f86af1f9e18dc9ea855101b60c7c0b78616822307d44df40db85d22fac17682eb193a00cc35285152676425c3678e2c8083002c35280db2832010206dc00b01b6020c088412598861ccc498411185d608aa06dc00b05d60bb41fd822a816f0bd408440278d5e0fa2005c00b0aa2009a005c00b1156171c2dd85c90c7e42c405b813d027e318464e8033009a0a843f08994816f05ec455402799963504455400b9156332c00585511a81002e01386cf1156172400585bb199618fc4c584bf0d5e24841598c9d202a014408d8965005e3f1c81c817a805f21ac0f7835f01ce00041218e28804f002c36788ab0b7618fc25f86af1242327480a80491945002e1be88ab0b7604f4176802f0036009c01684bf0d5e1b3c0058551270e22e48cd85988017006c013802f027a12fc35786cf01b60d7c05b89670bee002a081c90d1ad1036e09e82ed005a1b3c06d40e798fe257206bc10901a3405c07540c78b3e22d49b8409180ca325c36480d10106031c5b280910b3e4dc41c388b48123020c03280910c1e0e3c1c68c970bc6035c0a98a410b260a0c20f40d786fa020c03285e3050e019404180c70c2a004e1c38012818f325c6678d551fc1020e30a80d1071a183c054808306fa031a054c23b23262d6a041c3870122019406880d7010606a407386c9015204f47ea86770d5a1bac29086a901cb176c12640a98122019406880d70d92020c1be91130651020e22781a901ca038407386410d921ab44c586a70d4a0bb42f286150cee0df4a098f15061a38f497d83bd01522f2c0d889f10e66237404140d783520394073860f0c820e3427f86c90d5a262c8d080d70b760e1c4d48ccf0256197c29b8f15061a38f4000898b05fe03dc1238e0f1c763b7c6e98ee9037a17ac0a8813681ef091c6af40d7912a28041c392a881a302440d4860f0c82325c36486ad176a0ffc5a98031003e16f46e585e5044a034433b807b0c5e2da2068c0910c1e325c1ff8031003e19045da85bd0bca08940a986c90d5a372c174838f132a0e3411d84c90352262c3428ba91be24f6c45b8085061a38f41d88733126207541854065812206a43078641071e0e3464b890100ca2ed41ff912b0062007c2de846f0bca0224112406586fa0e34048838f1202019435686152152031e5d8904080cb47c4032838702190196048838d071e24043208c9701a21854048838d071e24041c38065018e325c356898b077e0f6c1eb85e30bb2138c7e188a7024a061c06e80d701ee268c49b89de81ef08bc486897481af283c4bb89fb1496465406b4065818e02441c6838f1202325c36486ad131601944ca8679266a504c37580a508de0f6c2f185d909c62fcc96f8c010a1e033e18991f680cb031c048838d071e240464b80cf07ae178c76e898b00ca25c407b8219020503de6d78f6517a101964c580650205031e30a8091071a0e3c48081a90c1e190464b86c90d5a262c06380e306421a14067864d077e0f6c1eb85e30bb23b747e18125070e3d0404f81031316052c2198974813f027c61640c7870e043406340dd932a3b72063c091071a0e3c4808641192e031c068c62508de033c4ca8098818f1ab4048838d071e240422081a9018e325c27f86c907b60f5c2ec84e31f86229c6768125030e26cc67d8a0b08fa12a43e28ffd26f61d946fa8cfd1ab5033e320838d0d921ab4312846f0f7e02641748ccd0539024630a837d111d01d603a806f1866310c44c407b8d0628d2039c009171d0116091854a802322f410d8752800b184c30a800f008a0f7c0078045000a13fc361807300f625345138d73047e00440488237044e003c361800509fe25340fb893081231b0c00284ff008a01cc03d8d73144e08fc3418aa48023001427f8f57001e253496c860d04b20044498407ba53e051a039cf570daa) (ReplayFast.packedGroup 6 0x1ec1aa830d0c2604245d985cd19ce087436b81a2817f2ecc35f81cd027a054403d834d06aa02fc0848387043a05643fd877d01a105460a491ca81930204004941b0386164c0048c9701920e3c0a840c98c8a173462c81e3132a29040428ba9053a3f9c1c38150810303245d985cd253e02040a840fb98f640b413b40c98012239c06440818102184c1ef8d7301f6050625990bb256103ee05985ab0aaa392c40b4081870e191464b9059283612cc46a859301c20a8492c82311b6d01ee3228bb30d7e173435586131eae03ec3418677102e44fc0ed8493142e12cc7e385170a1e01ec07083df02a20a840ad82bf010218340a0862e81f72ecc2e680fb015e25f41c7838b038a05447ab86130d7e1914355855117de339c6218e552766354c15040bf817e173c1c7846c81f73d5c3098bb30d5603ec32f8ec70b9e2ea440b81c5132a44fc4c58c9702be41fc2768c4281f72ecc2e6897d01f60f7c0af8c9702ba05420afcbb30b9a0f7c3098ce7188503ee5d986130d7e25f47ab86ab0aa22fbc49c8ce703de310c9da80fb030e36543998e4d12560644470415d9eae19143558c591886036c152408b8c8a1afc355800505b23b6c45481c30e3a02cc0a48afb2396022c2c990af09c22ea463d4159a26a05641e28bdc82b345c489a8c2282a300f40a88613183905460848bb312a20f1c35f814f0a72214a0a7c00522cd052e01f82f882931b5c002413fa5622ef209ec1db116504de805895c826318ac237412b8c7641bc2b686e08253168c2d2881c8227309411a8b0a82232c1c10b8ab48207302457f8217155d04061978af481ff04840f780e7020503f67ef8f0e81f3026406a40f59446173a079c65f192e333c5898eb70b9e323a06fc6d101fd032e06582730212087c36880ff01be1bb44d280f30c720e1c075901705ca1dcc894878916fa112c1b240f3821209e40bf8b7f007603aa06fc2790b9a063c173898b0dda042467882270fb621ac41380ad0a72037c0798b7f1b8616c4192810b0226479401e40f38212262c1c3817701d640345ba40df831e0df417340ad93161b4c62986871a990286357855d17f632a2039c86b022101561c082d90c8a365a01fc3470211003e0f2810880130024094805480130154001803f0d5e0d2c357800300aa00fc079800f0c7e00240db8871086e4f4c03980fd0c2d01ce357800300aa00fc07980090c7e21c40db84371dfa0154357863f0dc2012403981b710e2009c004803f0d8e000c25f843700664f4c05084bf0d5e1ba4661810101e9028616b80b120de08ac70d80e11751012600c8048807f01540db80550c7e388c02a82a7000600fc2e78e8d06cd00fe35786c7097e01541578207007e161c9cb86d9136900fe02a82690c7e1b1c3f08eb707161ba4298803f0141025619b829a801f15447ab800f00060d5202ac00300aa1544007905480ab000c25f86c700aa0ce45328bef0d5e0d6c04a405597de000c1ad805514ca1b1c25f86af012b0dec5a6808b8c8a022a02ac6c7000612fc1ae81ef012a140433a8645015a21c407c843d0e660152056c64510e24bb204ac6af097e4e5c00186c7154e039c0f7835d1b6a10f402a8e4300c62e6a045c2d91396472a03ad03b054101561ae8db503de0ce405680e71c85009e0188026809300a4a0c811a804f18fc2e4826700a9002e36f8beb0dbe4acc13b80b11d0d000e03a808b0006009c00584bf115602540248053009e068402590b10dbe04ac1af936d0a2e22ca024c4bf0d5e012436790ed011502560138dc08117191464e808b053e0a6c06f81a88117002c36784bf0d5e02061c38b4c80eb012400186168093009c4558075009216fc001800b06be0c8c6554075804e33d2024c027115616f42df84bf012a1924001800b0d9e262c35782bf027a054c2c6858f00922e94159807503e600ba03ac027115616fc25f8095000616f4357898b0d9e0afc09e81530b1a01244418ba507f6163c09f8649216209d428d89ad010207b48e5804d8d7a039c71f40498c92006405580b9193a2b5425985dd00e9000e00186490092154401384bf115602542ee8c9d083d000ea0d80490aa2009c00586cf097e1abc36f858d0b1e3f1c45583af0006172c522801d10f1000e7b78d4700063f52024c551004e002c25f92f521623f1c45589f900921c7c81c8d468093025481c8564804f0244013804d00920bb417582e9001612fc2a881491c1642c2013c04d17de009a026c04905da0bac174800b01160132013c2eb001612fc013822b2126068436f80db85d60ba40d492a905b60bea013c2e90016012417584bf004e13ec32287ba804f262c174800b009221ac5e1802705d61b7c9598c9d01b60a2c06f81310a8a0d7a098c1312396039a098ccd51c7e289c40d40db8dbe0bac174800b0d9e12fc35782fb18f637c4992408b8b1a192c9a9814b23fe00cc08e83b319310136024802705da0bac17486a5001612fc2c6864b26a6052c8ff8033023a4cec098842d01b5012635786451d261914438804905d60bb4026806f00660eac01384bf01b6022c2c781b28117191402482eb05da0134037803307560fec25f86af191a4744367898b0a660c4459e404d80160ba41758c7d0bc60bac00582e918fa08ac024c2eb05d2002c029804d18f9009e00582e905d6009c0a581490aa2)))) (q (q (ReplayFast.packedGroup 6 0xfbc73d82430496000492d8ede801b00341eb83dd0c82388c00386ad0c1e18542ec8d99019a01cc34f86a709820dec1bf845110c6084c1be823e80e7185400685d90c1e3664066895d00e62ed41ea83dd0d5a4784276807f0d920dd435480d9164501fe1ad803527361b1c02140739b9a00363208e23000e183c00687b7225a00de30a855a801b001c1bf80370cd20dec03f9333001a024402f8887015e021c03984bf0122001c334864d0c1e190435686150cee013c2f282870b7a00c404f83ff06b6310a027c04f132d01ce1bf8007006e19a4999864106f60034048805f110e02bc04384bf00fe388c35690b10aa202640ee862720b2278c1ad8c3300e6176c10390d105e61db204cc00d216215441bd809100be221c16e875a801b00dc33b837f000e00dc33493330c8222541bd80d90702021c40e807f0c1e1ab41be800d0dd2388c30a875b0c4e0e6c0a389e319d2156c696408792023e4203fc6e5006d01462ad8e4a806f0dec32080871c8a1ab41be805f0c2a014404c860f1f92100403f869f1c46434408e803680ff43441be837f0dd6265c1c08145180e1c7437084e900fd021e04c805106fa017c30a837f0c1e02a400386411c461ab435186a50d3a265c20686eb0702029460381670e3a0a1c1cc8c2d0062021c000409980a20df402f861506fe183c05486410d5a1b1c64b8b13097e20744cb809b0bc901461be805f0c2a0dfc30780a900a20e0404c8c97103a026e1ad80e48133001c028869d0dd602941c0801f06fa017c30a837f0c1e02a43208e2313da301c38e867307323e442ed89b7050e30b40188c3301360002028c37d003a006c179801f0c2a1904711860f000e234c3b68401108e051403f868511ce0144375407f8d060e741cc805706920492028c69f006f156c27c402d8212385407540078b76113c01b837b000e043c72240078cbe00dc1bd837d0c82001c71186151fc2026422786ad07ba0f5c9c681171f2600b410781452306014498e92410dce215a028c39d07321b842798056806f001c01b83d71c3900de0038fe10132113c2dd94191c8a2cdc81b804f08aa10dc086858d046609ac03f869f05be0c82003c615089e16ec06180511c8a36d44078947006e001a028c0c31fc2026432f844f0b76506435680510d8e0244589938d05760e441ed826d174d014606186150c1e113c2ba9211000e3cdc02890371b6a0d5c7d88ddc81873f84227941906f6034409a80c317520b7475e8887003a00b42bd91f3000d03462279419101e03444a38007a422113c2dd800706f603f472282031f2503f630a92111fc2001c1bd844f0c1e19043568d9901862ea475e92150af5030e2298a2724d209ba003c5750cbe18541ab844f0c1e3cdc6da80011fc24ea40038c2d1f6203f2003c615022a3ec4227860f0aea3cdc7f093a90cbe1b4447f835700023c3c78e85eb000d00de7f080992832183c32f844f0b76190435686c701222c4c9c686eb057624040c4930708da0c841ab836b1f521db496f86e1018600dc22c812482073f2486884d0815b262c376837d071a04240818091192e0e3c5bd80cb1432002401e8107015a137c10a8a411349041e376809116f6032c50c800916cd040e4c5837d0dda2dc435a8f330da5034644382dd01621b1c1bd865f199e0c848bb84ce81871ab419e40ab8ab6000c2ae408b821204e4075407b8c7e162c81f8fa70d2e403c375406b822230b2023c5e7114a044201fc219181500c601f8905065e262c0e040238b9a011c1138613131a008c03d8047266e29e45d980ab006201ac4818dae80d729e403540318046011c03d89891766022c6738bb507fe00c498480c30dae05b473240c39eae145459440ab820e2eca045c02300f6011c5d985cd0a723d5c3098683044e2124051830d06a9008e03d80471766173430980ab150227cc0458a6b1316089c4c680228117011c4c68047015627cc03d8a81066a022a055c0c3008e263404580ab226a1fec3be85cd044e01ec1a6835513ce39b41658ad68187034429c8bb30c26011c4c6808b015644d43fd877d13160bd417080a3202e1734113807b018604061658bce81a3011c4c6808b015644d43fd877d1316405c2e6822700f63d7416580c3870e2c72055c04714a1028e35f86ab038e339a045c613157201ec0238bb30b9a2ddc529821f044e0d04011c2cb1cda1b5c7ae8023179d01ee1c08bb30c26011c4c6837d114a02ac5de80c30cd2325c7ad837b0292040c068867f0422022c3fc87fb0fa61df47c7807b0cea028c551821715e901ee023837d01562ef435580d1029219fc3708c970c2622940818bb3131a0dec06186691eb6084404587f90fa63e3c09f849300f61734113800502a2388c0af81011545054675a88810b26275c277887481a3052403d83a08157001436b807b016602ac183408ba362308c8da8a5480f7184c02385cd044e0df44528149073a0932023c6bf0c8a01ec06882d911522e4402386690cd60e04045871d116e451c03a867081a301ec4e480d113ad03a672686d71875034603d82ab176625f401e83c7033e0422064cc3d017f1b5c621408193921afc040808b132a191435580b103c60aec905829c8117265448080e9018902064ca86450caa22dc48083210cea0a8430689e90c4901ee05f807b06f6022a03dc0c90102) (ReplayFast.packedGroup 6 0x24e2c480970126193437588090d3e05c45de409786fa048c0079241249a370c03c89d9161600f419984de812722cc1be837b0246003c0b48091984a295c61380eb1ec21e3a043c6c70f2246ac063942d0c0635aa041c079007a0d240758f6109be25c44d9926f13a1003e3568087001e178481f400f81061b442ae808302421b4461c80910692366c1ad80ad070e003a048c083009a022603c92870079021e3568bd5050d020e2c381530019003e4138fbd001d01fe35c876a80b335ac1b691aa801718540058387010d002e30a804d001636d410a8059067202b44138fbd01ad016604480590c2a01340058db5042a183c616807f16c22f6c96e9041256e45149478c210b6612e41e180eb01ae0b943b985ed162a304c0488b1080ff022430a860f185a0164026800b1b6a178c10a807f01064b748a285b318261ae407580d705ca1dcc37b84b7097600f40938c2080ff36d4929835700fd02265f380590016178c02686490d5a113c7f0865f0512098c4488ba9253e12cc1c88d3b010604ac603405980b2002c2f186490d5a0224144828f012641bc8f18684812719dc098408980b2002c2ed86ad1afa375433c8f9b08ba42d2034c68300d1016602c8615009a002c6da8215011202b44138fbd01ae0e1c0444059a3e2002c2f18615009a19243568059021218545a08615009a002c6da8215202e1dcc3078c2d011247c42f185db0442088c32486ad185e16cc0418c130d72024c9b584bb1841024e2c48b9326a62c8c3648c5c81131854043c04d001636d4307925306ae000419c8066810308d45394059808624d42c680d51de9002e02c8387001501d616d93fc80b30164005c615001601d468c804d23e20ce402140758016185432486ad0ab61b1c64b8c9d00ea42a40448e450d46180c023920b03c501d63248c9d192e3b7406e86791625016630a80ab00b1019608f868480b3185400580651a321b2430788c7071a013432486ad17aa043407d8d0d053e1a0c8ee880480171854307804d00b201d40058b6117b6154c36488c7029a41044c586ad187a47dc2ec8f8b061a3a8a005c08100b20e1c043800b0d9250647f0865f03164f04375400b810e01641c386c901020f7432486ad23c2002c5f584e7232d021e02c83870c92020430a8a01026a391435180ab0f7613e2040c615050e0134021407581220162035c003114e164a02cc615009a0d74324860f17820a1c30a860f00fe18540268a8880af2a2c6f8801d012601d2026c37d00b1012e64b8080808f16a4457403580623eca016c35700d5004e30a8047071a0244364802f000e19043568fb10c1e0e1c117838f0096015c02880b30026176c2f190d11f921aa41be84d1009a00b433c90330dd60ee43128034809b02cc00384b1111600d2016c0910d92004c307837d0bc608543208007070e231c4c58685005a0132009c37d0c820e3c048838d005e3ec4307804b00ae01443648013000e0e1c11780870d5a025c42a8de2812f1ab45ea40878c820144059838d01221b2400386ad0cf21a0c40e90330dd6004c2d58c71241a18941dc901880af00a40dd823b06fa4cdc6f1404b8d5a024430786c9071a1a9c160838f070e00bc7d880070c82015c02880b3010e178c7e489970096025c33c8683103a1bac31285ab266200d204bc6c90122183c35686a7005e3ec41c682c1061a0922043c641071e02440178fb1070e1a9c35286ad0c1e1b241c682c100ae014472284e300260b746f140578376378c06c933680a30e3436480c50e3a0df44c4404f94422972023c02f0122155a01ac60f006e00bc3208615118e36d42a98fb1006a12cc0f185a5071e075c19c83571bb630b49a48046806b00bc01b86150aa6183c0578013042a43440168034809b1934725809e806b25748ac814306be00d2021cdb506be03fa016c02f0c2a3ec46da8339015a209c7de8043070e00b2021c68b05ea27da009c0b1005e185430780070af60a1c11d8fb10aa636d46ee801306ad00de01786ad0d8e024426385a1282646ac33581d317d20e446b581830b7a18547b88c34805f003401b8091067218544688641009a00bc1ea8096805f01cc01b84bf0d5a0244307937f009a185433a8c97001a0ffc02188cb0c2a36d432084f10bca04640174043806e325c30783ff012201cc0218037012200341ab8db5000e0ce433a8073097e1ab4307937f009a013c3928fcb0276422c0bf802e809f015c7158fa904990136307800d006e024419c84bf192e01cc356820721a2013c7e48b9f21624f541ff855101de36d41ae804c806f021c30a867500e60034320860f141a00dc04c89c5029a1a14028904081331904307800d0cea00dc30a82870bca156c35180a71b6a13e41af81de806f003433a86410c1e283430a8db5010e0f746cc8287185a00dc04d912501321a149ce80cf2081026e3078641141a36641438c2d013246848208a5d1a2a208420882cb1a523b2c13f8e7081330a1c8208099156a293c5b98219020102661f78e60810f01cc00686410cf226247ee86eb10e216aa039c675001a001c3e780730dce3282039c007001a1f3c36286c70d921afc1ab8db5067201cc36286bf0d924e7403f40738c8228341ab8db5067201cc929807f80ce0002039cc2d00e639f47858f170bd6092c000925b1dc101ce6168a5f1736)) (q (ReplayFast.packedGroup 6 0x1abc207841508320214044c5591975021603c86ab0d5e4fac2ac8cb48107020c13c80790d5a1aac3578fb119e2320a041c6ab00f2501a03fc6ad0d561abc026888880f301fc1be807880ff01e416e8e6b110d01ee0268a6080f30054356822719e202f2039c0e303e101c635686ab0c2d01be2f388a503a10126577806f025a004c0248bc280df002c096405f806200f42e6812d078e2afc474819c809b1b44006804d228a017c02480ad104e1fcc00686d12362087496e405f80be01b6024800b00250136003800d155601b400688ff009a0b9c05688271f7a0e1c10e80d680db003496d405f801a2aaa026c049001a1b4401a80ad104e1e2c02f838d070e0134569806f121e094c03692dc80df0e3c31c8ec70cbe0e34667858b158601ec0628e5700c901b687c80ea809b017c003800d009901864ca864517da1c7202fc0ad104e1fcc00686d1251e451402f8aab1136410202fc0ad104e3ef44c5838723e2063406b404d9442032c5554035806a1b24024c00d0671010e34e8042806b00d408440438dca227a01fc37b1b6900d60248035000e1afc3628c2d0d922bf411a86c70d62002c6028a4b0b6625b43bc88b1190900d602486bf0d8a30b436486c70d62010c003800b009a00c401a8b3b175a293c60c8bf901e200fc04e82c7059a193c031918e806b0b8c25b8035141e2d14771896c806b12dc11a8035145e298c1f785b310da1ffc2f84035806249843b9877f00690136583804d1599001e0058006809b00c458b800b0b66281c03f877324c1010e024800b000e05fc1bd86bf0085012635f804917fe013435f89d4809b1afc01886c7182e04dc5a1404980921afc36281a51859012635f86c9162101166e2823c80831a9ca16941d1ed500661bd8615003205d4309804106fa22948ba839b049a1bf411340418dd2006630980190c2a0e6c1be9087047e205c33b812d2562010449e401987360014309908706fa08fc8ba88170d56194c1ef84ed1f35003e007866d1ac20e74456837f003101060518dab07fd00a62f58000801f00a4007861680530dec32f837d102e1f5c1bf91750033228c5d4400f809a001a006c00d009a0062006c019002600a41bd800d00be003c64b80258cee024a007c00f004a0064356837b0092018403c800d008200a402f86d1110e024c33c8d9f0eb5010600c800d00520dec02f804923e2003c01286ad00c201e47c8822f0c8e0efc1e983db00da0cac022860f178e024c02085d90bc619343698827105a3ef43e6880300de0b840848c6f16be0d0c6728a0280df1ab43548c01099600ca036c019001a0dec02491f1001e0094356806100f23e440364045a63600f42a3804480db1b4404489e302422b12030cc97005300640098019001e00348f88049005201841bd8dc3010501863238a3f019a163413a83d700c100a60248019001a47c486880292086211a014c37b00320094356800f06fa176c0144049800e0062020c6b70d66470450f8993050a2bb2006c0190082003c356800d0b263592022c109176605544d9400d801a0062020c37d00320a1c2ed804080534344014404180320a1c05d86d106b6003c00c828706f643440dd80250d5a2b9c014cab102063ee2013c0c10a79009600c80070d8a1b1c3588019001e370c039810906f603ac1a48e15004a08540364025807a370c36984df104a24ec4ed8cb313b900661c08019004a02442c8837d0da207ac1b1835b014100960b9856280330244007806f004a18fc1bf80190d2a1a747d386e51b5a18bc02486091792123c168801f010a319c9524019804a01bc0488b190032164404781e9011500661be8091004a18fc0378b19001e1b440138d0f00320102012c06f06fa0244007802506f60dfc58c802903d245d45c7909310f900a658c837f0052031404281b90dbe026c952402586f602441be804503d61ac40388123004a025a04dc37f16323f9c5ec8b8e80e302441bd8ad280df01c41bd837d012207a403787d7171d01be048807103d202e4037404597de0112038c0910052026c059806f84aa1bf2014c07100520064037811b0369026e16886d11a71026667880d6805727a4015409192de0df4048837b0fae05cc33288b306fe1b14007886b0eba158c7f3864505b21bf451a805481230df4091896f06f61f5c332813d06fe240404986fd0df6079c33a808280f3200421f400f80f2167c007837d0246079c03c80910b3e003c1be8123160614341bd8cf1012d0246007809110d6085403c859f06f60df40918b0315c2025e04b8108812301e4048800f06f6168c2d281ff0132167c6e186d119d604842ab808918ad02663218c590126095433591471fce01d2049c809171d02463688091012607a469c40939a461f7c03c40919a4604a403c408b8c7e46e45c7407980f21dbc1be8123001e01e41bd8109161607fc31c865f066621ac37582150d3a1f2c045407986fa048c1bd800f00f204244648b0b184e03ac28688b3066600f461285b3012227649cc84db09be1dcc60685390d8e044c0d540918c8a162c04c81791f4e2b0c1bf805515be290203cc37d06f6017c049809902d2048c00780791616295c61380eb11660ccc35b93e701221e3432688290782370c36940998b1615fc3468581099a126c21c8f97171d024e00780931081025e5858b9701d5) (q (ReplayFast.packedGroup 6 0x334c4ad8c2b182200ee2a183ef1c821b5c7284039920a03ac47b8185125100ae0758b7f1856204c52d402581d6013c01d92dc803f0b6c00dc6c915860e1200cc89d0dd60e2c12a401799ce0ffc89583b700b100460c38f3b020a007a007c00b18b1001606e86bf002e00140078a2d00ee185400880190036011401c804919ce19dc01280c71c95005e00280dd0d7e01dc64b814f15ee0154023850f0dd643540e6802b0092185436b86770062005c621402b81ba1afc002814f00ee325c02a80470a1e1bac2648049002218541aa8031007219dc0158c4280ab030c1ff4047992e037400286bf0c2a011c02a864518b2265402580f30176025202ac0dd0d7e053c03b808f0c2a1b5c01c8041844e0932008c00501ba1afc008855122cd0046002800f01ba1afc00881cd1a624352008c0dd000a006403b86bf0c2a00447ab88a515ee00e402a873309ca0104126405581ba1afc01c8077114a00c40008f57001e1854126822700822fbc27284e11d6a0ae404589f08083183492c80b901120bca01cc005038a037200cc005001e2cbc06e401186aa001606e8011000a15449cd87d700720e0440e80e70556006200bc227006201243788733002e36ba01cc0050dae1afc01880770aa2339c024861501661cfc24980551886089c27686f11b5e005c399807f0031004606e80050022325c2aa40118fae00e40088092804b02741f2401180ee037435f80ef0fae00e40128049000a1b5c02e86430c2a00c42aa809b110e004404e89e900e900962578024807300e406e80050dae02d201cc0dd000a1f5c16e88870aa9007e7cc8084801f037435f814f01ba1afc00f8ac3015e509c007881d22a9003e06e80770d7e003c065804100ae155403b80dd114a1b5c00f80af0d7e003c065804100ae339c02486150982161c2c18039014a2dac05a8a49028241f418080c1233a36da05ac0190741023e047823c815f01dc06e86bf001e032c020805719ce012400f8ac30c2a02d40578ae5253e2e3c1ef8e010cb6031e1a780bf048a348202bd41301de031a020c6bf019a06b200fc0cb003e191402b80dd0d7e2b0c0a088d51469007e02080dd0d7e01dc07280ef003d010600780dd0d7e185403b8bef0982161c57280a5272215fc020877681df030c6d840e58c8a037437e868505a6344a00fc0dd0c2a0f7c024801d803a007a04dc0bf1c95015e065800f01ba1afc05d822f2552097c04d8d130dd244ec5248645099a06b42c0858b0cf2015a04dc0050a560064515400f81ba1afc31c865f00f2003c317856d0105003e06e86bf00f2169456186a301ca26c404d8a4905b6003c073cd050009039606e86bf190e027a071c07103fd035603b820c80cf019c000408180ee185a036c00b00ee02dc1ab8db50002020410c821700d901de30980dc80a74b746da82fc8067002c62c807d24b2183403b80d500660234029846e81bf0e1c1ab824c81bb03740318048801b00346144081801a0202016c00d00590376006895c80cf003403340d1801a039a05bc00d185901b60068a06809b30bc006c06d001a013455540ad8b26020a026c0df04e602b441387f3009a21ac10a85d10d1e3ef405b404d8cea0132037c03d0c2a33c408480d10062037403783c7021223d45c2871b03820e1c07540dd8c2a0366031895681a318540cc89570c2a14e4309894d007a04246788199044e00c41e3819f01a2238c02e83de81a3255c1e38419019e034474440d78c2a3092069ca1912da2b62068c0311c3e3d3c1db8e790c2e1a0c3a38e6f061e091c72f4011844e00c40908daf00223652067ce8508223a2a00fcc3d0091007601880be8037007400d801f00f60bcc268808480d70f145774015802a01aa043c015010d011600a804480b3005402c40cd802a2002065c01519d5025600a80948187005447740c1802a034a05ec015124102ee00a8b4c8173005452240b1802a3a8a055c0151ccd029e00a903e814b005466e40a1802a18b204fc01520fd027600a93b2813700549df4097802a3b32048c0151db5023e00a8fc48117005483a4089802a081a042c0150d51020e00a86e080ff00541b1407b803a007c2e540798cbe1baa038c0151b59017600a906a8047017430a8c1b0046017602e8b750dda308202ec37d001a0174610406f843a052a02ec00500462c244a88c1b0c2201bc60e401580f601c435686af0106127400a805d196a0eac7a689e900f1017602e8070802b020c0248415002a01fc33b807100ba1abc35686db0dba186c24e808480bb1aac35785150aa5005603880150db61a1402e8cc08107022402486ad0d5e0f7c9118082811302249128cba81131abc35686db0dba186c024840f2446330433b80710926021604980692889020e1058417082232ba03cc60100f101c634a92e7002a1b6c342866500e101ee35586af17f501e603c824b048e31ca03cc01518ee090c64440158d0601e40448f690dba1ab435586af0db6185c00a8c93044e021423983df010601ec46b40838106012403c86ad0d561abc5188a3d146e28ec0d38a328113012403c86ab0d5e1a0c0458cb908320222045c68300921ab435586af081e0054113807b1901020e3568279044e020a042c6ad0d56185c0428c81011618041218c908117012403c86ab0d5e32e420885591981021602480790d56) (ReplayFast.packedGroup 6 0x6e80490d7e18540018393000201dc003800500ba38341c483df001231640188355029e155464b838b14820184306925922b20a3c1ff8c4314ea2fc2004c07701ba0014000817f068a028c35f8e0d0c2a01741ef88a50092000c1c9803106aa053c05f86830081001e06e80490c2a000403b898b000e00f47068bef19e202643bc87f701b244d40318958800f037430a8001000e1914038938f004612e41c384d31316012408488bb01d60b9400485d512ad0026084898b043a1c6a003c4d301ba01bc024400381ba000c1bd837d0009000e00186450002029c0118bef00e200f4003800b01ea00144c5800880172d6437f8b7e801300040018bef00e20124003865d007a01dc084800911fa249a004c7d10faa1fdc3be91d5164215c458d40078c2a2dea001c61500060df45bd8003070e0df4003898b0c2a026450a8a18800f000c1c3898b0c2a000403b89eb150e224c5c18b21000e1c6c31c83bf00d60e3c5ae805100d215a2003ca8717062c8466d8b88800718541138049000201dc00288a500ba0dec0bf8e0d068a27ac32f83df014600c40068add150e2d740768b828003002400780010c2a00445bd4001809200c40018005001600240008077016e185c1ab8007005e03e401a8389158608fc01b802d118e154c7d893608023003c000800300ee18540848b0b01ae0cb452b400f80060014005807d0012000403b800f002200540098b5d034a2b4200aca39034a27fa009c0770002000c0048005001601f40078011043a00c43ed82cb0eb20944578823517c5004653e8a9d14ce16144f7400f8092000c000800902120f14018821d01da175c3fd877d05ea1a3c0698a03107e2642005c10900ee0004004800f16fa296403b80090016003c06b80310fb61e541658973072d003e00580010c2a089c03b8003114a1afc004800f0cf2459c36b824c801f00c40058615000233c400586bf0dd601dc0018009001e44fc8b3400f8016000430a822700ee000c452800906aa2ff2006c8bf0dae081406782090bd6105c747400b800600141c48077001a020400580a90025003600686e9010201dc05b80090006001400585e3114a00fc5da806d17f90036001800500ee003400588a50025003600883bf00460004004800d002a013496e92eb009e087c4ce928f1cb6003a00ac077016e00240018005000218e432f807901aa32f43638016802301dc05b80090006001400080110dd61a7c3638035005e005431c80d5197a005e9d48cf1007e0d5c1138bfc802b01dc05b8001005e00340118009009a005467891b10ff61df4029810b244220c495b4015a39a4b74975804f0ff21fec10f87bd0efa014c085922118ea4ada008c67900ee000c0028011001a17f40058013807e019a008c0770006001400480010b9a229411380de801f19d495b400b8012000c521400980060dec002400380060004009807706fa0e1c0048abf0056309a004c0010026000c1c3837d13160024113800b19e207bc01c8b2d1c521b5c18a8b94801700044c58013070e16c467885d10ff61df404c4009809a0094006400380020e34364898b00ee18e432f8ec7070e01e4108809f285615b4055806901ba01240ab80c880031914041800900220df41c3838d001e01e40ed8ec70cbe002c32280770ade00040718321085e04bc33a8069180e16ac03989ed0856009c31985ad0d4a094c145846f077e012405089371276276c00a8003021100564cd899f03262662001c2e521f21e3440686b916e20c744e94001801200441c3800f00f215bc1c6898b1d8e197c005864500ee000c00a8ac310e2007c00d856b00ca41640708d7300920f7c01082152326185c92c80bd1aae00044d0898313c20f2438d400187be01244c580010dae0c5410488d9040a2534472831900b5000607b8000802b000c004801106fa0e344c5800f00f2076c32f8ec70c8a01dc60385ab0e3a07c424e9411002a02dc068835f1c9200a472040158012003c03c900700220e1c1c686451d8e076c0018c070e3a45e42d5849d06fa07c4339898b0016012400e80e902662cb4084821d17a1000e00880090c8a333c00140118012003c7638645000a024429f837b025e03ca007c6c900860012004c0090d7e0372004c015000a0e2400780910016191403b800900fa19d400b86eb0716037448080110d0a00cc00c837b009500661c588c70b563d6c00c8373051611bc526809700f602c200cc36b008e0a7c0468ada802f00540028009001e191433b803300ea0062004c015000a024400485931586003c005864500ee0e2c06e89950092005c1ef803b00aa1a1201dcac3001e0e2c4ca8389018a0244005864500ee19dc07086eb236e0a842b5836b0c1a02e2004c015000a0dec322801510e2002401d814d009201dc67380910016011400e40558062026a022c13322cd00ee0058080802b002c00a80808007000c0564015808a0e1c00a803a808f11a426a829e802b0e1c1be800b0c8a01dc001838f2836316406d804b0146164c00a924f28262314043403b9316002c01d80eb120a336c4ab403b80ee231c1be80491316002c0f7810901d60b94023805500760804606405584022cb2023ccdb01ad01161be898b001601dc0268049184e017c00488c703de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35619 : (runProg 6 (evenMask 217) (s35619,get4 s35619 0) p35619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h4 h20 h48 h64 h68 h76 h84 h90 h94 h95 h100 h112 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35619 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5213,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u100 100),Z5779,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2649 116),Z7314,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z285,Z4318,Z285,Z285⟩,⟨Z1088,(R Z5344 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6382,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2920 120),Z7527,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R (R Z5474 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2193,Z6928,Z2193,Z2193⟩,⟨Z3351,Z7741,Z3351,Z3351⟩⟩,⟨⟨Z641,(R Z4946 u90 90),Z641,Z641⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R Z5636 u48 48) u112 112),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R Z2345 u125 125),Z7099,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z5245,Z897,Z897⟩,⟨Z1893,(R (R Z5821 u48 48) u112 112),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),Z7384,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4487 u48 48) u100 100) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R Z5371 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z6538,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z7582,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4824 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1381,Z5516,Z1381,Z1381⟩,⟨Z2228,Z6972,Z2228,Z2228⟩,⟨Z3390,Z7799,Z3390,Z3390⟩⟩,⟨⟨Z682,Z4974,Z682,Z682⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5665 u48 48) u100 100) u112 112),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2440,Z7147,Z2440,Z2440⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z5269,Z969,Z969⟩,⟨Z1924,Z6062,Z1924,Z1924⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7446,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4628,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z6674,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z7618,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4859 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u20 Z1405 20),(R (R Z5570 u48 48) u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2250,Z7038,Z2250,Z2250⟩,Z3449⟩,⟨⟨(R u7 Z714 7),Z5012,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,(R (R (R Z5689 u48 48) u100 100) u112 112),Z1714,Z1714⟩,⟨(R u121 Z2544 121),Z7205,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z4108,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1051,Z5301,Z1051,Z1051⟩,⟨Z1961,Z6206,Z1961,Z1961⟩,⟨(R u120 Z2854 120),Z7494,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4743 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R Z5443 u100 100),Z1235,Z1235⟩,⟨Z2163,Z6900,Z2163,Z2163⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7691,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4894 u76 76),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z5606,Z1447,Z1447⟩,⟨Z2310,Z7068,Z2310,Z2310⟩,Z3519⟩,⟨⟨Z779,Z5042,Z779,Z779⟩,⟨(R Z1760 u100 100),(R (R Z5732 u48 48) u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2599 116),Z7273,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5223 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z5791,Z1820,Z1820⟩,⟨Z2658,Z7329,Z2658,Z2658⟩⟩,⟨⟨Z289,Z4416,Z289,Z289⟩,⟨Z1103,(R Z5350 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6406,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z7541,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,(R (R Z4794 u76 76) u90 90),Z436,Z436⟩,⟨Z1365,(R (R Z5481 u48 48) u112 112),Z1365,Z1365⟩,⟨Z2207,Z6938,Z2207,Z2207⟩,⟨Z3359,Z7747,Z3359,Z3359⟩⟩,⟨⟨Z649,Z4953,Z649,Z649⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5643,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u126 Z2382 126),Z7103,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R Z5252 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,(R (R Z5841 u48 48) u112 112),Z1899,Z1899⟩,⟨Z2758,Z7401,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4524,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1139 7),(R Z5377 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u56 56),Z6554,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7591,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z493,(R Z4832 u76 76),Z493,Z493⟩,⟨Z1391,(R Z5524 u100 100),Z1391,Z1391⟩,⟨Z2234,Z6985,Z2234,Z2234⟩,⟨Z3417,Z7818,Z3417,Z3417⟩⟩,⟨⟨Z689,Z4987,Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z5670 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2446 127),Z7174,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4024 u48 48) u76 76) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 (R u4 Z978 4) 20),Z5273,(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,⟨Z1937,Z6082,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z7452,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4652 u48 48) u112 112),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u20 Z1187 20),(R Z5419 u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2123 121),Z6886,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7623,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z545,(R Z4864 u76 76),Z545,Z545⟩,⟨(R u20 Z1409 20),(R Z5589 u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2257,Z7047,Z2257,Z2257⟩,Z3469⟩,⟨⟨(R u71 Z733 71),Z5016,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z5696 u100 100),Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z7217,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4228 u48 48) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R Z5317 u90 90),Z1058,Z1058⟩,⟨Z1968,Z6294,Z1968,Z1968⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7506,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4747 u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1274 121),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2169,Z6906,Z2169,Z2169⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7696,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z599,Z4924,Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),Z5611,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7072,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3525⟩,⟨⟨Z798,Z5052,Z798,Z798⟩,⟨(R Z1764 u100 100),Z5738,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2625,Z7293,Z2625,Z2625⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z5236,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u4 Z1827 4),(R (R Z5798 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2694 116),Z7347,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z294,Z4446,Z294,Z294⟩,⟨Z1114,(R (R Z5355 u90 90) u100 100),Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z6430,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z7552,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,(R (R Z4801 u76 76) u100 100),Z456,Z456⟩,⟨Z1370,(R (R Z5492 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2217,Z6942,Z2217,Z2217⟩,⟨Z3376,Z7754,Z3376,Z3376⟩⟩,⟨⟨Z653,(R (R Z4959 u48 48) u112 112),Z653,Z653⟩,⟨(R u95 Z1600 95),(R Z5655 u100 100),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u126 Z2394 126),Z7122,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5258,Z917,Z917⟩,⟨Z1905,Z5855,Z1905,Z1905⟩,⟨(R Z2767 u125 125),Z7413,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4548,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2072 120),Z6606,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3018,Z7596,Z3018,Z3018⟩⟩,⟨⟨(R Z514 u3 3),(R (R (R (R Z4842 u48 48) u76 76) u100 100) u112 112),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1397,(R Z5528 u100 100),Z1397,Z1397⟩,⟨Z2238,Z6995,Z2238,Z2238⟩,Z3425⟩,⟨⟨(R Z699 u94 94),(R Z4994 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5676 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z7185,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u20 Z992 20) u52 52),(R (R Z5285 u48 48) u112 112),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6130,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2838,Z7470,Z2838,Z2838⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4668 u48 48) u112 112),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1210,Z5432,Z1210,Z1210⟩,⟨Z2131,Z6890,Z2131,Z2131⟩,⟨Z3071,Z7646,Z3071,Z3071⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u20 Z1414 20),(R Z5594 u100 100),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2271,Z7055,Z2271,Z2271⟩,Z3475⟩,⟨⟨(R u71 Z742 71),(R (R Z5022 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z5712,Z1743,Z1743⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7232,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z5322 u90 90),Z1072,Z1072⟩,⟨Z1973,Z6330,Z1973,Z1973⟩,⟨(R u127 Z2866 127),Z7515,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4774 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1280 121),(R (R Z5457 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z6918,Z2177,Z2177⟩,⟨Z3318,Z7708,Z3318,Z3318⟩⟩,⟨⟨Z621,(R (R Z4930 u48 48) u112 112),Z621,Z621⟩,⟨Z1490,(R (R Z5618 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2326,Z7077,Z2326,Z2326⟩,Z3550⟩,⟨⟨(R Z808 u112 112),(R Z5198 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1776,Z5759,Z1776,Z1776⟩,⟨(R Z2637 u52 52),Z7299,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z875 20),(R (R Z5240 u48 48) u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u4 Z1836 4),Z5812,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2719,Z7359,Z2719,Z2719⟩⟩,⟨⟨Z298,(R Z4472 u100 100),Z298,Z298⟩,⟨(R Z1123 u94 94),(R (R Z5361 u90 90) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),Z6470,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z7570,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z473,(R Z4805 u76 76),Z473,Z473⟩,⟨Z1375,(R Z5509 u100 100),Z1375,Z1375⟩,⟨Z2223,Z6963,Z2223,Z2223⟩,⟨Z3384,Z7759,Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4969,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u95 Z1637 95),(R Z5659 u100 100),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7132,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u84 84),Z5263,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,Z6042,Z1920,Z1920⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7428,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4576,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5392 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6634,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7608,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4849 u76 76),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1401,(R (R Z5552 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2242,Z7012,Z2242,Z2242⟩,Z3441⟩,⟨⟨(R Z704 u94 94),(R Z4998 u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5683 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z7198,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z5293 u48 48) u112 112),Z1046,Z1046⟩,⟨Z1955,Z6182,Z1955,Z1955⟩,⟨(R (R Z2850 u56 56) u63 63),Z7479,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4735 u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1223 120),(R (R Z5436 u48 48) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6895,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),Z7673,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5601 u48 48) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2292 u76 76) u100 100),Z7061,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3509⟩,⟨⟨(R u71 Z749 71),(R (R Z5036 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,Z5723,Z1756,Z1756⟩,⟨(R u116 Z2589 116),Z7251,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3722⟩⟩,⟨⟨⟨Z267,(R (R (R Z4288 u48 48) u90 90) u112 112),Z267,Z267⟩,⟨Z1076,(R Z5335 u90 90),Z1076,Z1076⟩,⟨Z1977,Z6362,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7523,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4779 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u58 58),Z5468,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2186,Z6924,Z2186,Z2186⟩,⟨Z3326,Z7718,Z3326,Z3326⟩⟩,⟨⟨Z629,(R Z4937 u90 90),Z629,Z629⟩,⟨(R u95 Z1582 95),Z5628,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2336,Z7084,Z2336,Z2336⟩,Z3568⟩,⟨⟨(R u1 Z814 1),(R Z5204 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u3 3),(R (R Z5770 u48 48) u112 112),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u116 Z2644 116),Z7303,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z5215 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u100 100),Z5781,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2651,Z7322,Z2651,Z2651⟩⟩,⟨⟨Z286,(R (R Z4344 u48 48) u112 112),Z286,Z286⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5345 u48 48) u90 90) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6386,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7530,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4791 u76 76) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1362 u31 31),Z5475,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2194,Z6932,Z2194,Z2194⟩,⟨Z3352,Z7742,Z3352,Z3352⟩⟩,⟨⟨Z644,(R Z4947 u90 90),Z644,Z644⟩,⟨(R u95 Z1590 95),Z5638,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R Z2346 u125 125),Z7100,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z5247 u100 100),Z909,Z909⟩,⟨Z1894,Z5828,Z1894,Z1894⟩,⟨Z2748,Z7387,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4488 u48 48) u100 100) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5374 u90 90),Z1129,Z1129⟩,⟨Z2030,Z6542,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z7584,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4826 u76 76) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1384 95),(R Z5521 u100 100),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2230,Z6974,Z2230,Z2230⟩,⟨Z3412,Z7802,Z3412,Z3412⟩⟩,⟨⟨Z683,Z4980,Z683,Z683⟩,⟨Z1659,(R Z5666 u100 100),Z1659,Z1659⟩,⟨(R u127 Z2441 127),Z7153,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4016 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 (R u4 Z973 4) 20),(R (R Z5270 u48 48) u112 112),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1925,Z6070,Z1925,Z1925⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7447,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4632,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5404 u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 Z2117 121),Z6686,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7619,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4861 u48 48) u76 76) u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1406,Z5575,Z1406,Z1406⟩,⟨Z2251,Z7040,Z2251,Z2251⟩,Z3454⟩,⟨⟨(R u7 Z716 7),Z5013,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R (R (R Z5691 u48 48) u100 100) u112 112),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z7207,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z4116,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1053,Z5308,Z1053,Z1053⟩,⟨Z1963,Z6214,Z1963,Z1963⟩,⟨(R u120 Z2855 120),Z7495,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4744 u48 48) u76 76) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R Z5444 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2164,Z6901,Z2164,Z2164⟩,⟨(R u127 Z3254 127),Z7692,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4899 u76 76),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1464,Z5608,Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u61 61),Z7069,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R Z780 u48 48),Z5043,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1761 u100 100),(R (R Z5733 u48 48) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2602 116),Z7278,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z5225,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z5794,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z7333,Z2659,Z2659⟩⟩,⟨⟨Z290,Z4430,Z290,Z290⟩,⟨Z1105,(R (R Z5352 u90 90) u100 100),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6410,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z7542,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,(R (R Z4795 u76 76) u90 90),Z440,Z440⟩,⟨(R Z1366 u31 31),(R (R Z5488 u48 48) u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2210,Z6939,Z2210,Z2210⟩,⟨Z3372,Z7748,Z3372,Z3372⟩⟩,⟨⟨Z650,(R Z4954 u100 100),Z650,Z650⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5645,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u126 Z2384 126),Z7104,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5253 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1900,(R (R Z5843 u48 48) u112 112),Z1900,Z1900⟩,⟨Z2761,Z7405,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4528 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5378 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6558,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7592,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z500,(R Z4836 u76 76),Z500,Z500⟩,⟨Z1394,(R (R (R Z5525 u48 48) u100 100) u112 112),Z1394,Z1394⟩,⟨Z2235,Z6986,Z2235,Z2235⟩,⟨Z3420,Z7823,Z3420,Z3420⟩⟩,⟨⟨Z691,Z4989,Z691,Z691⟩,⟨(R u65 Z1689 65),(R Z5672 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2449 u112 112),Z7176,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4036 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 (R u4 Z982 4) 20),Z5275,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6090,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7461,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4655 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1193 20),(R (R Z5424 u48 48) u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2125 121),Z6887,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z7636,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z547,(R Z4866 u76 76),Z547,Z547⟩,⟨Z1410,(R Z5590 u100 100),Z1410,Z1410⟩,⟨Z2258,Z7049,Z2258,Z2258⟩,Z3470⟩,⟨⟨(R u71 Z736 71),Z5017,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,(R Z5698 u100 100),Z1734,Z1734⟩,⟨Z2556,Z7221,Z2556,Z2556⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4236,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,(R Z5319 u90 90),Z1064,Z1064⟩,⟨Z1969,Z6310,Z1969,Z1969⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7508,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z387,(R Z4749 u76 76),Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5448 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6909,Z2171,Z2171⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7705,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z609,(R Z4925 u100 100),Z609,Z609⟩,⟨(R u95 Z1484 95),Z5612,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2322,Z7074,Z2322,Z2322⟩,Z3528⟩,⟨⟨(R Z805 u76 76),(R Z5195 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨Z2632,Z7294,Z2632,Z2632⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5237,Z859,Z859⟩,⟨Z1829,(R (R Z5800 u48 48) u112 112),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7355,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z295,Z4452,Z295,Z295⟩,⟨Z1115,(R (R (R (R Z5356 u48 48) u90 90) u100 100) u112 112),Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z6446,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7556,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z459,(R Z4802 u76 76),Z459,Z459⟩,⟨(R u95 Z1372 95),Z5494,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2219,Z6946,Z2219,Z2219⟩,⟨Z3378,Z7755,Z3378,Z3378⟩⟩,⟨⟨Z654,Z4961,Z654,Z654⟩,⟨Z1606,(R (R (R Z5656 u48 48) u100 100) u112 112),Z1606,Z1606⟩,⟨(R Z2396 u112 112),Z7124,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z922 20),Z5259,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1911,Z5858,Z1911,Z1911⟩,⟨(R Z2769 u125 125),Z7417,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4556,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5385 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6610,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z3020 57),Z7605,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4843 u76 76) u100 100),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1398,(R Z5530 u100 100),Z1398,Z1398⟩,⟨Z2239,Z6996,Z2239,Z2239⟩,Z3427⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4995 u48 48) u100 100) u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1698 65),(R (R (R Z5680 u48 48) u100 100) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),Z7188,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5287,Z1023,Z1023⟩,⟨Z1951,Z6138,Z1951,Z1951⟩,⟨(R (R Z2846 u56 56) u63 63),Z7474,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4676,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u120 Z1212 120),Z5433,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,Z6891,Z2136,Z2136⟩,⟨(R (R Z3095 u52 52) u58 58),Z7648,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z552,(R Z4878 u76 76),Z552,Z552⟩,⟨Z1427,(R Z5596 u100 100),Z1427,Z1427⟩,⟨(R (R Z2289 u100 100) u112 112),Z7056,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3501⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5023,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1744,Z5715,Z1744,Z1744⟩,⟨(R (R Z2584 u52 52) u58 58),Z7238,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4268 u90 90) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R Z5325 u90 90),Z1073,Z1073⟩,⟨Z1974,Z6350,Z1974,Z1974⟩,⟨(R u127 Z2868 127),Z7516,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4775 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1282 u90 90),Z5458,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,Z6919,Z2180,Z2180⟩,⟨Z3319,Z7712,Z3319,Z3319⟩⟩,⟨⟨Z624,Z4931,Z624,Z624⟩,⟨(R (R Z1498 u94 94) u125 125),Z5623,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2330,Z7078,Z2330,Z2330⟩,Z3563⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5200 u90 90),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R Z1787 u3 3),(R (R Z5761 u48 48) u112 112),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u116 Z2640 116),Z7300,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z877 20),Z5241,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1871,(R (R Z5817 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2735,Z7371,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),(R Z4480 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5366 u48 48) u90 90) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z6474,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z7572,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,(R (R (R Z4806 u48 48) u76 76) u112 112),Z484,Z484⟩,⟨Z1377,Z5510,Z1377,Z1377⟩,⟨Z2224,Z6965,Z2224,Z2224⟩,⟨Z3385,Z7763,Z3385,Z3385⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4970,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u95 Z1638 95),(R Z5661 u100 100),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7133,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3976 u76 76),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u84 84),Z5264,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1921,Z6046,Z1921,Z1921⟩,⟨(R u126 Z2803 126),Z7434,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4592,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u57 Z2095 57),Z6638,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z7612,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z532,(R (R (R Z4852 u48 48) u76 76) u112 112),Z532,Z532⟩,⟨(R u20 Z1402 20),Z5557,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2244,Z7022,Z2244,Z2244⟩,Z3443⟩,⟨⟨Z705,(R Z5000 u100 100),Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5685 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),Z7202,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4092,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R (R Z5294 u48 48) u112 112),Z1047,Z1047⟩,⟨Z1957,Z6190,Z1957,Z1957⟩,⟨(R Z2851 u63 63),Z7490,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4736 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),Z5437,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6896,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7674,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4885 u48 48) u76 76) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5602,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7062,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3512⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5037 u48 48) u112 112),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1757,(R (R Z5725 u48 48) u112 112),Z1757,Z1757⟩,⟨(R u116 Z2590 116),Z7253,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3725⟩⟩,⟨⟨⟨Z268,(R Z4292 u90 90),Z268,Z268⟩,⟨Z1077,(R (R Z5340 u90 90) u100 100),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6370,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2914 120),Z7524,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4782 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5469,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2187,Z6925,Z2187,Z2187⟩,⟨Z3328,Z7719,Z3328,Z3328⟩⟩,⟨⟨Z631,(R (R Z4940 u90 90) u100 100),Z631,Z631⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5632 u48 48) u112 112),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2339,Z7091,Z2339,Z2339⟩,Z3569⟩,⟨⟨(R u1 Z817 1),(R Z5206 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R (R Z5772 u48 48) u112 112),Z1805,Z1805⟩,⟨(R u116 Z2645 116),Z7307,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5216,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5784,Z1817,Z1817⟩,⟨Z2652,Z7326,Z2652,Z2652⟩⟩,⟨⟨Z287,(R (R Z4396 u48 48) u112 112),Z287,Z287⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5346 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6390,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7539,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4792 u48 48) u76 76) u90 90) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u31 31),Z5476,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2196,Z6934,Z2196,Z2196⟩,⟨Z3353,Z7743,Z3353,Z3353⟩⟩,⟨⟨Z646,(R Z4948 u90 90),Z646,Z646⟩,⟨(R u95 Z1591 95),Z5639,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R Z2347 u125 125),Z7101,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5248 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1895,(R (R Z5838 u48 48) u112 112),Z1895,Z1895⟩,⟨Z2755,Z7398,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z315 7),(R Z4500 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5375 u48 48) u90 90) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2031,Z6546,Z2031,Z2031⟩,⟨(R u121 Z2962 121),Z7589,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4830 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u95 Z1385 95),(R Z5522 u100 100),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2232,Z6976,Z2232,Z2232⟩,⟨Z3413,Z7808,Z3413,Z3413⟩⟩,⟨⟨Z685,(R (R Z4984 u48 48) u112 112),Z685,Z685⟩,⟨(R u1 Z1663 1),(R Z5667 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2443 127),Z7158,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4020 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z975 20),Z5271,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1928,Z6074,Z1928,Z1928⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7448,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4636,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R Z5406 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6884,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7620,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4862 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1407,Z5582,Z1407,Z1407⟩,⟨Z2252,Z7042,Z2252,Z2252⟩,Z3456⟩,⟨⟨(R u7 Z720 7),(R (R Z5014 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z5693 u100 100),Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z7211,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4220,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1054,(R (R Z5315 u90 90) u100 100),Z1054,Z1054⟩,⟨Z1965,Z6238,Z1965,Z1965⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7497,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4745 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R Z5445 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,Z6903,Z2166,Z2166⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7693,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4921 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5609,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7070,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R Z783 u48 48),Z5045,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1762 u100 100),(R (R Z5734 u48 48) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2611,Z7280,Z2611,Z2611⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z5228 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,(R (R Z5796 u48 48) u112 112),Z1823,Z1823⟩,⟨Z2665,Z7337,Z2665,Z2665⟩⟩,⟨⟨Z292,Z4434,Z292,Z292⟩,⟨Z1106,(R (R Z5353 u90 90) u100 100),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z6418,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7547,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z452,(R (R Z4797 u76 76) u90 90),Z452,Z452⟩,⟨(R u95 Z1368 95),(R (R Z5489 u48 48) u112 112),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2212,Z6940,Z2212,Z2212⟩,⟨Z3373,Z7749,Z3373,Z3373⟩⟩,⟨⟨Z651,Z4955,Z651,Z651⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5653 u100 100),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u126 Z2391 126),Z7107,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),(R Z5254 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1902,(R (R Z5845 u48 48) u112 112),Z1902,Z1902⟩,⟨Z2764,Z7407,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z319 71),Z4536,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5380 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6566,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7593,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z503,(R (R Z4838 u76 76) u100 100),Z503,Z503⟩,⟨Z1395,(R Z5526 u100 100),Z1395,Z1395⟩,⟨Z2236,Z6988,Z2236,Z2236⟩,⟨Z3422,Z7829,Z3422,Z3422⟩⟩,⟨⟨Z693,(R Z4992 u100 100),Z693,Z693⟩,⟨(R u65 Z1692 65),(R (R (R Z5673 u48 48) u100 100) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z7178,Z2507,Z2507⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 (R u4 Z984 4) 20),(R (R Z5278 u48 48) u112 112),(R u20 (R u4 Z984 4) 20),(R u20 (R u4 Z984 4) 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6098,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2825,Z7463,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4660 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1194 20),Z5429,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u121 Z2126 121),Z6888,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7637,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4869 u48 48) u76 76) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u20 Z1411 20),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2262,Z7053,Z2262,Z2262⟩,Z3471⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5019,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1735,(R Z5703 u100 100),Z1735,Z1735⟩,⟨Z2560,Z7223,Z2560,Z2560⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R (R (R Z5320 u48 48) u90 90) u112 112),Z1067,Z1067⟩,⟨Z1971,Z6318,Z1971,Z1971⟩,⟨(R u127 Z2862 127),Z7512,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4768 u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5449 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,Z6912,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7706,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨(R u95 Z1485 95),Z5613,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2323,Z7075,Z2323,Z2323⟩,Z3531⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5196 u90 90) u100 100),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1766,Z5748,Z1766,Z1766⟩,⟨(R Z2634 u52 52),Z7295,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3830,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z864,Z5238,Z864,Z864⟩,⟨(R u4 Z1831 4),Z5802,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7356,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z296,Z4454,Z296,Z296⟩,⟨Z1118,(R (R Z5357 u90 90) u100 100),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z6454,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z7557,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z461,(R Z4803 u76 76),Z461,Z461⟩,⟨(R u95 Z1373 95),Z5497,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2220,Z6955,Z2220,Z2220⟩,⟨Z3380,Z7756,Z3380,Z3380⟩⟩,⟨⟨Z657,Z4962,Z657,Z657⟩,⟨Z1623,(R Z5657 u100 100),Z1623,Z1623⟩,⟨Z2401,Z7130,Z2401,Z2401⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u20 Z926 20),(R (R Z5261 u48 48) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1914,Z6030,Z1914,Z1914⟩,⟨(R Z2770 u125 125),Z7418,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4564 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5388 u90 90),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7606,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z4845 u76 76) u100 100),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u20 Z1399 20),Z5540,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2240,Z6997,Z2240,Z2240⟩,Z3428⟩,⟨⟨(R Z702 u94 94),(R Z4996 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5681 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z7192,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3670⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4080,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1028,Z5288,Z1028,Z1028⟩,⟨Z1952,Z6150,Z1952,Z1952⟩,⟨(R Z2848 u56 56),Z7476,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4716,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u120 Z1217 120),Z5434,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2140,Z6893,Z2140,Z2140⟩,⟨(R u116 Z3106 116),Z7649,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z553,(R Z4881 u76 76),Z553,Z553⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5598,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7058,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3503⟩,⟨⟨(R u71 Z746 71),Z5027,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R (R Z5718 u48 48) u112 112),Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z7242,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R (R Z5328 u90 90) u100 100),Z1074,Z1074⟩,⟨Z1975,Z6354,Z1975,Z1975⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7517,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5465,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2183,Z6920,Z2183,Z2183⟩,⟨Z3321,Z7713,Z3321,Z3321⟩⟩,⟨⟨Z625,Z4933,Z625,Z625⟩,⟨(R u95 Z1580 95),(R (R Z5625 u48 48) u112 112),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2332,Z7082,Z2332,Z2332⟩,Z3564⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5201 u48 48) u90 90) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1788 u3 3),(R (R Z5768 u48 48) u112 112),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2642 116),Z7301,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z879 20),Z5242,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1873,(R (R Z5818 u48 48) u112 112),Z1873,Z1873⟩,⟨(R (R Z2740 u54 54) u61 61),Z7377,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4484 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),(R Z5368 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z6478,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z7578,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4814 u76 76) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1378 95),Z5513,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2225,Z6967,Z2225,Z2225⟩,⟨Z3386,Z7765,Z3386,Z3386⟩⟩,⟨⟨Z679,(R (R Z4972 u48 48) u112 112),Z679,Z679⟩,⟨(R u95 Z1640 95),(R Z5663 u100 100),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2438,Z7145,Z2438,Z2438⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3988 u76 76) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z967 u84 84),Z5266,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,Z6050,Z1922,Z1922⟩,⟨(R u126 Z2806 126),Z7438,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4596 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6650,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z7613,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,(R Z4854 u76 76),Z535,Z535⟩,⟨(R u20 Z1403 20),(R (R Z5566 u48 48) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2245,Z7026,Z2245,Z2245⟩,Z3445⟩,⟨⟨(R u7 Z707 7),Z5008,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R (R (R Z5687 u48 48) u100 100) u112 112),Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z7203,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u20 (R u4 Z153 4) 20),(R (R Z4096 u48 48) u112 112),(R u20 (R u4 Z153 4) 20),(R u20 (R u4 Z153 4) 20)⟩,⟨Z1049,(R (R Z5296 u48 48) u112 112),Z1049,Z1049⟩,⟨Z1959,Z6194,Z1959,Z1959⟩,⟨(R u120 Z2852 120),Z7491,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4738 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1228 120),Z5438,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6897,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z7689,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z559,(R (R (R Z4887 u48 48) u76 76) u112 112),Z559,Z559⟩,⟨(R (R Z1445 u76 76) u84 84),Z5603,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7063,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3515⟩,⟨⟨Z758,(R (R Z5038 u48 48) u112 112),Z758,Z758⟩,⟨Z1758,Z5727,Z1758,Z1758⟩,⟨Z2596,Z7265,Z2596,Z2596⟩,Z3729⟩⟩,⟨⟨⟨Z269,(R Z4300 u90 90),Z269,Z269⟩,⟨Z1079,(R Z5341 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6374,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7525,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4784 u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5471,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2188,Z6926,Z2188,Z2188⟩,⟨Z3339,Z7720,Z3339,Z3339⟩⟩,⟨⟨Z632,(R Z4942 u90 90),Z632,Z632⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5633 u48 48) u112 112),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R Z2342 u125 125),Z7096,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3570⟩,⟨⟨(R u1 Z823 1),Z5209,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u100 100),Z5775,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2646 116),Z7308,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z5220,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R (R Z5789 u48 48) u112 112),Z1819,Z1819⟩,⟨Z2655,Z7328,Z2655,Z2655⟩⟩,⟨⟨Z288,Z4408,Z288,Z288⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5347 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6398,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z7540,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4793 u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u31 31),Z5479,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2198,Z6936,Z2198,Z2198⟩,⟨Z3355,Z7744,Z3355,Z3355⟩⟩,⟨⟨Z647,(R Z4950 u90 90),Z647,Z647⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5641,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u126 Z2380 126),Z7102,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5251 u48 48) u100 100) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1897,(R (R Z5839 u48 48) u112 112),Z1897,Z1897⟩,⟨Z2757,Z7400,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z316 7),Z4520,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5376 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u48 48),Z6550,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2963 121),Z7590,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4831 u48 48) u76 76) u112 112),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u95 Z1386 95),(R Z5523 u100 100),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2233,Z6978,Z2233,Z2233⟩,⟨Z3415,Z7814,Z3415,Z3415⟩⟩,⟨⟨Z687,Z4985,Z687,Z687⟩,⟨(R u1 Z1666 1),(R Z5668 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2444 127),Z7173,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4022 u48 48) u76 76) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 (R u4 Z976 4) 20),Z5272,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1931,Z6078,Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z7449,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,Z4644,Z334,Z334⟩,⟨(R u20 Z1183 20),(R Z5408 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2121 121),Z6885,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7622,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4863 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u20 Z1408 20),(R Z5588 u100 100),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2256,Z7043,Z2256,Z2256⟩,Z3458⟩,⟨⟨(R u7 Z723 7),Z5015,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,(R Z5694 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2550 121),Z7216,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4224,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R Z5316 u90 90),Z1056,Z1056⟩,⟨Z1966,Z6254,Z1966,Z1966⟩,⟨(R u120 Z2858 120),Z7502,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4746 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z5446 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,Z6905,Z2167,Z2167⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7694,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨(R u4 Z566 4),Z4922,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5610 u48 48) u112 112),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7071,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z787,Z5047,Z787,Z787⟩,⟨Z1763,(R (R Z5736 u48 48) u112 112),Z1763,Z1763⟩,⟨Z2613,Z7282,Z2613,Z2613⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5233,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),(R (R Z5797 u48 48) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7343,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z293,(R (R Z4444 u48 48) u112 112),Z293,Z293⟩,⟨Z1108,(R (R Z5354 u90 90) u100 100),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6426,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z7548,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,(R Z4800 u76 76),Z453,Z453⟩,⟨Z1369,(R (R Z5490 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2216,Z6941,Z2216,Z2216⟩,⟨Z3375,Z7750,Z3375,Z3375⟩⟩,⟨⟨Z652,Z4956,Z652,Z652⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5654 u100 100),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u126 Z2393 126),Z7112,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5256 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1903,(R (R Z5848 u48 48) u112 112),Z1903,Z1903⟩,⟨(R Z2766 u125 125),Z7412,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4540,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5382 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2059 120),Z6602,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7594,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z506,(R (R Z4839 u76 76) u100 100),Z506,Z506⟩,⟨(R u20 Z1396 20),(R Z5527 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2237,Z6993,Z2237,Z2237⟩,⟨Z3424,Z7836,Z3424,Z3424⟩⟩,⟨⟨Z696,(R Z4993 u100 100),Z696,Z696⟩,⟨(R u65 Z1694 65),(R Z5674 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z7182,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4060 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 (R u4 Z987 4) 20),Z5283,(R u20 (R u4 Z987 4) 20),(R u20 (R u4 Z987 4) 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6114,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2837,Z7469,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4666 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1206 u56 56),(R Z5431 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2128 121),Z6889,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z7639,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z550,(R Z4870 u76 76),Z550,Z550⟩,⟨(R u20 Z1412 20),(R Z5593 u100 100),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2264 u48 48),Z7054,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3472⟩,⟨⟨(R u71 Z740 71),Z5021,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1738,(R (R Z5710 u48 48) u112 112),Z1738,Z1738⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7227,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z5321 u90 90),Z1070,Z1070⟩,⟨Z1972,Z6326,Z1972,Z1972⟩,⟨(R u127 Z2865 127),Z7514,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4772 u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5450 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,Z6914,Z2175,Z2175⟩,⟨Z3317,Z7707,Z3317,Z3317⟩⟩,⟨⟨Z620,Z4927,Z620,Z620⟩,⟨(R u95 Z1487 95),Z5615,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2325,Z7076,Z2325,Z2325⟩,Z3534⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5197 u90 90),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1773,(R (R Z5754 u48 48) u112 112),Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z7297,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z866 20),Z5239,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u4 Z1833 4),Z5805,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7357,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z297,Z4462,Z297,Z297⟩,⟨Z1121,(R (R Z5358 u90 90) u100 100),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z6462,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z7568,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,(R Z4804 u76 76),Z462,Z462⟩,⟨(R u95 Z1374 95),Z5504,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2222,Z6961,Z2222,Z2222⟩,⟨Z3382,Z7758,Z3382,Z3382⟩⟩,⟨⟨Z663,Z4964,Z663,Z663⟩,⟨(R (R Z1627 u30 30) u31 31),(R Z5658 u100 100),(R (R Z1627 u30 30) u31 31),(R (R Z1627 u30 30) u31 31)⟩,⟨(R Z2423 u48 48),Z7131,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z943 u3 3),Z5262,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1919,Z6038,Z1919,Z1919⟩,⟨(R Z2771 u125 125),Z7419,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4572,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6626,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z7607,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4847 u76 76) u100 100),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1400,(R (R Z5544 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2241,Z6998,Z2241,Z2241⟩,Z3430⟩,⟨⟨(R Z703 u94 94),(R Z4997 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5682 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),Z7196,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4084,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z5292 u48 48) u112 112),Z1032,Z1032⟩,⟨Z1954,Z6154,Z1954,Z1954⟩,⟨(R (R Z2849 u56 56) u63 63),Z7478,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4734 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5435,Z1222,Z1222⟩,⟨Z2151,Z6894,Z2151,Z2151⟩,⟨(R u116 Z3117 116),Z7661,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5600,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7060,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3505⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5029 u48 48) u112 112),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1755,Z5720,Z1755,Z1755⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7244,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3716⟩⟩,⟨⟨⟨Z247,(R Z4280 u90 90),Z247,Z247⟩,⟨Z1075,(R (R (R Z5333 u48 48) u90 90) u112 112),Z1075,Z1075⟩,⟨Z1976,Z6358,Z1976,Z1976⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7518,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4778 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5466 u48 48) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2185,Z6922,Z2185,Z2185⟩,⟨Z3323,Z7714,Z3323,Z3323⟩⟩,⟨⟨Z626,Z4935,Z626,Z626⟩,⟨(R u95 Z1581 95),Z5627,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2334,Z7083,Z2334,Z2334⟩,Z3566⟩,⟨⟨Z811,(R Z5203 u90 90),Z811,Z811⟩,⟨(R Z1790 u3 3),(R (R Z5769 u48 48) u112 112),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u116 Z2643 116),Z7302,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z5243,Z882,Z882⟩,⟨Z1879,(R (R Z5819 u48 48) u112 112),Z1879,Z1879⟩,⟨(R (R Z2741 u54 54) u61 61),Z7383,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R Z5369 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),Z6510,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z7581,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4819 u48 48) u76 76) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1379 95),(R (R Z5514 u48 48) u112 112),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2226,Z6968,Z2226,Z2226⟩,⟨Z3388,Z7798,Z3388,Z3388⟩⟩,⟨⟨Z680,Z4973,Z680,Z680⟩,⟨Z1649,(R Z5664 u100 100),Z1649,Z1649⟩,⟨(R u127 Z2439 127),Z7146,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3996 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),Z5268,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1923,Z6054,Z1923,Z1923⟩,⟨(R u126 Z2807 126),Z7445,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4624 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2112 121),Z6654,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7614,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z538,(R Z4857 u76 76),Z538,Z538⟩,⟨Z1404,(R (R Z5568 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2246,Z7037,Z2246,Z2246⟩,Z3446⟩,⟨⟨(R u7 Z710 7),Z5010,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R (R (R Z5688 u48 48) u100 100) u112 112),Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z7204,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3679⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z4100,(R u20 (R u4 Z158 4) 20),(R u20 (R u4 Z158 4) 20)⟩,⟨Z1050,Z5298,Z1050,Z1050⟩,⟨Z1960,Z6202,Z1960,Z1960⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7493,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4742 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),Z5441,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6898,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7690,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4889 u76 76),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5604,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,Z7064,Z2295,Z2295⟩,Z3517⟩,⟨⟨Z770,(R (R Z5040 u48 48) u112 112),Z770,Z770⟩,⟨(R Z1759 u100 100),Z5730,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2598 116),Z7267,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3733⟩⟩,⟨⟨⟨Z270,(R Z4306 u90 90),Z270,Z270⟩,⟨Z1082,(R Z5342 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6378,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7526,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4786 u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z5473,Z1341,Z1341⟩,⟨Z2189,Z6927,Z2189,Z2189⟩,⟨Z3341,Z7722,Z3341,Z3341⟩⟩,⟨⟨Z635,(R (R (R Z4945 u48 48) u90 90) u112 112),Z635,Z635⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5634 u48 48) u112 112),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R Z2344 u125 125),Z7097,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3572⟩,⟨⟨(R u1 Z830 1),Z5211,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1814 u100 100),Z5777,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2647 116),Z7309,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35619 ok35619)
