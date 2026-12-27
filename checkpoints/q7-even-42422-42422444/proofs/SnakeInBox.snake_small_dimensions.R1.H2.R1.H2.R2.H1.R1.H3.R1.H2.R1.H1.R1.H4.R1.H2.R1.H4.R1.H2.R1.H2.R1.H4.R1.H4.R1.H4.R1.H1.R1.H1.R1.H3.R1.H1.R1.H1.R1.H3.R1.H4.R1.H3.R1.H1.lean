import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s17855 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119860458258484) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 7969930263337716285448) (lf 97318390243469) (lf 97318390243469)) (lf 1576312652513853470) (lf 918820094950866972)) (node (node (lf 81000834017446539126980612) (lf 1026943867054456896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 17114325167) (lf 7969885235038023893014) (lf 17114325167) (lf 17114325167)) (lf 1648378493358686254) (lf 9328820288)) (node (node (lf 46732801122309) (lf 1080989262411497556) (lf 46732801122309) (lf 46732801122309)) (node (lf 972888033719779464) (lf 114362497499206) (lf 972888033719779464) (lf 972888033719779464)) (lf 3178765) (lf 123154362990688)) (node (node (lf 8191210140627843104918) (lf 1310752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 123709085573325) (lf 3293515) (lf 1080949680529866780))) (node (node (node (lf 1597587) (lf 131948912230452) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 6493974566855176880140) (lf 16040468655) (lf 16040468655)) (lf 1585320401457315920) (lf 94567060209708)) (node (node (lf 385055) (lf 1008916274136924232) (lf 385055) (lf 385055)) (node (lf 1613893) (lf 108861986488346) (lf 1613893) (lf 1613893)) (lf 202317723713584) (lf 119860189790219)) (node (node (lf 1777801) (lf 131949449314390) (lf 1777801) (lf 1777801)) (lf 1495237412451287052) (lf 3195163) (lf 7527046286976412385308)) (node (node (lf 2617548835) (lf 5903588682303826657288) (lf 2617548835) (lf 2617548835)) (lf 8855378520966094717072) (lf 3244383) (lf 94566053576748))) (node (node (node (lf 13221601413) (lf 139653278367796) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 122055186694156) (lf 16174686381) (lf 16174686381)) (lf 1876195) (lf 109960223064116)) (node (node (lf 1695919) (lf 119860458324044) (lf 1695919) (lf 1695919)) (node (lf 1026930679425286276) (lf 7674737338654227218470) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 17114783975) (lf 9328836692)) (node (node (lf 18143888236565) (lf 139653010096224) (lf 18143888236565) (lf 18143888236565)) (lf 6376005711) (lf 3195179) (lf 139648446136348)) (node (node (lf 15369281669) (lf 7305586267904576503816) (lf 15369281669) (lf 15369281669)) (lf 1540282755513507910) (lf 3441009) (lf 1008900880974135340))) (node (node (node (lf 1188989884648439812) (lf 119860458258496) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12684976283) (lf 107762072190996) (lf 12684976283) (lf 12684976283)) (lf 61029808136231) (lf 125351036878859)) (node (node (lf 14026940553) (lf 1080976068808933452) (lf 14026940553) (lf 14026940553)) (node (lf 1646665) (lf 107764890763326) (lf 1646665) (lf 1646665)) (lf 3162371) (lf 123154631229526)) (node (node (lf 2214846491) (lf 118756651761676) (lf 2214846491) (lf 2214846491)) (lf 16040714439) (lf 3522871) (lf 1008892084881096732)) (node (node (lf 1342097980609806346) (lf 91268592222216) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 122610245001371) (lf 85770966892555) (lf 131948911968308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112158239719476) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580123788) (lf 118756383326216) (lf 846773498580123788) (lf 846773498580123788)) (lf 140202833862875) (lf 85770967367708)) (node (node (lf 112711552868493) (lf 131949449314368) (lf 112711552868493) (lf 112711552868493)) (node (lf 175926223028272) (lf 122055857782806) (lf 175926223028272) (lf 175926223028272)) (lf 16175194287) (lf 123154362794048)) (node (node (lf 47832447049751) (lf 131949449314388) (lf 47832447049751) (lf 47832447049751)) (node (lf 12175202411205714526218) (lf 130855172161606) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3211535) (lf 1080989262411497483)) (node (node (lf 53330676293649) (lf 114361021104176) (lf 53330676293649) (lf 53330676293649)) (lf 132506252353743) (lf 3178833) (lf 94563637559340))) (node (node (node (lf 1409359877) (lf 125358956118068) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 7969714092754625363980) (lf 12819226791) (lf 12819226791)) (lf 123710025212113) (lf 94563637493767)) (node (node (lf 1187975) (lf 139651399204936) (lf 1187975) (lf 1187975)) (node (lf 46734412161093) (lf 96767761055776) (lf 46734412161093) (lf 46734412161093)) (lf 16175186128) (lf 109960223457352)) (node (node (lf 10404098780955983101962) (lf 123159933026400) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 112713566560397) (lf 3473693) (lf 8855211860285916020764)) (node (node (lf 11476983971) (lf 7231754255613330292744) (lf 11476983971) (lf 11476983971)) (lf 14698569923) (lf 3440993) (lf 918828887621337132))) (node (node (node (lf 1105927) (lf 17046634548) (lf 1105927) (lf 1105927)) (node (lf 1466515) (lf 7305604288900155785236) (lf 1466515) (lf 1466515)) (lf 1859779) (lf 9060384820)) (node (node (lf 2214731789) (lf 112158239785036) (lf 2214731789) (lf 2214731789)) (node (lf 56629748359235) (lf 114360350015526) (lf 56629748359235) (lf 56629748359235)) (lf 25233924184) (lf 123151745449995)) (node (node (lf 1279039888305635348) (lf 139653412749414) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 7449731147) (lf 3457325) (lf 119857236934684)) (node (node (lf 30239724199971) (lf 7453178234893030866952) (lf 30239724199971) (lf 30239724199971)) (lf 48934106603593) (lf 3252619) (lf 1080983768879988780))) (node (node (node (lf 106507) (lf 123151745450048) (lf 106507) (lf 106507)) (node (lf 104466222563498) (lf 111060607123476) (lf 104466222563498) (lf 104466222563498)) (lf 1108016365720617126) (lf 8053489675)) (node (node (lf 1543675923) (lf 131948912230484) (lf 1543675923) (lf 1543675923)) (node (lf 48933703852103) (lf 7674737355146901635140) (lf 48933703852103) (lf 48933703852103)) (lf 3293443) (lf 9060679766)) (node (node (lf 2080595991) (lf 1212436) (lf 2080595991) (lf 2080595991)) (lf 53331750412361) (lf 3440961) (lf 1008892084881113116)) (node (node (lf 1433771) (lf 96766150443016) (lf 1433771) (lf 1433771)) (lf 999920078253801626) (lf 14630838283) (lf 123151745286196)))) (node (node (node (node (lf 1335429) (lf 123151745450036) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 7305577262904345001996) (lf 4228259887) (lf 4228259887)) (lf 140202699612319) (lf 1026906486007955484)) (node (node (lf 112711552966797) (lf 918844283200045128) (lf 112711552966797) (lf 112711552966797)) (node (lf 5033746499) (lf 87971265249306) (lf 5033746499) (lf 5033746499)) (lf 17114718439) (lf 131950455947328)) (node (node (lf 10671546515) (lf 14630715478) (lf 10671546515) (lf 10671546515)) (node (lf 14698520779) (lf 130855843250256) (lf 14698520779) (lf 14698520779)) (lf 3326223) (lf 1080990363466727526)) (node (node (lf 10805829789) (lf 118760544075846) (lf 10805829789) (lf 10805829789)) (lf 123709085556881) (lf 3473749) (lf 94566053478444))) (node (node (node (lf 2483200005) (lf 1026943867054456884) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446959) (lf 7305676342096147333132) (lf 62126769446959) (lf 62126769446959)) (lf 123709890896033) (lf 1008900883591462956)) (node (node (lf 1302667) (lf 1080983770759037000) (lf 1302667) (lf 1302667)) (node (lf 55530505150469) (lf 108862389141536) (lf 55530505150469) (lf 55530505150469)) (lf 16174940336) (lf 112159514853452)) (node (node (lf 120407194837147) (lf 139653279334500) (lf 120407194837147) (lf 120407194837147)) (lf 121509793800333) (lf 3244321) (lf 85766202359836)) (node (node (lf 55528894275619) (lf 5682263782215928414216) (lf 55528894275619) (lf 55528894275619)) (lf 186922882998292) (lf 3391845) (lf 1144026467081486380))) (node (node (node (lf 581639) (lf 123151745450038) (lf 581639) (lf 581639)) (node (lf 169328347742228) (lf 7305631310497920057364) (lf 169328347742228) (lf 169328347742228)) (lf 23891583012) (lf 14630158343)) (node (node (lf 3288473609) (lf 112158239801420) (lf 3288473609) (lf 3288473609)) (node (lf 98530627489893313900199942) (lf 108863060230186) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140204310388959) (lf 131948912214027)) (node (node (lf 103914386186381) (lf 108860778528776) (lf 103914386186381) (lf 103914386186381)) (lf 14027448523) (lf 3244337) (lf 1144024266984456220)) (node (node (lf 15503581351) (lf 7674566185375712411656) (lf 15503581351) (lf 15503581351)) (lf 66526426882121) (lf 3449251) (lf 1144037462197927980))) (node (node (node (lf 1155211) (lf 17046339648) (lf 1155211) (lf 1155211)) (node (lf 104465551409306) (lf 122055723565076) (lf 104465551409306) (lf 104465551409306)) (lf 15973761194) (lf 9060384822)) (node (node (lf 12013756563) (lf 125358956118100) (lf 12013756563) (lf 12013756563)) (node (lf 44535120437257) (lf 114362363281476) (lf 44535120437257) (lf 44535120437257)) (lf 3482023) (lf 125358956118027)) (node (node (lf 10805829787) (lf 1228822) (lf 10805829787) (lf 10805829787)) (lf 53331750395921) (lf 3547567) (lf 1080983767806246940)) (node (node (lf 26941055082509) (lf 7674728314962298044424) (lf 26941055082509) (lf 26941055082509)) (lf 14832853197) (lf 9060679691) (lf 17046175796)))) (node (node (node (node (lf 1597575) (lf 17046339636) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 82472767504396) (lf 7449468967) (lf 7449468967)) (lf 1843297) (lf 85769960259595)) (node (node (lf 7527046286980976582794) (lf 1080973869248577608) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15235326147) (lf 7305793443383040573466) (lf 15235326147) (lf 15235326147)) (lf 17114718383) (lf 918844284206678088)) (node (node (lf 1319061) (lf 123153356161110) (lf 1319061) (lf 1319061)) (lf 1679437) (lf 3277079) (lf 17046757496)) (node (node (lf 15100813469) (lf 130856380121176) (lf 15100813469) (lf 15100813469)) (lf 132505178546321) (lf 3408215) (lf 918828887084367916))) (node (node (node (lf 11074084997) (lf 139653009899572) (lf 11074084997) (lf 11074084997)) (node (lf 11879702701) (lf 7969885229540465754124) (lf 11879702701) (lf 11879702701)) (lf 1013431976714698912) (lf 9060139060)) (node (node (lf 1433735) (lf 1144037464076976200) (lf 1433735) (lf 1433735)) (node (lf 125907571875973) (lf 114360215797796) (lf 125907571875973) (lf 125907571875973)) (lf 1859795) (lf 1026932871938015243)) (node (node (lf 14698143899) (lf 1026943868396666976) (lf 14698143899) (lf 14698143899)) (lf 990906280989720716) (lf 3211559) (lf 1008892084880834588)) (node (node (lf 15369281699) (lf 7674512142180183867400) (lf 15369281699) (lf 15369281699)) (lf 52232775721031) (lf 3285391) (lf 1026915279752036396))) (node (node (node (lf 1630343) (lf 125358956118070) (lf 1630343) (lf 1630343)) (node (lf 170427993604118) (lf 96766955749396) (lf 170427993604118) (lf 170427993604118)) (lf 15369781412) (lf 123154362794036)) (node (node (lf 9731940489) (lf 1008918474770874444) (lf 9731940489) (lf 9731940489)) (node (lf 8486430125394151096454) (lf 108863462883376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140204243271902) (lf 17046757460)) (node (node (lf 8117414157133615939732) (lf 87970325725196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 13893198023) (lf 3473717) (lf 8855355975473992138780)) (node (node (lf 1450121) (lf 7231871349203642138632) (lf 1450121) (lf 1450121)) (lf 66526963769417) (lf 3187075) (lf 139649520435244))) (node (node (node (lf 1155085) (lf 17046356032) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 96767089967126) (lf 1564735) (lf 1564735)) (lf 62129856897103) (lf 9060679734)) (node (node (lf 46732801122323) (lf 1026943867054456916) (lf 46732801122323) (lf 46732801122323)) (node (lf 119310502125765) (lf 122058944790596) (lf 119310502125765) (lf 119310502125765)) (lf 3211529) (lf 17047437447)) (node (node (lf 12819095707) (lf 118757591285786) (lf 12819095707) (lf 12819095707)) (lf 62128917192721) (lf 3408201) (lf 8855464061865049227292)) (node (node (lf 1351104630041640972) (lf 7674737322161552801800) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14832738461) (lf 85770967105564) (lf 109959216431156))))) (node (node (node (node (node (lf 286725) (lf 1008918473160097844) (lf 286725) (lf 286725)) (node (lf 103915460010125) (lf 8191291192222633558024) (lf 103915460010125) (lf 103915460010125)) (lf 1576312652513787934) (lf 918820090991050763)) (node (node (lf 95117487743109) (lf 123153356161088) (lf 95117487743109) (lf 95117487743109)) (node (lf 17114325151) (lf 108861718052886) (lf 17114325151) (lf 17114325151)) (lf 16175194343) (lf 9060401216)) (node (node (lf 10537312403) (lf 125352379449428) (lf 10537312403) (lf 10537312403)) (node (lf 972891882211819656) (lf 8191327255104513048646) (lf 972891882211819656) (lf 972891882211819656)) (lf 3195149) (lf 123153356161035)) (node (node (lf 1318945) (lf 118758262374436) (lf 1318945) (lf 1318945)) (lf 132505178595533) (lf 3391821) (lf 139648446693404))) (node (node (node (lf 1597603) (lf 8053768244) (lf 1597603) (lf 1597603)) (node (lf 11745452199) (lf 7231844329804901122060) (lf 11745452199) (lf 11745452199)) (lf 1585320401457315872) (lf 94562295316491)) (node (node (lf 647199) (lf 1026930672914841672) (lf 647199) (lf 647199)) (node (lf 46734412128323) (lf 90170691190816) (lf 46734412128323) (lf 46734412128323)) (lf 1657386792661942320) (lf 119860190339144)) (node (node (lf 972865490509791368) (lf 17046634582) (lf 972865490509791368) (lf 972865490509791368)) (lf 1495239061920055308) (lf 3277083) (lf 774704903452196892)) (node (node (lf 2886000675) (lf 6124949611188743929864) (lf 2886000675) (lf 2886000675)) (lf 8855446076609906966672) (lf 3318163) (lf 900814489111822380))) (node (node (node (lf 11074183301) (lf 126451891093556) (lf 11074183301) (lf 11074183301)) (node (lf 16174686353) (lf 5903633724897170210836) (lf 16174686353) (lf 16174686353)) (lf 15369789635) (lf 112159246352436)) (node (node (lf 7600842271574581133446) (lf 1008918473160163404) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1026932878448541828) (lf 7969885243834116915238) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17047675110) (lf 14630838356)) (node (node (lf 18143888236557) (lf 1080989262948466788) (lf 18143888236557) (lf 18143888236557)) (lf 7449747535) (lf 3309867) (lf 85767544553500)) (node (node (lf 125905692565637) (lf 7969669054559328321544) (lf 125905692565637) (lf 125905692565637)) (lf 1540282755513507862) (lf 3457393) (lf 94566053756972))) (node (node (node (lf 1188989885118226438) (lf 1008918473160097856) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12819259547) (lf 7674737328758622568468) (lf 12819259547) (lf 12819259547)) (lf 1108016365720846502) (lf 131950455947316)) (node (node (lf 11879587985) (lf 139651667918924) (lf 11879587985) (lf 11879587985)) (node (lf 44535120453701) (lf 7674737351848366751806) (lf 44535120453701) (lf 44535120453701)) (lf 3195139) (lf 125353386082390)) (node (node (lf 2214846487) (lf 1146892) (lf 2214846487) (lf 2214846487)) (lf 16040845519) (lf 3309887) (lf 1026906483659014172)) (node (node (lf 11745468587) (lf 7453250292487068925960) (lf 11745468587) (lf 11745468587)) (lf 120410684874907) (lf 9060122635) (lf 112155286831156)))) (node (node (node (node (lf 1106053) (lf 139651667558452) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 8781623031379431981064) (lf 846771849111306380) (lf 846771849111306380)) (lf 140202833862863) (lf 119857236639755)) (node (node (lf 95118293049477) (lf 17046634560) (lf 95118293049477) (lf 95118293049477)) (node (lf 175926223028256) (lf 7231844337501482516506) (lf 175926223028256) (lf 175926223028256)) (lf 140203907735783) (lf 125353386082368)) (node (node (lf 10256632915856606773254) (lf 139654083772500) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 120410416455883) (lf 114362765934666) (lf 120410416455883) (lf 120410416455883)) (lf 3244303) (lf 125353386246244)) (node (node (lf 10625612834976808796176) (lf 118759067680816) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 123709085556937) (lf 3342673) (lf 119858310578220))) (node (node (node (lf 2483101701) (lf 131956025983028) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 8191075021639542636556) (lf 16040452263) (lf 16040452263)) (lf 123710025179345) (lf 94563637493771)) (node (node (lf 1302673) (lf 1008926176720977992) (lf 1302673) (lf 1302673)) (node (lf 55530505183301) (lf 104464342564896) (lf 55530505183301) (lf 55530505183301)) (lf 16175186096) (lf 139651399606344)) (node (node (lf 1270031589404983306) (lf 139653010899040) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 121510062301381) (lf 3490077) (lf 774704905868115996)) (node (node (lf 1351717) (lf 7674476113383164837896) (lf 1351717) (lf 1351717)) (lf 14698569875) (lf 3490145) (lf 981896880496148524))) (node (node (node (lf 73735) (lf 5637668918) (lf 73735) (lf 73735)) (node (lf 20669964324) (lf 7969687075554907602964) (lf 20669964324) (lf 20669964324)) (lf 1859747) (lf 5637570571)) (node (node (lf 3288473613) (lf 139651667624012) (lf 3288473613) (lf 3288473613)) (node (lf 47834058006599) (lf 118758396592166) (lf 47834058006599) (lf 47834058006599)) (lf 25233924184) (lf 123154631229524)) (node (node (lf 1279039888305635340) (lf 139654083838064) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 6375989319) (lf 3506477) (lf 1026906483658850332)) (node (node (lf 56628540137507) (lf 7231844327605877866504) (lf 56628540137507) (lf 56628540137507)) (lf 66526426882133) (lf 3375481) (lf 119858311135276))) (node (node (node (lf 221195) (lf 125351037141056) (lf 221195) (lf 221195)) (node (lf 104466222563482) (lf 7969930269934786052116) (lf 104466222563482) (lf 104466222563482)) (lf 16040878283) (lf 9329115188)) (node (node (lf 1812111379) (lf 8053768276) (lf 1812111379) (lf 1812111379)) (node (lf 44535120453641) (lf 7969885260326791331908) (lf 44535120453641) (lf 44535120453641)) (lf 3318163) (lf 9329115222)) (node (node (lf 4228112407) (lf 91269531746326) (lf 4228112407) (lf 4228112407)) (lf 53331750395977) (lf 3473729) (lf 1026906483659030556)) (node (node (lf 1400995) (lf 104462731952136) (lf 1400995) (lf 1400995)) (lf 990912328639266970) (lf 123154362793995) (lf 125351036977204)))) (node (node (node (node (lf 1597573) (lf 125351037141044) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 7969660049559096819724) (lf 7449485359) (lf 7449485359)) (lf 1008928926708908190) (lf 1026906483658555403)) (node (node (lf 6346382602072256233604) (lf 109956934828104) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 13356277955) (lf 7305649328194964455450) (lf 13356277955) (lf 13356277955)) (lf 16040911055) (lf 9060679744)) (node (node (lf 86871553228934) (lf 17047437398) (lf 86871553228934) (lf 86871553228934)) (node (lf 14698537163) (lf 122060286967896) (lf 14698537163) (lf 14698537163)) (lf 3162391) (lf 126452897874022)) (node (node (lf 123705863954589) (lf 1622086) (lf 123705863954589) (lf 123705863954589)) (lf 132505178579089) (lf 3490133) (lf 139649519878188))) (node (node (node (lf 4630683653) (lf 1035951066443415604) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446957) (lf 7305766414088694906892) (lf 62126769446957) (lf 62126769446957)) (lf 123709622460577) (lf 1026915279751708683)) (node (node (lf 1433739) (lf 119860190183496) (lf 1433739) (lf 1433739)) (node (lf 125907571876035) (lf 114359947362336) (lf 125907571876035) (lf 125907571876035)) (lf 2023651) (lf 112159246434380)) (node (node (lf 10537361555) (lf 126458467909734) (lf 10537361555) (lf 10537361555)) (lf 990906280989769924) (lf 3277089) (lf 918820090991247388)) (node (node (lf 29140078338053) (lf 5903624711100845686792) (lf 29140078338053) (lf 29140078338053)) (lf 1531272257522401300) (lf 3457381) (lf 94563772039212))) (node (node (node (lf 1122439) (lf 131948912214070) (lf 1122439) (lf 1122439)) (node (lf 34638307581975) (lf 7969714097152671875092) (lf 34638307581975) (lf 34638307581975)) (lf 195719848296484) (lf 14630838324)) (node (node (lf 3288604689) (lf 1026940575498928204) (lf 3288604689) (lf 3288604689)) (node (lf 98531217785703672605851654) (lf 118758665027626) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140204310388927) (lf 9060679764)) (node (node (lf 103914654638221) (lf 118756383326216) (lf 103914654638221) (lf 103914654638221)) (lf 14027448519) (lf 3309873) (lf 981896879422406684)) (node (node (lf 1035923583015338118) (lf 87970057289736) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332287332425) (lf 3473785) (lf 1026915281094344748))) (node (node (node (lf 1269899) (lf 14630436928) (lf 1269899) (lf 1269899)) (node (lf 1548461) (lf 130851816718356) (lf 1548461) (lf 1548461)) (lf 15973564586) (lf 9060401206)) (node (node (lf 14161240211) (lf 131956025983060) (lf 14161240211) (lf 14161240211)) (node (lf 48933166948361) (lf 8191327254005001420868) (lf 48933166948361) (lf 48933166948361)) (lf 3514795) (lf 131956025982987)) (node (node (lf 12819112095) (lf 93468823470106) (lf 12819112095) (lf 12819112095)) (lf 62127843418129) (lf 3162439) (lf 119857237393436)) (node (node (lf 11068262641749675245580) (lf 7969876220142187741192) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 14832853149) (lf 774704900767711243) (lf 109956800512052)))) (node (node (node (node (lf 1335435) (lf 14630436916) (lf 1335435) (lf 1335435)) (node (lf 7449600047) (lf 7231817308207136849932) (lf 7449600047) (lf 7449600047)) (lf 53332690018337) (lf 139648446816284)) (node (node (lf 7527046286980775231620) (lf 109959216529480) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 13624729795) (lf 7969876230037792391194) (lf 13624729795) (lf 13624729795)) (lf 9372026984762097385646) (lf 109960223162440)) (node (node (lf 1777813) (lf 139653009899606) (lf 1777813) (lf 1777813)) (lf 44535388872717) (lf 3293463) (lf 17046634507)) (node (node (lf 123705863938193) (lf 1818718) (lf 123705863938193) (lf 123705863938193)) (lf 132506252353681) (lf 3424599) (lf 94563637657644))) (node (node (node (lf 13221568645) (lf 1035953265466703924) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849709) (lf 108861046964236) (lf 132503030849709) (lf 132503030849709)) (lf 1013431976446263456) (lf 9328574516)) (node (node (lf 1695879) (lf 1026930674257133640) (lf 1695879) (lf 1695879)) (node (lf 125907840311429) (lf 118758262374436) (lf 125907840311429) (lf 125907840311429)) (lf 1859763) (lf 112159246712908)) (node (node (lf 14698111123) (lf 1144039664710877280) (lf 14698111123) (lf 14698111123)) (lf 1695823) (lf 3260711) (lf 1026906483658752028)) (node (node (lf 125905692565667) (lf 7969660047360073564168) (lf 125905692565667) (lf 125905692565667)) (lf 52232775720983) (lf 3309935) (lf 1080958476085788716))) (node (node (node (lf 1188959098322862084) (lf 14630715446) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819341483) (lf 104463537258516) (lf 12819341483) (lf 12819341483)) (lf 125909249589412) (lf 123151745187851)) (node (node (lf 10805715085) (lf 1144037464345411660) (lf 10805715085) (lf 10805715085)) (node (lf 1035937878814244998) (lf 114361021104176) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140204243271870) (lf 17046339595)) (node (node (lf 8117414157133615939724) (lf 96766418878476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14966972619) (lf 3506485) (lf 918820093944234012)) (node (node (lf 96768164659336) (lf 7453232278088559411208) (lf 96768164659336) (lf 96768164659336)) (lf 15101272265) (lf 3219847) (lf 4295409716))) (node (node (node (lf 42333143965709) (lf 125358956118080) (lf 42333143965709) (lf 42333143965709)) (node (lf 35738356211759) (lf 7969876227838769135638) (lf 35738356211759) (lf 35738356211759)) (lf 62129856897071) (lf 109960223064128)) (node (node (lf 29139004465157) (lf 1080987063388209236) (lf 29139004465157) (lf 29139004465157)) (node (lf 119311039013061) (lf 7969903275824812474438) (lf 119311039013061) (lf 119311039013061)) (lf 3227913) (lf 1026943869403299936)) (node (node (lf 14966579355) (lf 91270202834976) (lf 14966579355) (lf 14966579355)) (lf 101553310987325458780586000) (lf 3490121) (lf 1026906485001322524)) (node (node (lf 1351106279510409228) (lf 7969885227341442498568) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1826911) (lf 85771235541020) (lf 139651399090228))))) (node (node (node (node (node (lf 286731) (lf 1026932871938015284) (lf 286731) (lf 286731)) (node (lf 846773498580123812) (lf 114358336749576) (lf 846773498580123812) (lf 846773498580123812)) (lf 12913153249393488019486) (lf 85770967351324)) (node (node (lf 112709673787525) (lf 125352379449408) (lf 112709673787525) (lf 112709673787525)) (node (lf 139650795946142) (lf 114359276273686) (lf 139650795946142) (lf 139650795946142)) (lf 17114734831) (lf 14630838336)) (node (node (lf 10537312389) (lf 139653278367828) (lf 10537312389) (lf 10537312389)) (node (lf 972891882211803272) (lf 118760544075846) (lf 972891882211803272) (lf 972891882211803272)) (lf 3244301) (lf 123154631426144)) (node (node (lf 53330676293663) (lf 96768163708966) (lf 53330676293663) (lf 53330676293663)) (lf 123709085573321) (lf 3440973) (lf 94561624293420))) (node (node (node (lf 7158066364012550996100) (lf 17046356020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226795) (lf 7305631306099873546252) (lf 12819226795) (lf 12819226795)) (lf 1585320401457250336) (lf 900814492534374444)) (node (node (lf 647215) (lf 1080973869248593992) (lf 647215) (lf 647215)) (node (lf 55530505150531) (lf 91270202834976) (lf 55530505150531) (lf 55530505150531)) (lf 202317723467824) (lf 1008916276754251848)) (node (node (lf 1269787) (lf 1026943874973335648) (lf 1269787) (lf 1269787)) (lf 114912724082885) (lf 3391773) (lf 981879287236100124)) (node (node (lf 11476967587) (lf 6272523563778688778248) (lf 11476967587) (lf 11476967587)) (lf 8855446076609906933904) (lf 3342687) (lf 900814489246040108))) (node (node (node (lf 13221666949) (lf 131949449314356) (lf 13221666949) (lf 13221666949)) (node (lf 1080961229026328720) (lf 82473304375316) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15369789603) (lf 112155286732811)) (node (node (lf 1187857) (lf 1026932871938080844) (lf 1187857) (lf 1187857)) (node (lf 1026932878649892996) (lf 108862791794726) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 25233924184) (lf 14630420491)) (node (node (lf 15944730714125) (lf 139653278531684) (lf 15944730714125) (lf 15944730714125)) (lf 5302214727) (lf 3391789) (lf 119857236852764)) (node (node (lf 1026915284114751620) (lf 82472499068936) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1777753) (lf 3482023) (lf 1008926174841929772))) (node (node (node (lf 1646729) (lf 112158239719488) (lf 1646729) (lf 1646729)) (node (lf 12819194011) (lf 7969885233938512265236) (lf 12819194011) (lf 12819194011)) (lf 1071983720075411622) (lf 131948911951883)) (node (node (lf 14027071633) (lf 123151745466452) (lf 14027071633) (lf 14027071633)) (node (lf 48933166964805) (lf 108864402407486) (lf 48933166964805) (lf 48933166964805)) (lf 3227907) (lf 126452897726550)) (node (node (lf 4228128799) (lf 96766955749396) (lf 4228128799) (lf 4228128799)) (lf 1712209) (lf 3350935) (lf 1080949679992766492)) (node (node (lf 11611234467) (lf 7231916385199915925512) (lf 11611234467) (lf 11611234467)) (lf 999920078253867210) (lf 9060220939) (lf 5637668916)))) (node (node (node (node (lf 1138821) (lf 5772050484) (lf 1138821) (lf 1138821)) (node (lf 846773498580074636) (lf 122054918258696) (lf 846773498580074636) (lf 846773498580074636)) (lf 140202833862815) (lf 1008892087498440732)) (node (node (lf 112710479093893) (lf 918844280784126024) (lf 112710479093893) (lf 112710479093893)) (node (lf 175926222913568) (lf 7305631313796454940698) (lf 175926222913568) (lf 175926222913568)) (lf 140203907735759) (lf 125351036977163)) (node (node (lf 10256777031044682629126) (lf 17046634580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13893214411) (lf 118760812511306) (lf 13893214411) (lf 13893214411)) (lf 3260687) (lf 125353654681700)) (node (node (lf 10625756950164884652048) (lf 1441840) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 132505178579145) (lf 3391829) (lf 1008900880973856812))) (node (node (node (lf 4630585349) (lf 14630715444) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 87970325725196) (lf 16040583343) (lf 16040583343)) (lf 123710025113761) (lf 94567328809004)) (node (node (lf 1433745) (lf 1026940575230492744) (lf 1433745) (lf 1433745)) (node (lf 55531042054213) (lf 7969876233336327274528) (lf 55531042054213) (lf 55531042054213)) (lf 132507124760752) (lf 112159246417996)) (node (node (lf 87421711769747) (lf 1080989269525135460) (lf 87421711769747) (lf 87421711769747)) (lf 114912724033677) (lf 3178785) (lf 1144008873821437980)) (node (node (lf 29140078338083) (lf 8190984947447971807240) (lf 29140078338083) (lf 29140078338083)) (lf 119860928987282) (lf 3514795) (lf 8265060173910305767468))) (node (node (node (lf 188423) (lf 119860189790262) (lf 188423) (lf 188423)) (node (lf 20669964308) (lf 84672327663636) (lf 20669964308) (lf 20669964308)) (lf 1876069) (lf 9328820276)) (node (node (lf 5435957261) (lf 1008918473160179788) (lf 5435957261) (lf 5435957261)) (node (lf 56630687899719) (lf 7969876238833885413418) (lf 56630687899719) (lf 56630687899719)) (lf 1810621) (lf 125353386082388)) (node (node (lf 1279038238836817932) (lf 82472499068936) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 7449731143) (lf 3522861) (lf 85769960554524)) (node (node (lf 10846928735012479320070) (lf 7305631303900850290696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 53332287348809) (lf 3408249) (lf 139652607868972))) (node (node (node (lf 352267) (lf 131948912214080) (lf 352267) (lf 352267)) (node (lf 104466222497946) (lf 114359142055956) (lf 104466222497946) (lf 104466222497946)) (lf 16040681643) (lf 17046757428)) (node (node (lf 1812127763) (lf 17046356052) (lf 1812127763) (lf 1812127763)) (node (lf 48933166964745) (lf 108864805060676) (lf 48933166964745) (lf 48933166964745)) (lf 3326211) (lf 17046757462)) (node (node (lf 6375596055) (lf 96767089967126) (lf 6375596055) (lf 6375596055)) (lf 62127843418185) (lf 3506497) (lf 85769960734748)) (node (node (lf 1417261) (lf 7305793433487435923464) (lf 1417261) (lf 1417261)) (lf 999919527894007962) (lf 126452897726475) (lf 131948912050228)))) (node (node (node (node (lf 1138823) (lf 131948912214068) (lf 1138823) (lf 1138823)) (node (lf 3154468903) (lf 81373255860236) (lf 3154468903) (lf 3154468903)) (lf 9371954918371161129118) (lf 1080949679992307723)) (node (node (lf 7526974222789667537028) (lf 1008916274136907848) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 13624713411) (lf 7305658335394219212826) (lf 13624713411) (lf 13624713411)) (lf 16040911023) (lf 8053587979)) (node (node (lf 1319063) (lf 1026943867054456918) (lf 1319063) (lf 1319063)) (node (lf 14698504387) (lf 130856380121176) (lf 14698504387) (lf 14698504387)) (lf 3211543) (lf 131950456012912)) (node (node (lf 15100813471) (lf 1704016) (lf 15100813471) (lf 15100813471)) (lf 132506252353737) (lf 3539285) (lf 94563637575724))) (node (node (node (lf 9463472261) (lf 1080987063388209204) (lf 9463472261) (lf 9463472261)) (node (lf 62125695672337) (lf 107761535320076) (lf 62125695672337) (lf 62125695672337)) (lf 1013431976714764496) (lf 94567060668460)) (node (node (lf 1695883) (lf 139652608098376) (lf 1695883) (lf 1695883)) (node (lf 125907840311491) (lf 118757993938976) (lf 125907840311491) (lf 125907840311491)) (lf 2023635) (lf 119860458258443)) (node (node (lf 120407060603027) (lf 131956026048624) (lf 120407060603027) (lf 120407060603027)) (lf 990906280989769868) (lf 3326241) (lf 85767544537116)) (node (node (lf 55528894341157) (lf 7231790284410349322248) (lf 55528894341157) (lf 55528894341157)) (lf 186922681532436) (lf 3506533) (lf 119858310840364))) (node (node (node (lf 1237127) (lf 17046339638) (lf 1237127) (lf 1237127)) (node (lf 170428463505446) (lf 87970862596116) (lf 170428463505446) (lf 170428463505446)) (lf 195719848296484) (lf 14630158347)) (node (node (lf 5436088337) (lf 119860458618956) (lf 5436088337) (lf 5436088337)) (node (lf 98531217821735768159698950) (lf 7969876242132420296752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140204310257855) (lf 8053751819)) (node (node (lf 6936696433977169445004) (lf 1114120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 14966989007) (lf 3391797) (lf 8265060165114212745244)) (node (node (lf 1450151) (lf 90169080578056) (lf 1450151) (lf 1450151)) (lf 66526963769429) (lf 3506553) (lf 1035922480349102124))) (node (node (node (lf 1400971) (lf 125351037157440) (lf 1400971) (lf 1400971)) (node (lf 1548445) (lf 7305604289999667413014) (lf 1548445) (lf 1548445)) (lf 15168258218) (lf 14630838326)) (node (node (lf 1220629) (lf 14630715476) (lf 1220629) (lf 1220629)) (node (lf 48933703852041) (lf 118760409858116) (lf 48933703852041) (lf 48933703852041)) (lf 3547567) (lf 14630838392)) (node (node (lf 14966595743) (lf 108861986488346) (lf 14966595743) (lf 14966595743)) (lf 62128917192777) (lf 3211591) (lf 8412724189696705167388)) (node (node (lf 1351106279510458404) (lf 8191237149027105013768) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 15101305037) (lf 85770967089180) (lf 109956934729780)))) (node (node (node (node (lf 1597579) (lf 123151745466420) (lf 1597579) (lf 1597579)) (node (lf 11879702699) (lf 7305604284502109274124) (lf 11879702699) (lf 11879702699)) (lf 53332689952801) (lf 94567060111404)) (node (node (lf 647185) (lf 139651399188552) (lf 647185) (lf 647185)) (node (lf 14161600707) (lf 7453376403172240179226) (lf 14161600707) (lf 14161600707)) (lf 1974385) (lf 109960223178824)) (node (node (lf 14563942537) (lf 1080989262411497558) (lf 14563942537) (lf 14563942537)) (lf 1495239061920104516) (lf 3326231) (lf 774704901304713244)) (node (node (lf 15100813457) (lf 5460866824533992112136) (lf 15100813457) (lf 15100813457)) (lf 8855446076609906966728) (lf 3490135) (lf 94563771875372))) (node (node (node (lf 10000375941) (lf 1080989262411497524) (lf 10000375941) (lf 10000375941)) (node (lf 16174686383) (lf 114358605185036) (lf 16174686383) (lf 16174686383)) (lf 1013430876934635680) (lf 9060220980)) (node (node (lf 1433759) (lf 139651399483464) (lf 1433759) (lf 1433759)) (node (lf 1026932878649893058) (lf 7674728331454972461094) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1728691) (lf 112158239719435)) (node (node (lf 8043492070650799079562) (lf 1035951067651424352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5436465227) (lf 3309863) (lf 1080949679992504348)) (node (node (lf 11611185285) (lf 81372987424776) (lf 11611185285) (lf 11611185285)) (lf 48934106488855) (lf 3342703) (lf 94566053740588))) (node (node (node (lf 9740205138888510980100) (lf 119860189790272) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819341467) (lf 7305793440084505690132) (lf 12819341467) (lf 12819341467)) (lf 15369535652) (lf 123154631229492)) (node (node (lf 11879456909) (lf 1026932873280389196) (lf 11879456909) (lf 11879456909)) (node (lf 1035941177416278150) (lf 118759067680816) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 140204243140798) (lf 14630838358)) (node (node (lf 8117414155484147122316) (lf 108861046964236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16040714443) (lf 3522869) (lf 1144026466007744540)) (node (node (lf 1400875) (lf 7674593206973476683784) (lf 1400875) (lf 1400875)) (lf 15034163400) (lf 3416479) (lf 14630174772))) (node (node (node (lf 42334217805837) (lf 131956025983040) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356211743) (lf 107762206408726) (lf 35738356211743) (lf 35738356211743)) (lf 13503521126143398363182) (lf 112159246352448)) (node (node (lf 46731190509573) (lf 123153356161108) (lf 46731190509573) (lf 46731190509573)) (node (lf 7969930299079227113608) (lf 111063962566726) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3260681) (lf 1035951068658057312)) (node (node (lf 14966579351) (lf 96767761055776) (lf 14966579351) (lf 14966579351)) (lf 101553901283135817486237712) (lf 3162443) (lf 1144039660147474460)) (node (node (lf 97318390292621) (lf 108860778528776) (lf 97318390292621) (lf 97318390292621)) (lf 53332690001999) (lf 85770967187484) (lf 112155823800372))))) (node (node (node (node (node (lf 286739) (lf 1080976068271767604) (lf 286739) (lf 286739)) (node (lf 792728653582860428) (lf 8191327221019652587528) (lf 792728653582860428) (lf 792728653582860428)) (lf 123710025195727) (lf 85767544340491)) (node (node (lf 95118293082253) (lf 126451891093568) (lf 95118293082253) (lf 95118293082253)) (node (lf 35738356162593) (lf 118757322850326) (lf 35738356162593) (lf 35738356162593)) (lf 16175194319) (lf 14630256651)) (node (node (lf 85771907383428) (lf 126451891093588) (lf 85771907383428) (lf 85771907383428)) (node (lf 1663051) (lf 122059079008326) (lf 1663051) (lf 1663051)) (lf 3162383) (lf 139653010219104)) (node (node (lf 53330676293661) (lf 1359910) (lf 53330676293661) (lf 53330676293661)) (lf 132505178595529) (lf 3457357) (lf 918828887084269612))) (node (node (node (lf 872488965) (lf 123159932829748) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 7674566187574735667212) (lf 16040452267) (lf 16040452267)) (lf 1585320401054597152) (lf 918828887084204043)) (node (node (lf 81605370723245044590002182) (lf 109959216545864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 55531042021443) (lf 93469226123296) (lf 55531042021443) (lf 55531042021443)) (lf 132507191877809) (lf 1026930675263766600)) (node (node (lf 10404098780955983101962) (lf 1080987070501879904) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 114912724082829) (lf 3440925) (lf 8412490002516081475612)) (node (node (lf 12013838499) (lf 6493884492663606050824) (lf 12013838499) (lf 12013838499)) (lf 8855446076609772716176) (lf 3408225) (lf 981894681472860204))) (node (node (node (lf 13221798021) (lf 139654083772468) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 7231817312605183361044) (lf 1466531) (lf 1466531)) (lf 1892579) (lf 112159514787892)) (node (node (lf 1140957193) (lf 1080976068271833164) (lf 1140957193) (lf 1140957193)) (node (lf 47833655337027) (lf 7674755353052736733222) (lf 47833655337027) (lf 47833655337027)) (lf 3080313) (lf 123154362794068)) (node (node (lf 18143888187405) (lf 1080990362460094566) (lf 18143888187405) (lf 18143888187405)) (lf 6375989323) (lf 3440941) (lf 918820090991345692)) (node (node (lf 1368103) (lf 5903651732698609958920) (lf 1368103) (lf 1368103)) (lf 53332287348821) (lf 3539313) (lf 1026940573351444524))) (node (node (node (lf 1138699) (lf 14630420544) (lf 1138699) (lf 1138699)) (node (lf 12013887643) (lf 108861583835156) (lf 12013887643) (lf 12013887643)) (lf 1108012517094375590) (lf 9060679732)) (node (node (lf 14027202705) (lf 125351037157460) (lf 14027202705) (lf 14027202705)) (node (lf 40136939708425) (lf 118760007204926) (lf 40136939708425) (lf 40136939708425)) (lf 3260675) (lf 131950455947350)) (node (node (lf 6375612447) (lf 108861583835156) (lf 6375612447) (lf 6375612447)) (lf 62127843434573) (lf 3408193) (lf 85769960718364)) (node (node (lf 1417387) (lf 7453277314084833198088) (lf 1417387) (lf 1417387)) (lf 999920078253867162) (lf 9060401163) (lf 14630256692)))) (node (node (node (node (lf 1204357) (lf 14630420532) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 130851011411976) (lf 3288719399) (lf 3288719399)) (lf 140202699612367) (lf 1026906483658555399)) (node (node (lf 112711552835717) (lf 8265060189303468556360) (lf 112711552835717) (lf 112711552835717)) (node (lf 4765294659) (lf 7969714100451206758426) (lf 4765294659) (lf 4765294659)) (lf 140203907735727) (lf 126452897726528)) (node (node (lf 10256777044239291965446) (lf 125358956118102) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13758980291) (lf 118761215164496) (lf 13758980291) (lf 13758980291)) (lf 3293455) (lf 139653278367755)) (node (node (lf 10625756967207516225552) (lf 1605700) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 132506252353741) (lf 3424597) (lf 1026915279751774252))) (node (node (node (lf 1409392645) (lf 17047437364) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 7305658327697637818380) (lf 1450033) (lf 1450033)) (lf 123709890961617) (lf 94567060389932)) (node (node (lf 1695889) (lf 1035947774485250120) (lf 1695889) (lf 1695889)) (node (lf 55531042086981) (lf 107762877497376) (lf 55531042086981) (lf 55531042086981)) (lf 132507124760752) (lf 112155823800331)) (node (node (lf 10671595675) (lf 125358956281956) (lf 10671595675) (lf 10671595675)) (lf 121510062301325) (lf 3211553) (lf 85765531271196)) (node (node (lf 55528357404707) (lf 76974940848136) (lf 55528357404707) (lf 55528357404707)) (lf 186922882998340) (lf 3539297) (lf 918828890037256236))) (node (node (node (lf 319495) (lf 5772050486) (lf 319495) (lf 319495)) (node (lf 169328347742228) (lf 7231844334202947633172) (lf 169328347742228) (lf 169328347742228)) (lf 23891583044) (lf 9060401204)) (node (node (lf 2214731785) (lf 1026932871938097228) (lf 2214731785) (lf 2214731785)) (node (lf 56630687883331) (lf 7674737340853250474026) (lf 56630687883331) (lf 56630687883331)) (lf 1802428) (lf 125353654517844)) (node (node (lf 1279039888305586188) (lf 87970057289736) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 7449862223) (lf 3178801) (lf 900805695434719260)) (node (node (lf 10847144907794593103878) (lf 7453205256490795139080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66526963769431) (lf 3424633) (lf 1008900882584829996))) (node (node (node (lf 614411) (lf 8053751872) (lf 614411) (lf 614411)) (node (lf 103366039781530) (lf 118757188632596) (lf 103366039781530) (lf 103366039781530)) (lf 15973761226) (lf 17046790196)) (node (node (lf 10403111059) (lf 123159932829780) (lf 10403111059) (lf 10403111059)) (node (lf 48933703852101) (lf 7969930296323065118788) (lf 48933703852101) (lf 48933703852101)) (lf 3449251) (lf 125358956118023)) (node (node (lf 6375858207) (lf 118757322850326) (lf 6375858207) (lf 6375858207)) (lf 62128917192781) (lf 3522881) (lf 1026940572277702684)) (node (node (lf 26941055131661) (lf 7453367386077380771848) (lf 26941055131661) (lf 26941055131661)) (lf 15101305051) (lf 131950455947275) (lf 8053588020)))) (node (node (node (node (lf 1204359) (lf 8053751860) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 7305586270103599759372) (lf 4228243495) (lf 4228243495)) (lf 1144037465621381278) (lf 85770967646236)) (node (node (lf 7527046280383705464964) (lf 1026930672914825288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 14161584323) (lf 7305676349792728727578) (lf 14161584323) (lf 14161584323)) (lf 17114718415) (lf 17046757440)) (node (node (lf 1777815) (lf 1080987063388209238) (lf 1777815) (lf 1777815)) (lf 8043708269824413548682) (lf 3227927) (lf 131949449314315)) (node (node (lf 10805813393) (lf 1769560) (lf 10805813393) (lf 10805813393)) (lf 123709085524113) (lf 3359063) (lf 119858310594604))) (node (node (node (lf 10000343173) (lf 123153356161076) (lf 10000343173) (lf 10000343173)) (node (lf 11216124826914795126800) (lf 7674737324360576057356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1013431976714764448) (lf 94566053412875)) (node (node (lf 1302663) (lf 1008916275747618888) (lf 1302663) (lf 1302663)) (node (lf 125907840344261) (lf 108862657576996) (lf 125907840344261) (lf 125907840344261)) (lf 2023603) (lf 1026932874287022156)) (node (node (lf 14698127515) (lf 17047437432) (lf 14698127515) (lf 14698127515)) (lf 990904631520952460) (lf 3162407) (lf 119857236836380)) (node (node (lf 11611185315) (lf 7305577260705321746440) (lf 11611185315) (lf 11611185315)) (lf 1531272257522401300) (lf 3539301) (lf 1008900880974118956))) (node (node (node (lf 1368199) (lf 123151745466422) (lf 1368199) (lf 1368199)) (node (lf 170428463505430) (lf 91269397528596) (lf 170428463505430) (lf 170428463505430)) (lf 15369781444) (lf 123151745187847)) (node (node (lf 5436219409) (lf 139652608131148) (lf 5436219409) (lf 5436219409)) (node (lf 927851487757353094) (lf 7969885249331675054128) (lf 927851487757353094) (lf 927851487757353094)) (lf 140203773386943) (lf 9329115220)) (node (node (lf 8117288054694580748428) (lf 81373255860236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16040730831) (lf 3424565) (lf 8412634117704157593628)) (node (node (lf 1450149) (lf 6494001586253917896712) (lf 1450149) (lf 1450149)) (lf 66526426865737) (lf 3539321) (lf 1080958476622889004))) (node (node (node (lf 1663115) (lf 8053768256) (lf 1663115) (lf 1663115)) (node (lf 12684992669) (lf 87970996813846) (lf 12684992669) (lf 12684992669)) (lf 1957999) (lf 123154362794038)) (node (node (lf 29139004465171) (lf 17047437396) (lf 29139004465171) (lf 29139004465171)) (node (lf 12101460473106039095364) (lf 8781623064364780814404) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3178761) (lf 14630715403)) (node (node (lf 10671579287) (lf 111061009776666) (lf 10671579287) (lf 10671579287)) (lf 53331750363153) (lf 3293511) (lf 1008892086491807772)) (node (node (lf 1351106279510458380) (lf 107761266884616) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 15101304989) (lf 85771235524636) (lf 119860189790260)))) (node (node (node (node (lf 1335443) (lf 125351037157428) (lf 1335443) (lf 1335443)) (node (lf 12819243183) (lf 7969687071156861091852) (lf 12819243183) (lf 12819243183)) (lf 53332287299617) (lf 94561490010123)) (node (node (lf 385035) (lf 119860189904968) (lf 385035) (lf 385035)) (node (lf 15235375299) (lf 7674737332057157451802) (lf 15235375299) (lf 15235375299)) (lf 202317723713616) (lf 119860189790215)) (node (node (lf 1777825) (lf 125352379449430) (lf 1777825) (lf 1777825)) (lf 1495239061920104460) (lf 3162395) (lf 774704901438930972)) (node (node (lf 1008894837821505680) (lf 5682227753418909384712) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8265082710607389065360) (lf 3539287) (lf 119858310676524))) (node (node (node (lf 11074117765) (lf 125352379449396) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 118756651761676) (lf 11879686289) (lf 11879686289)) (lf 15504023779) (lf 4295393291)) (node (node (lf 1695903) (lf 112155958083660) (lf 1695903) (lf 1695903)) (node (lf 918844288368394372) (lf 7969876236634862157862) (lf 918844288368394372) (lf 918844288368394372)) (lf 135255098540210) (lf 9060401236)) (node (node (lf 1286173) (lf 1080987063925211232) (lf 1286173) (lf 1286173)) (lf 5436465223) (lf 3326247) (lf 85769960456220)) (node (node (lf 15369347237) (lf 5903633718300100444168) (lf 15369347237) (lf 15369347237)) (lf 52232641372183) (lf 3408241) (lf 139649520140332))) (node (node (node (lf 9740205138888510980100) (lf 112155823800384) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12685041835) (lf 7969876226739257507860) (lf 12685041835) (lf 12685041835)) (lf 1892455) (lf 125353386082356)) (node (node (lf 14026940557) (lf 1035940072535146572) (lf 14026940557) (lf 14026940557)) (node (lf 1035941177349128326) (lf 7969876249829001691198) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140203706269886) (lf 123154362794070)) (node (node (lf 8117414157133615890572) (lf 114358605185036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14966972615) (lf 3359031) (lf 85767679016988)) (node (node (lf 10994466657705893576714) (lf 7969741112153366380552) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 121510733373595) (lf 3383707) (lf 123151745204276))) (node (node (node (lf 81000833945388945089052676) (lf 14630715456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11732417495893667069982) (lf 7674737329858134196246) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 13503521126143398363182) (lf 9060384832)) (node (node (lf 46732801187861) (lf 139653009899604) (lf 46732801187861) (lf 46732801187861)) (node (lf 936859236700815496) (lf 7969930297422576746566) (lf 936859236700815496) (lf 936859236700815496)) (lf 3293449) (lf 1080987064931844192)) (node (node (lf 14966841503) (lf 108862389141536) (lf 14966841503) (lf 14966841503)) (lf 101553901350691461298487312) (lf 3195211) (lf 1035913684256079900)) (node (node (lf 103915460059277) (lf 111059801817096) (lf 103915460059277) (lf 103915460059277)) (lf 53332690001951) (lf 900805696441352220) (lf 112155958018100))))))
set_option maxRecDepth 524288 in
private def p17855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116422b8047052e0afa5e9c1e716812f461e58bcf97920ec25e6c44108dd2ea61f88ba8976f0fcc5db43a7884e0e9c2644bcb80ca0c125e4c593178f17542644bc58b9a13225e1c2a1089d2f06222844300492efe1e784c8977b060c1b28426977712d41f24bb984e6133a5dbc13707cd2ed624780c2974f2e9c1f34bb389922ec65b6828a975f066c0c980c2975b08cc0fb4bab84b6133a0a6c0ff02992ea618883e4974f09742674ba583ce11c25d1c11b02b12e862208458973f079c1344b9d890a12a25cdc36f063d135626a826a973301ac034814b830e052a1aac3550736030a002c50b000a073a5cbc3f107d52e0e0208094850f03945c1427f84220a1c13f4b95888e11ba5c9c3f702bd15ce2b9805c95ab0b9c1768ad497230f6c21d405b850e059402d4b8f82d6094c085454f8896153a5c6c3f5066515fe12980e90afe14640854b8b86a60b625c4c49709b12e1e22084568253121423940ed81da04a22a0c215034601b40278540970b0c6403f4b83885a067a2e3c21f02fe171a59bc17f166d2e0624d8b7f888e11d25bec487018514be0c6807f0a0614ba5bbc29905812d661b18b58966f08b459b4b7586be0b725b8c44108e92d9e5b3818c96c70d7c16b4b5989ae2d625afc24b0aaa159c144453b8afa14ea1bec57d06f92d66116849a96af0d4c16f4b3f872a12c259dc38d0961177601f80db0406054c04945db89ae105a2ecc4d7045a0a122e8c4fb00c5172627d8b7a8b8b2d645bd457787ea067a14cc299052e12fa028c57700a116f60278b568b77058c5af45b982c62dda2d9c16316e9077e10a81de85a70bd459f40618096018202ec04b00b9073602781cc810301a4040412980d604a2095c06b0255014602882d285a3014416842d580a20b52086c04d0219043e026810e82170134085430980de0c2203fc06900fd16b61b7831c83c301b40f0459b8ba2166a2c1c5dd0b0515162ee85448a4b177429244e58b9213922bec5d916c513862ec84e08ae317642be456f8ae215ba2aec5710ab915362b8854c8b5716b42d5459d8b5a16722c9c5ad0b2515ee2d6857a8a5716b429545878b8a161a2d2c5c50b6515962b285bc8b4715942d2458b8aca162a299c5a30b7513b62dc853289c7176c271400989da0022274c4e90011139e273800889cb139400444e389c60022270c4e10011016e067804b00b515fe027857e81d70584075431780ee0c5a04dc0710135025e038809683a7015c0e942d980b20b62089c055022502560388094812701c4049409980e20262079c07301e504f6039813c85b7016416d42dd80b20b720d4c29b1675049e02b81a880b72dc402d40eb80d603ac0a081268a9f112401245498ab217142a4415781a2153a0aac157099a05525bdc04b00b50b7e02c82de96f3121426f45638b46158a5b5c4b509b9147e2ec851e8a7b00245b5853c96ef03a408545418a8207820e7c04f039d2d561ed843c8b8f039c1aa80c2847b08f406145738ae613da2c4c5c70ae215bc146457f842a2d522bac5750aa7176c2bf451180ea087406140a7814e154c086400384a6000a1bec58906f9141e28880a680bf029c28385d909ee017a5bac04b02192d8e28380a696af2d5c0e74b5b80962d6a2a8c4fb0aa1018e025806296b700ac02d40078096170a001c04b16c6168c29e81cd000e000c5ad4b63809613fc28d8b628a87168c2a145098a12029a5b9cb6d05192dc65b3818a96df0f1409141f180e2037410081f096db173c2b44b6b8b4613a2279c4f30b252da61d384228b9f17442e7450f8a1e029a2c6c5dd0b192d761c784ac81b30d5c061403581b200d22a0c0a716ba15025b3c53109f7172427d454f809e153a5b2c24b16a72d4c263454f8052016a281c5db0a0514e62a7823683e300fc04941df80da013c0d18b6503be14e42ed85408197032c0f88236806b01c401a8092806f00d401b815c8a17142c05345778a7a168c2bb4b658346073a5b1c05b0002042a5b0c07706a2030a59ec553014d143628680a68a2f172428b45538a2e1724285450d8a1a2cf408544eb89d6154a289c5d90a252d7e026802b019e170e02d80a70b8613da291c5b90a4514de2ec85368a43176c29045738bb215ca5aec5db0a1114ee296818c8a3314642dc853a96b7042c02d8b598a26176427b4b578a7a029c275850e96ab068c0e6454f814e153c2e1c5d90a0d13c627885c28ac3122c26d44f589ea1582279c4f30ba92d4e2e685558bba1552277c5cf09de15a41444b51845e0a222efc2cd0781157e2ef855e969f061c14545578aae0a2c2778568969b0fc4267458f8ba2163a2cbc5df0b2d149e2938b4b8ba2155a5a4c3f106220cca5a3c4c508420e9e2e785d10b510e761ce80af074d2d161e483ae9687003c01082be834f069c0d2826e968309cc1374b3f85d227f216bc05905ad2cf62dc8518967701641ac82d6967309cc3eb4b3786c6030a59ac3f506692cce1fa8338966302a405b819e965f038c1224b2d8442126a595c431099d2ca621484ce964f01dc14a832506a20c5a592c277099d2c8e1fc84ce9643131c58fc451163b17342d8c5dd0b612c6e1fa84ce870b0e141cb80c281e703cc09e4917963623ec1e5891696370f3c1ea88e8844708cc25241a98352088c0e94b17879a0dac58b4b19846607d258bc2cd05ed) (ReplayFast.packedGroup 6 0x2afc56a80cf02c6083c0018adf138e135c12e825b15ee2a6c566834d08c201ac0d185bc83bf170c23489b90d9a0d2417684cf023210dc02b8055156a2b2c5438add019e058c107800315ce271c20484d704b62c9c58a8ad3161a0d340ef454185da11f61758b0e869326e43668059151a26e402c8b050d9a0bcc2348c69085a10a402c805515622a0c57680cf02c6133c23e8ae5138e0d242048b2715f911f602a80591506058c067805708fa2b121a4c05700b22b1405b85d904b62c2456883490a8131b61e883c90da531ae38a82330d2531a602c8b0698cf016454646cd9372016402986cd13fa014c632ca0900a60ba45024c638032002c1fa82be98b7015c62d4b2993fa0b944fb46cd88d2170c366801700162ca413a810698b3015c0298c4296a72d4c1264b038dce1a0c119862e8d9b014c50646ad8d321ab415586cc9373046c2e1446998ae316423489b905d6318c58186fc9373014c4dc8a0898c70b3436f4c5988d21c0417086c707ae0f7462c49b988d226e43804c618032002c15f4a8d96020bd458245c38b86259a4dcc3d10dbd170e23482e1017602a402b805518a60bac17382ed14de29b45308a57148a29c421585eb074a0e7c192832d14d228541a28a8d004e031c37e84610b8629ca2f7c1430bdd1c464dd82e9137111a61708053083211a43888c6107ba26ea630c4190e22046c2348c5f80a6282262ec3f9020d316e02981da98ab185c0c386928bb701bc2dd447d842e000a234c47d06d20b842ed811b16061c442344b0385c202ec05482ed161e2c4c54683a488d302ec05b80a900b22c0c57f84690749176e23e85db0e2231522edc47d05ce0bb42ed811b15e9176e176847d0236176c08c8ab48bb70bb4170847d023602ec0548369161e0e7c1968a3f018e0c94586834500de015c5658b1300aa316c05b804918ba0b342308951162a176c5734c5d968e1c4a62dc11b150d11f61b482e1017602a402b896705ce0bb45368a5714c20e941cf8325065a127418c8a69142a01bc1a28291004e031c62d8a730432118423e4c5b94de0154522805714ae170e2538a59041e170c08f8a548b8701240b185c2951b02ec05b846892cf01644b344699882105a232c469096611922f7c02717f201fa1b4c5ef05c20da41ee8c5a944b09cc0494a1d943a2a340a28a24943b051c0a08a1c98b70bd462cc0591609315602c811b1609312e61d84ca967b0c44237495184a6085c59e471187b20f3437445ef86d211fe029805912a10dde048833886d30dd462a82e905d60da41bb805318962824628811b137a03a4029805705d6278462882e9141217bc05d80b700b2047c3738417189e0b340b1871108fe1304234821718b131561b4837718aa312a62cc4d713d53156029805705d6278462882e914120d9405d80b7082e046c08f89bd189e03a40b18c4118aa27ac26b84a898ab012412982170a1a315416685ec98831304620447f80a6015c4f080490a1a141c129856513d611fc26b8a0e96d32da426545758aea0c2262bc2e107b9271e05c80b7050926ce31a8667036a1c2a4d8c5cd0aaa092a4cec9a1136626740a189b09343315c4d08145138d315e0a38141133d31562f380a698a7014c4de4c5180aa014c4e24c4f80a6274a626c413188f09d462345ff8d3603fc2ff4c4b80b2014c58382eb14191a9602c805306051a7635283c707a61a72352c6a507921b7a624cbdf08a1282e02c8053141611844fd45518aa208da5f9c27717e5311e1f9813702b131160d58c43845e076a620c05900ae122c234446787e6133a21fc43f08cd09fe0b2827e987f1dac1e78774987b0684591c219039d16061948533852a0c5a23ec30908fa14cc2c0453f8126025c11ac2751645077e230806f034616f40e781df0a7e08d42b2847c8ad3163c2b44c3b97ba173261cc48b16af130426c430586022d5c1824c37876630d62ca824f8aba093a619c2ad17b930c6188833697cb116422b804717c930be15982b9004930b6020809a96ff01dc03a8b7e985708bc2504bdf97be16da614c07700ea2dc22b0c4c10ac1309e13c84da984b0db424f4c1980ee01d45b88071003a003460c4c23855e113a610c593075d307e1fc8334983b0abc1d74c1b890612aa607c3ef181d306619b833507160b0260bc0ff182b09342ae8c138bae1322608c1b51641303e03b807308120fa2606c24d181715742ca4c0986ca0c0a603c07700ea04a2602c07100e60fdc0cc815a980712142564b1f963e1312514c145145130065f382770129280e07383a289c3013c0d084e085ab0d24148846105a90d1e03783470af9107e20d841f14052ffe0718bfd82e6030a58ec36105b91ade58e84c6844b0894061807304dd1a665fe8699055a1ada5fec2af05521a9a5fdc4a109e2174a076c16901d92fe62e48504970b031c0138287085a0e7c09f8b84844b01d411280c282ef138c27c40a7809a029a077c17701de044a162c35905892cf60b18b3d021d2fde06e809697eb2d2c2b44bf387f202440af4bf1886e10e41ed83a097df0f1c1d84bed8b6211425f5c2b708ad2fa615083ae85b3089414242c585360b6215ec2bd00260b125f3c0df012d2f9614a82be97c712cc22c4be18b2a2f7e2ae824a97bb16c42274bdb855e0c825ecc58d075d2f5e09b815c97ab0e5421e42978972)) (q (ReplayFast.packedGroup 6 0x2caa1a3c41d01a20b8405d80b70152016402b8049151a28ec2a08ac515fa083c0ab84f709f2140c5c28347160d150600c800b064a0afa1a3c16d068d147e08f800289fb000c23f8059023e10a2276c23305190f0657682f116010cf602c82e10032002c19e811f057e10a21b4c1d708b10cf60b08059017202dc054811f151a133c197819f071e09cc597432f82c20b4e13a84ce82c302dc05483f90aed03ae546832d0851000e001805912fd000e075821508fe000c00080cf0052058420e421588320da2075c003065e11fc000805500b229fc0b180cf00520b8416980eb05a9080e0b180cf09fa13b40c680eb88320f72001c001027e03ac0a38059000628ea0ffc3f10669000e00180a90016025405b8017169a04f2075c14100b22a82001c32f08fe000402c80a900ae015400580eb000604fc0a0851f05e20f0450e8a9515320254049832903fe080c54e8a97152601bc19e8a75042a16ea28fc059146e054454f416182c60b52001c47f0002000c0758419019e00a402c805507822dec27e84ed031a058c0b08a74878301640a88a3a81d70cbc266800308720fec21e8001028e09d41e286090c2e0f042ce8bc680070cbc001847f0002033c014805900aa2dec27b851f01d629fc54f80ed828203b2075c47f0002033c0148b7b09ee147c02c805506d215040758a748a83033c014805902c60b540a08974800701640a88a3b0002051c0a8854102c611fc067802900b2015c2ba83691582098412e8acf15c60854001457582c6033c16a45418002016402a8a7f142e0da42a041518152002c0a88a248a83051c13a860c865f0cbc0b1841d80aa0164541432f88fe000401482e1017602a402c841d073e0c642a0832f0b7a14142ba45bd819e00a42e4432f817602a4170839f065e133a2bfcbf9087515062a082e1017602a420e839f063211fc00080cf005201645bd84f90a0615d621d895c8a8302ec05482e1083a0e940058541040614fa2a0c0a90016316c120853e883b11fc00080cf0052150420e4553885e133a2a0c5c90a61107620c847f0002033c02c805700aa06340a3841d145e287450b854104ba0984519857f1461150605b813f002e0164000841d143a04f4279c3ef099d107609f80a9001602541fa84cf015204fc0058a2486d310741b4443b828e10ea0d1c06d0346138a23ec02f0877032403f4349828e14ba08cc05900a627f44fb82e31409000608c80010691101617086ac8693014c08d89bc85ab2d9c5bd4001880a046400082e7023629820efc05514f90006170801900160afc08c811b0632077c202834b0232015c024843b00020fd416a83bf18a629b452b8325065a10cc5348a1514aa133c03780c706922544526825d14b50b5602a8a44800310140ef805500020efc52240018876077c20282e118a60c641a580bb0152015c02a804914da295c5228325074a05b4534806f052215d416a8a73094e000452c443b880a014c17589bc880b0164533811b02310ee62a98308865714742d1840482330ee41708019002e002c08c83f507ee0afc19581070875106e27983ae8657005c005810706550eee35f83d70dd10cae02c8053065626dc1798a5c86570bb417289b4823304641dc82e1017602a41cf832b08360eec21dc05900a626ec53282e714bd106e1dc82e1023202ec054839f07f2005c005810687770b8434e8c6d0d7d0d2606785ee82330ee40ef83fb05c2016400c8017001616f420d811908d20d241dd8aff05e22bac62e82be87770b8402c80550d3a0bd453f83bb0d7d106e08c843a87730b4c02a83b908360bb454381df08fa0ee420d82ed0b86150456e45c380ae2b2a20dc05900aa2a0c1dc81df08fa106c1fd85c307761ba45a9864e8b8701642e18a648a830d2c024816d077e179c000c0d1041e15f405384f700022dea20dc41b05c202ec054839f00ae015402485d9083e2b745658a87064a0cb4068820f02da2c342a08a3e8bb3106c17080bb01520e7c02c805700aa012456b8a81158610a4068816d041e0c941968afb147215061a3802709ee2dea20dc05905da150436f841b14ce04645584541879a0f4438043b998a6077c2ec8c5f02320ee402c805500a615022ecc1df07f6314c2e1c119086d11f6029847d137a11f44b382ed14dd16f602c85bd0b86299417a8a628b870bb41758a6a8b7b01640298711136d11f60ef82d308fa0fec17080bb0152016402b805503ae046421b83a5073e129c23285bd05da2b2c5438b15077e118437245bd80b210a4192805900ae01545848ab7158a2a0c5588afd069e08642ed447d87f60b8405d80a900b201540298119086e0e94253847d13f615064e089cd0776106c36f447d80ae0164232805500a60ee44e189df14160efc37243b980a60ee436f841b13a511a6029854118c910a657682f31609107e17382ed15e90d261fd805900aa014c4e689fb083e27041dd86de85a70164029834905a610a463389f888530bb4502434998be11f463341df85c2170c23489b90d9a0d2417582e705da10a40ef8b0f05c20bac17382ed0852133c08c80b90152015c0eb8abb156a2b2c01580cf16f613dc29b8273048a129c58a8461187910a66318af308522bba0efc5c308d226e40ef81190879077e2e1846913721b341a484cf05da0b9c02b8055023210dc0ef8aad14f6) (ReplayFast.packedGroup 6 0xb8402a832d017602a41cf83190052033c2bf8a1880ff0014001800100fe027c215843300aa028c05281671511029602a8a76814710cc02a8a7705ce0b8402a80a314fa01541968a188147033c0148419028e0b5204fc053000a01544a6407f800a3144001800500aa0bac54240098b1a169c2134005800a015c02989e102c2001408f8c4f05c201fc00c800b02c2080c15f83190002000c00280a5067e0f1407480a7058e0024000800302c2001403f80a3014a03540b1833f01d201240d1806f039d0026001800101d205841e2800500fe029419f820305c2006400582bf014e0b1c06a816308320a84024809f041e086405c851d0a6a16e40c681c9001203f407d86488173000c06a831908320cfc2c5837f01721b4c25085bf0b1a2d1205ccbfb0989029e06a8163083201242f386e9021a145c4a880a70a62083c0c784ef0995029605c82e1023e014c0248c610632031c052894e818f015c02989e0814b00bc03480e902c60324052843a817302e41708053065a26ba05cc2e100a626ac19e8347099d028e03f82e10032002c15f82e102c201fc2a08005023e0004074800300ae014c02483190652055c05180c713ba27440b18147019211f4052c5050a06145c05c810d014a0b1c08540c7800200bc0028161023e03346278163042a0d22051c00502a102761f0813c80ff00140b0811f000203a400182e1017602a402b8053009201fc063811901da313c0b180a3073e0c64193809d13b227944d4820f01a6051c23e85030171027617080bb01520e7c193831902c603a40298049051e00cc0f780a5013a02e4281843b135d07be05d80a9073e0c9c02989af017602a41cf831900ae014c024810b13c1028e08f8119189e028c0748419085608dc147803303de09742a941ef82c6014c18c832703de02741a58349135907be02b8053009207bc4eb810b134d07be0b180e900ae014c0698349134607bc4d6425d8152002c600825c846f058c02b805313b227944fa820f01a60efc1a580a6814703a4029823701460b2c086851b0ac60c241dc827f13a50ee602989e884ff015c029827f13c10c2602989ea84ff094c13f40ed8006058400280c7023201fc08f800101da068c1a2823780a6274c02989e900ae014c4f080d302c603a40298049041e143412989ea8347014c4ff40ed8006058400280c7023201fc08f800101d2015c0298049046e273c4ed89ef13ce058c147803301a6083c05c85210346278c13280ed139108de0018161000a031c03f8001068a08dc18483478152002c139853e8613133408c811f01d20b8405d80a900ae014c19b839f08560c244ec89e513ea083c1df89cb02c6034c0534309899a0cdc12ec25d01ea014c4d081550c0a0aa4300423782c2031c2a9820398ae05820f7c16d077e034c10780a6839f0ee405c411982ae01bc0298119064e27fa08cc11905c202ec0548553073d055e034815180a626ba08cc06b00d201b40298119133e09844d2411980d601bc0548053001605446008327139102e628a80b90a11031e002811881730b2c086407f800a058400180010232014c03f84a7141e015c02c846500a603a402b804903ae27844fb89d508c20a3c01981a10bda14f461e407f85c202ec05483a5085e01fa050c0b90152091203fc0b90152133c1398244800b058408f800305c20b9c00281cf00fe0cb4557407f839e058408f8057154a073c001800100520584074807f023e012451680c70142075c551407f839e00140b0811f00060004101807f018e0344510407f85c2318418c811f01d202ec0548aa902ae13dc28980eb00fe07bc515849d08560e9203fc15709f2140c014807f010107be0ab820f09fe13ac11b8a2d00ff03a40ab84f70a262e3c27c8503005201fc0f7814515222aac1328aa68407073c00182e702c2047c55741cf800a000c173800102c20b8462b8163019e00a4074801900161064215830904060afc18c8349039e03ac520420382c603a410185170a6206340a38a348613033c19685c5040703ac57c41cf819e1712002c003000200a40b0811f039e033c101800516f60bac1738057157a03a417084f70a2615c42d98c61058e0b2c18c832906122b1a002c005019e0bac173802901d20b840248af115722dec0d084f709f2318428983290b662c2c163806f09c50016024800505d60b260eb8ada800b058c06780e902ae083c27b84fb0a2614dc2d982cd05960012101c2eb147a033c01482e116f6051c10140a180d202820e7c2eb156502860d080a116b60b1c0bb40a1834201a40638b5b09ee144c29b84e1021a0b2405081ce82c3000c234800100a603d402a816102450cbe0a38141143d05860008161085a1064001832f01d20d1c00182ed16250586001800101ea01540298123077611a417080bb01520e7c0b084ce877702dc0548275033d0cbe1978003077a0eea197c00101ea01540298123000611a400180b70152000420e819f05c202ec197839e88ff16ac2b6441d81d2014c20c842d140e0d1e0b6834b06570efc19580ea821700bc03480e902c610ec06485050a02145c272857d0392042a196c0bb0152002c196839f1802318c267433d8032002c19882be81d705b41df810c8007000c23f8059067a2b6428f84fd0006000423f834700b20b8405d80a9001603ac546839f1802))) (q (q (ReplayFast.packedGroup 6 0x16424884648b771c0426385cd0b1a16ec36386fa8b771c0433b8659098e175c2b785d309e228542f5805700a62d940d581b503b618c411782410d120a3437f84ef04f6094c25089e108f216ea363c4410d8d285602a8970941f01545434a0b82ee0172363c45705421b1c03f83ae940f09cc5cf4a0380b2015c23249ff974a079c35f49f585420d9417f49bb80fe1b4c1e3870085ab0fcc4dd40a384e6028a028c3f305a9000e23080510005278e1f789e293df141c2b284808b83115c34e8c2e8217042c2e049e9881a10e24f3c0e501b127965d884c6891b12345da49e3881210e24efc07100ee0cda4eec07300ee0faa4edc2151411276615d8444802b09d405880b3050a00524ebc923117a0f2448649d5879622a21e0c44108b209d426783f307a606ac1e0893708fa20ba4e8c0250266229a1e9c27507a5273e039807504dd272e03b89ca85ab04d416a4417882e0fa210ec21d044211c24e6c04708ad272e14a8024939311042388475090e0a7c18b413182620f9a4e3c9c5077e27f245cca79077e2b62282c6d9078e1bb2096c12d020606440aa43d387ee133a1e0c3d30a0a0f021e9c8bd121a0f4c4a0450587ae0f5445c4197832e14124e1c3f307c9135e220828685ab0eac1f3416384ee11040f3847105aa04dc1f9816304da08b426b817f05090b5616a809183ce09dc04881bf0415270626984be85ab079c220847508e20d7416a83168f4b04bc13647a380160064029805905860c020fac1f507ae0f2c3d241f58f660f443d140ed81da151c0fa49bb826e0faa056c0ad01560a124dcc435087a102c5d7429385260b6a4dbc395060526d61508004935b0abc4d649b187b62f524d7c7d7036a21122a6c54d03f526b6156889093570a0424784da93530e441c080c2934f0a8418049a5879e207a4d1c3cf07aa1eca4d0c3cf11d9122e2458c390956171c254499f84860e64257488f855e0ab4447497f836a31222bdc57b0b6925d61e38c1c92cf159c276454d8a9a16da2c4c589094915ae11982230ad60a22209c35b0825176e22b845905f6176a2b5c4f10ad5257650180e7018209120aec04102b90b6613782d904d5254611984a0929b047c5d143ad80460eb2472c2a9168923362468387095122fe1fd84dc916f0f2c46645c5879e22fa18ec31d01b7161c2c8409782b2057406d8096888b070422e43cd846613ba1e0c8ff07b2227200ac073002a229a12ec5c504ba0f041e643ad803e0eb42224895914209a22e2c8950b8a22da44ac8e511fa0f4444a48b7916e0f2448c43cd91d60f3444d491b80a6016405480bb07460bfa453c26b04da01d445048a580e601d413648a1848e09240124445848e111425f46cd83ba1b322abc5570495224e13c84de903b03fc126476981ea2f423afc36f00fa0c7a388c03d01251b962a285cc8dbf061c21146cd84f209b21cfc187073d1afe25d82688d5b01f40a5469d888a06e422c44ef89de131a33dcc210b6919061e982ad075d18361578bdc8bdf0f2c48d45ed830e1eda2f3c13905062dac1f344e1879213822edc1d70961176613c8b508a2b145447c45cf879e20322e4c187051917161e583d711410f8e1f184be8b8706d423e45bd871e10e211ec243047916e61c684a88b670f2c40e459d871e12a22c7c03f0135107e0da82af083e0942190c07d064116161ca84a88aff00fc04a4577879e1d7a127c24f0b6d15d612082048ae30f545e7456386a210d22a9c1ab049515061d5813b07cd106e20d84c88a7f0abc29b453d80ca076a29bc0ff0a63093420fc41f0ab51436286893885ab0a5416a411982321372293c3cb0ed1148613481790279147e05f828486eb0dd44ca451d80021aa228dc0010cf511fe23f828c8a330f2c1ea89148a2f2dcc2644515879e239a286c3c7123d14160c880c28a030d9424f44698b2616d214fc29f08d113fe1e583d7114913f6150845689c3302c1d844c583560a8422d447d9362132a234c29508ad10ee1c58434858f0adc163442d81fe10a60c3814e883f164c1da441d986a0ec21e0c3cf07b2224a1dcc0ff030e0ee21ddc0ff077309345fa828c876f035c1be439f851a0dfe5b684c686ef0f541db4363855a2d12004c3c701fe061c0048bee86930adc22d4347871e12c219cc04706710cfe6068bee867b0f2c60b432f87aa305a196c2bb0386116a194c2b705fd0c263c080ff12110b560df845a8597000432042c7837e117215fc3d5078e1ba2143c1bf08b109fe07f8c368293061c0a4425d87a60f541e388a6846f03fc60683b684330f541e38822814f0d940534215883e10a2101c3f1186107be10f8bfe831f0fcc0c7409d82f602720efc02f0875073e1fc837683930fd460c417582ea0a1a0d1c03f0389063e09b83e882c70f9c25e826e82c30d8c11380c282af149c126415186de108208cc4b704d1043e0da81f8821b16142c783ae8217173c26340fd80da01a40da81f901f7151c076cb4b0495033615082fe80b700a402d40c981be0262063c043020d02e61978a29151d029e17583c0814b146408740a383ce081204fc041012501fe03f86c7079e1afa03fc3d507961b7a002cc3b098d000e2308b22800301540018005000231441768a8680030014001805500a6000417389c4800301fc00280030002027c02a82eb150a015408f81df14ee) (ReplayFast.packedGroup 6 0xb944f843a1874227b417982ef13f127b657482f513d90e861d08aea943b0abc1ea8c4a846308c423d84a094370d94252457b8af62c5a50cc97508d311a4611436392f60d8a21dc3db0875033606683ae894f0d5c2534a17855e30744bdc469089d16f61fa85bc874325ec57f4145828a0e8421a42298452049c1344a1588221c62509c27507e604dc04b4a1188822fac1e0424f849e1142114c22903a5283e0da8bec9407229c25c86fe9403153c23a49fb808a2dda2b9c351062d0a46173829082b7056c01e8158852315cc148458188ea082c1ae858093eb0c4409449f38896229a2a6c54d08a11a760f38273041517061b7849e888b170434e8bc1185e11124f0c48916f926fe0ce8b9093630e2c599441382f6104a4bdc2e305e227ea4b5c4770699253e0f58c2f170d25361e58c1c8bfb17f41028477185522fe0f38474914f0c4423a488181be024a253c22d17f9088611084a70489126e24d835d08e9036607380d8839b094c0e6471989b212cc23743618686086c28540d98442036216fc36105bd0bae24284da85c70b8c4f982eb15dd0b8e17182e714011c4e44083d510d51c061398700840f21bc3a680ff0fdd00460088095040d04c61f981308e0f01140834701968205e413446fd832a10da37dc1ab01451be620a80b10185087610e848909551bd617582e313ed1bb65f282bc8dc30fdc0cc89b08dbb044c09146cb87ee26c2360c6c107960f5437046c18d820f3c36543a786de0e9a293c36f084d105e03e80ff029d02e605c8526816302d4058807700e6105a36ccc2903891b3e5c084728d8f26dc0cf43bf943a0efa336c07700ea11d20fec27303fa087c13781790185194e012813b114d0c2e185840707c91936220802103ce09245d28b7116820d7409d83168c87079c139863d8146082c06e809481ef03dc126462d902e0abc404445597be1152193c32701be0d441d0461b8eee03fc47e45fd888e11c22f8c447092211c22f4c491088e130423145e3851211dc61345af83562c822d4c3ef07ee04f22cdc03f17cd03c61f1826e813b079c1368269097603c404e84748af30e3c5c6456389062e521a9c16501aa141a16ec35305b91546155844e828b10d40728436828315440a281411445154650d814715150efe1df8a108a4f284c525814314a50efe52881431491042e08584a486b3193431681b50d9d0a6e5228a71077e299a12cc0ab017e0e82027c35905360b7a026c04d009e09621f3c3ef08120f9a28ec4070ac60f9202ec0d10aa20172282c1ab08f9135602381c488470f2c20d435b86b60c5a1e1c31507c90d16293876085a3011c4e5410d878e04342d6405f8096017a148c34505220b421bec49114050d362208470859f121425541cb890a11c20a4c58d0af104066058bee810309e445f40638cda018c38c86ed078a046c08f86d90b7613242e6858d17de03fc30d8c470df101fe2238ba480c7018c02a80530246060c38c80010d561bb42dd805900a60f3c26485cd0baa16342d580d70db1018e37680f50b76141436c8bef0b2617542648718805f00bc03f802f13761ba2017c0b7015200bc0318081020205240e5819e829316ec349867900ae05240e58c54834312dc25a81a0839712dc25a86f5034304dc5db827509a905de1f9813704ea25320a4c4230b5216bc2cd856f07860a2c129897a820300bc38c4081805e1ba2031c02f0dd200bc38c866709821c4c37a83fb096a018c1df82cf141e16ec02b8055023e046c369896b0a3a0b8433c85f100aa014c02481cb010226fc52180f9020205dc0304081976e3152031c02f0cce12d42dd801700161b4c5db8b31020e016462a861701fe2942017c02f0c7a0d341fd84b50d0a305433f80ff176e17f2017c081069a16ec01780010992175c2b785cd0aaa016402a805300921b7433a85e907fe0ff412581ab029206240d0827b0afa13dc03189c68293015c0298c430519035e1d786c7084d02062dd834d07f612d406b8187029216ec1a683fd005e12d41fd80d702ce06240c3837d182a13242e68555049600c429280810bae15bc000805900aa014c02481a104f615f427b805d138d06860d5805700a606821bec4b507f61bea06bc34d01ae00ba0a4cbb70c11035e2dd84c90bae15bc145828d042205bc25a83fb0b9a149404085d50b5600040298049084e0d0406b857d09ee11f460a803100ba253c08f895281032e6437e402f869a0fec2dd84b50092178c165863905c213242e685d50bae14942d5856f0cda193c1ff83fd0ca61c0413c827b176e17d40c384270a2e035c28485030e0e04940a58149005e190c18c837d09da0202321c64306de2de43314707896e12d41f384cd04d51c065db8b4f0be90d362dd84c90baa16ac02a8053069a0b2c60a80f508460f740c181228d13035c146434d8b7613242ea85ab0b9a16341a686890c910d362dd84c90baa16ac2e6858d00b2014c1a685bb0e0213242ea85ab0dbe17342aa824b0356175c2b784b700ae014c30281a104f209d413581370d851c062dd867f0a3613242ea85ab0b9a1634344c05900a60d3634483ae8343310c1444003869a068400146ff86222e5a37ecbb70bc11bee5db85f88d8f0a841b282fc8d1327d4210467785ce2bc232cc05900a63022318c3d516d117ae08584a08b771c1c02b85bb0dfa)) (q (ReplayFast.packedGroup 6 0x2dc2428c4d09b1028602c805500a6048c18080f505420ddc29886668093012401980bb015202942dd80cd0236047c0508715030a0e8c35d836f14321c2c1648ba0830b2fcc2f386670e1626cc62440a1809200cc05280cd0b7626ec02c8053177e17342c683af05420bfc2dd811f023602ec054805900aa0d941d18b4717e6028445c40cd8b7626ec02c805500a603345df85cd0baa16342d58bef075e03d41508123177a0bf2066c0bb01520164029830306020e8c15082b7075e25ec38540a580aa014c1ed8199024603d4052805f80be199a052c05900a60f2c26485cd0b1a269c1d9405f849a156c2c9805900a60ed2024c6e90066025402b805500920f141ed811b023e13242dd86e70b9a175c2d8856f02160d941b786b300be2fcc37180a10c5e11440d78289130a02944b6405f80b2014c19440498dce131c2e984f114361a92019c0cd009200cc304809501ae017c1dd864e80bf0f1402a8053002e002c0c1805e81af025402a8053002e002c28b8183030e085a02fc107024500ce0248095019a035c1e584c90bae15bc1db85bb0b920f2c26485cd0b1a16ec5f783af00660a842f085bb012a13242eb856f0baa16ac000805900aa014c17f8365084e10841448189030a0fec1fe827b00be07321dbc0cd079613242e6858d00b2014c1ed8be90601012611780cd0092015c02983b7078a076c0d5847d0c9e2c7c211865f077b0a845c343b78016005c083822f016e02a402a80530246067c1a0805300b20c04150842316050d0602c805700a60c0c0ed838b037e1e8a066c049012a185c066834103060eec3334341819a025430b866700aa014c00b800b0772085e08385bb07b6048a066c61700aa014c00b800b045e31ac31a81070cce03fc126855b0a5603341de8122819b185c0c1814f010301e40b540498102127406b80b70152016402a8053002e002c06682170092041c3638122809302540008049078a0f6c26485bb0b9a17542eb81870c6214942d5856f05160a345cc842704fa09ec1a083b6842f033404086bb071a0164029866701fe0ef418140cd8c2e016402980810c020e34181805900a6020430084c70b9a16341c683c50199020610b8b310b76015402980170016041c04081230c2e199c07f83bc842f0f6c1ff4081842e025426485cd0b1a106401780630102061c2fa847d075e30740d582a108ba1842040c63101022eca202c27916f10dde1ea8bc906ed035e06b85f90ce619e431c833d0ce10ffe02c8053136d035e339867901ae0f6c02980550332048c3b4867081af035c1ff811b0cf219c42dd8675080a311c2fc4405865e18e21ffc0d700aa014c09180f50ce219cc2dd83c717de164c2ea84c90cf1035e339811f030616ec33c805900a62efc1e785cd0baa16342d580d70ce10ed64d383b4877b1ba41ed833f0b750df634c84050d35085e02c8053078a0f5418183950b75025604a85bb042e146c02c80530d260c04150867f07aa106a04ac2170a3602543488053072a147210bc51b07fe1a4c28d805900a6085c345837d136a0bfa1bec2170d160254348851b0d062efc2e6858d071a19f44a6867e842f0254348851b0882176a04ac2170d261a0c26385d309e2016402b8053012a0df4347851d15962c141b28461093d0df61be8696812b1a5c3498095079e16ec2048684812b085c341809500b201545898b07077a2a2210bc51b042e0ffe1ed85ba842f025420c86850b761a4c34184c70baa16ac1e781510cfa17342c6867f075e2d1c0c5c2a106ca2d2204ac693012a1a3c34b84c100b2015c0298465087e11dc3458b21188a17aa04ac3fb098e17342c68501012a16ec341818b08ee1a5c26c84df096a146c05d8019042e19f433f8c1d0d160d345e6826507ce0c5a0c5c3cb0cfd025637a850108f60d3c23b83fb0d060ffc342809501a72cf425c8ba8812b131c2ea85ab0b9a160c34b85e501520124005867d0a4e0dbc08580d3045e15f4296818b027e025438c816b060e1d7c31045018d0614041e789f88a03131c2e984f10b9a163428089f993f216ea280c5c10cfa1a1433f83af054214045a449f980b2146c34184c70ba613c42e6858d00a60f6c24f836505fa0a8433f83cb075d1bd61e7868282bb07ac1374045808a057233bc267097d029e0538a050cee2c02053c0a70dea27f237cc38307261be24f8c27304d1271e25f83ab87560ea4012491789ba10dc1f0843486630cc45c14513917e0d745d24253922e24fc49083c7121103ae28980ea839b271c506416d88960794238416b84e6079c10440a582d6094c05281cc82c301d40b0416782ce05b453b49ed820605524e8c82507962062067c029019e2dea4dfc3f5071e236e258833501ba027a17bc1e70699027e19a809f066505261e48b4502920bda3aec36513c51c1e1ae8532894b0dbc25245e7856e2e1a2b0cbc90c81147602c83030a3506de0db81bd0049129e5a187068917236c3ae832f119510ee418873b030e1faa115c12703a608ac1a64145872e0512209c779107a240460b894287c30394253421787ea10ea0e6c21703990276139809c872f0fbc28e42ed85da1582185c397137d08860738220803b0fbc1854015803a00521d0c27513a10bb6620848a802b003400a42e98822179a169c3f305a50b961f0841285c70e8417182ed05d2) (ReplayFast.packedGroup 6 0x12ba104c2090409098e204826309b9146e1eb80028a2f0f441eb88e68a230d345b88507892e0c5a0afc03f0086057a280c1c10372009227bc3b3095112561ea88b68927121c29942df85be12a2246c9a111fd08262bf820889070ad422b438387260e0c06140bf815e02fc0cf447b8482028a1f6c3ab07d911a625c83e4882b02ac057841488cb120c2544399870e0e640614211842201720b0c3f707b605841ff8302888b03fc20e443f84e627fa114c229112d10f61fa843c886f0c54237440b81fe2d4a135c493092a030a031c48505d62de425b84b300c609aa1ffc40d0df90f8611780a2858b08e411f80c282c30fdc162409981ba0262000c00102c10f0e00089c6875700041d541b7800206da1ddc00107c108f6000823c876f000450043b58002253a1d9c00113c10e960008b6085a3000416840d9800203620fec00103f90e860008894871300042464385800211121bec0010741065e000819686f300044e54377800226a21b1c00111410d6e0008c2e86ab00042884225800208920f7c00103dd0d060008b36865300042e340c38002030a181c001070900960008024814312140f380a085cb12145d281e7097612cc0948b4105ca1362050c0a109b10bf605b8ba4859713b411181830eb90b262048ba8858b00044dc42c39776015a15fc4850812015c06b8b79096a072c13283e6814304a405081ca8577000424284a9059e301c38c846f0b8e12cc175428f84820b3a114c3cb114508863068bc4842f0004220831108ea07ac10b89d90755085e0008311088211d40f586ff03f6085c13082bb056a194a10bc0010dfe04e45d4831107e215e45a483930df227840f4847283f7000437f813b17520c441328a0108e62cdc1c9808503fd076e0f386bf117d07664af809b813630b401f845c839f00044f3822112f90736234894c835f1adc611417f82fe099437f41858b1a0ef41d7417f8622229c239844716b105165d484b9020d045e45483cb1139000e001889d0006045c4ea88bc822f000c44e80030ff622f445a8bcf01fe0b4c3a8410787e20c44453826507d1033e44d89ad1175000e001825d019d03ae24284df09b212d45d340cf800603361ee8996815300041d583c30049000e00180d7019e02a41e2811b019902a61f78409015212d45d4814481af0fbc20484b909660f942358056819b033400140cf87de102424284df1756072a066c40900aa265c08b840912d225c44cd899701d2048408f895513c6260406782dd09ee03ac4c940bb84ea2f5a05bc0010a9d02a60008409181e245c02b40a58fea0f2c3f94095892201fa02bc40909b1000e00188b101520294455885d059e12a411783651166227c1e78c13168e15bc1fd88930511000e45980b7012a02a405288ab10ba1a8434f80bb00ae1e9c0f38ba502da0bdc23984bb115a0b14114800500062c8205dc4c70bae15bc2e984f10466088c27683cd131a0de40b281d906c217444aa40b7815221742f4807f0f4e08cc0ea898c815302a445940a591660294054c477090a025445840a5814a12cc05481e908e102a600080a509662e943d3885d1166213426088af08321a8434f86a3015202ec26f840d0186031405b8233079a0254263810b043609f423c85cd0bae141c2be85450ade162c296828d019a0dea001c9930006261a066c47103ba07dc03e818c816f000405486a30176137c20680b68177000405480a509662e943d3885d11661a8c13c8283079a02de06188b1073612a2054c0a509662e943d3885d1166102c26f8279079a22c41c484a8814b02a4052840b171102a6140849909b5029645980010d460294458848505d61364141835509510296000885d0d46131c2eb856f012a11dc26c84db02fe09e40618289045e08cc3d381e702d62e942398089014311241ad4095898e174c278885d0bd6254411787a7014606ac5b287f680c70b94237405f83ba25aa02cc409086d015e13987a680ab12445ab4003851e000a00bc2ad06c5002e03e81fa8003000400b86a9002e0b2c00580170002015416786aa80ab075c00b800b174200043538c110c4a014e12080198df62d92005c001002e02ec054801900160b2c02986a7058230442638b530c4a173407a85ff0b6201540e78bf303320e9202ac6a706fa113a029c017059601265b2803383562e82017c3cf16d1005e00b81ab005e1b4c5b28648802f00bc02b805500a6005c00580330092076c11786050da6041c5b780d68093060c01786d3012a015c26385d70ade0a34117853c806700cc01786d2806731640178649098e02542e685d70aaa15bc126828d01ea060c62386c2805f00bc62c8048805f0164019805f0dc216ec1ea802f00c613242ea85ab0142060c08f8659084d017e02c81ab00be02942e685b1012a012433182330c3a06fc228865e814b13241e5864e80bf0164024822f08fa0f141ea83cb0b760d045814059809208bc019805900a6017c0c1811f033216ec3338c5b0356092c181855b06ca02da02fc05500a6029409180f500bd02960528049045e00cc02b801900160f6c08d8c6b0c6a14f45f981bf0586246a052c033014a00cc0cc8049045e0b3c03140498066025402c80530092060c08f8199060616ec1b2828d0ada02de2d582bf084d01260248033014b1b2c2dd802f00c60286050811b0176)))) (q (q (q (ReplayFast.packedGroup 6 0x101c189846880f7281c2ec80a280bb0dbc085404d809a025402e807b1822032c5a980f702320cbc1cf822f01461ea208cc7590e42028c11785eb0c4a13ba07bc75501fe230a065c74710c60cbc42f407b8fc6200c4038733030e131c2eb856f051a13b411780a30f0d013604a805d000a2c8415882af054a071c26385d30b9613c42af804d023230440d881d5042208e426385d70ade17542d585d309e217342aa852501ee0e7c0c38b99169e13a427384e504fa09ec27585230256052c03d80cb0636142c2e0834f084908e639183e10ec9084660884c70b9a155447d87610d921edc07b80a309ca08bc2f5810b09de0dcc13e836083ab21a443683e10f35046626385d70ade1f944088735030e0a3411780a3023213b431a41c780ba025400282af10961d0c428818710a614641d3405d812a01740e38c11098e175c2b781d509160b3c1178241051a1eb40c3872083ab11ec3cc41c78fc6200c39984c70baa175c2d5856f10160a2c1e787fe80bb025411c800505560abc1588c11093a184414484c70b96175c2af856f00ca2554147805d038e075412a8211131901760328955093a261c29e805d04820a342f68722851f11ec3cd42898f2a0a3c42a4239800a0abc31c88110fca1cd4242818713ca12a44c0827902ea2de204ac6050512001411c82af0c22131c2e984f10606025413981e70bfa242a11cc2390513131c002828900060d646088b530856232c460830301ae10241318273013a144c1858224885703fc3a9872107de2ee21acc7fd0ffe0f6c1e5899685130ab446586b10ffa230460883ef01ae0ba43d48513058a028a11cc4c7000a175c15782ab000615bc181835903ce09cc051822f04720a2413c81db087e27c4235849b04c610aa1acc8710d02219c1f780d708120ba418585e917490c0e5908ba10906304431083590f6a0fbc20482e907b60c2c21a85e906060a0426f44838ba613c43f28819102a1e2440783cd0906254230ec4850b09181623d86050c9e187415f8c110f55193e40582bf1001181623d864f072a1814002896306362652327c0030556001231ec3d90c79192620783130e3118f61558c4a8c7320e440c8a1d10151886608860996a61efc07f872c8b9f304441742179852085a173c3db0b9d07ee22482e682ff16dc22940a98c1202a20a2c1fb02fe05122b0c3d50ac107f606e81fc842b085400241198c42201a04ec1e7013a046231ac78d0f0e28743c443e187c21292317c779065e2402312c27908ee10fa310c835143a205230ecc110f61185e60888188c230aac001460d8f721e3c40e87268c1301cc03b83e88c0b026406484b088370f5c154841a8c030f443e04493888211d4249834c85670ae4159837c886f174c27885cd0b0610da2ffc7bb103a1ca2190c4850699036e06d83208bf3209c1ec87f6852309cc0f382908beb190c020869c886f16b42e0830708ee2f32177cc290bd1050e0a18b8b05dd02860f38437014117be0f480c28bd3126424b80c2840300fc10045e58f7a1f0c1e387ce8b03160446c450d8a1a240a202c9390ef6061c442428b8dbe061c1fd8405051516061e388d0823f0fbc20489e3023e10d228fc7770ece0f1c3b6451786ee2cd2283c485180e0e0c2c0424591d6241c166889a819f0914067411d923e240c5f789388053047401442958a220a545b844ff8f7a232403e876689b315cc25444378966072a219c17309b90c5e238847308920c5a098c411026100f6321803d0d3910ae31e847508e2004c28343b7871a2cec121809e85930b2433640b7804a0c541db40a7814e01d405b843700490ca62428c0705d613642548329059d0fae27f8516877f0f2c48942c989722772083c40901ae0b240838b6a850b075c167426984d20a14137c26902f209ba0c0c42b086606041bb42ef85de000a187c3b30b010bd609b83f307520c541f540c18182147a179c3dd0286000a122c24512060aa415688dc848b0aac15688c8817b02f4055824485e31b0436b8705078e1baa173c30f08e9085615582ad0f5100a615e8028828708544ed4141877e2674173814112ae0bc40a18a4685e3293c1738a5085df0bc417a82f305de281217ac9f705ea2bc2178caf5161e0bc450443a383522c745e640a788e211cc03b80b68053029c00140278052009c4ab4215842a2ca2171c39d05c5039607283a28bc70db42f0414986da0aa40a445e185520b340a445db90d60f2c43a45d1854230ea2e7c3951795171e166899080b30fbc02c45c580ea01c410540a5814a0f5c1e8880c8a771714461451791d20f4444c425781aa14ea114c5170451042613e810904ad160611e84ac8aef0e64258448388ee10244494263896e098a05dc3f30175076e13981da8887110c24142918b0211c2025c04b141507f603881fc805b00b414843b580ea0ed21d0c8a507410d161a283d50aed16ee472890e8b672be458382e7141915fe57289eb05ce2b82131c4bd04c60f9a08bc11707a20f5c476457d8bae15bc2e984f10466178c4a8422585060a0411242d9826e0b62100c20117ed14662be851910a115f61ea857c8af315fc2bc88108aff0f542e7457d879e213a2bcc3d50b65153e48083cb1239083e19484d880bb083c02e452d934a20c228cc3cb10ad123624683d50bdd145628c85148a3b067406144af8732) (ReplayFast.packedGroup 6 0x221c107877f129224cc0ab824d0ab615542c9856707620f141488183030e016449e4291841e1dfc443841709da237c0a2894684e30fcc5dc421994222722107c2d3126508061b88538816f04ec05b41ef8066092a0e2c4ed0f1d06963f4883504661e320aac2190f21052e01c8458828707fc28b8414825b11040b181e708ba0a4445385f481f703ec58c40e7868a147a046c78308fa1d02031c36304e1011e2c088c8804f009c5bd404388820da201cc14300720e3404685e700c500e609680630072011c009814300860e5423281a4808704b40318043007e02ec0a181e90026052c01c8047035601d40738563060a0f140d28365073204bc0aa81831256109c2d38555049620ba0d2c2df05fd052e07382ba825b050c0d28075170e0d6c0a5859b03d204b41cc414b82862e1c0d280750566050c03a81a5170e0d6c13284a9090e12c410081ef13d9050e1e9823502860f042208be50575050e11a81a500c613540ac81a3002600e405d80e70ac6000c1ee814281cf11b426c4063834a0712011c485180e0aec1678b9d01ce0d440118063039612cc10782ea80c7052c1aa402385762e741a882cf01ce12142b983170046004c14f8355038a0a0c026827500c50aa65e984bb117d0a4e15b83c0847306a416e8293066503ce13980f708820bdc0f3832d03f60e841b1822d17a61c0411c80f31381045e08b89d6854b007c00781c4854723441e48890853b0f541d340db91ca0aa406d428f96ea013c16d829d07c90a2615081ab08b909be1ce8afe84d3110459e4255920e03fc3bf42198f7a03fc39540af815e0c341c0809e84230ab43fe4203855615ec2a84135826a113a0fec03f1101079633d8452826b04d42da419b906e086440b419391a20b3446f418b892a14ea0acc0430389054e0f28050826b164c320401d87ea277400e80c282570fdc0cc8b548207003c09a8103012d04a60c9819b02a6307c03b830d061d02361fc808d067103061c5843c815305ac0eb869c813b08d4029405187e6014405440958266040c0ac408f8bd210fa030c21106f9014e04a8053013a018404784c716ca06ac04480c102522d4c07f8c110f6904a62e984f10255030604a809d00c22d940d58089098e17342aa8c1100a617fa047c4c718222d942e685d3035616c427880890e521c945e180d280c3023c02984c7013a025406081291056131c2eb856f0b96165c2e984f106322c840d580890fce1954328878b079a254411184ed04f609f41a180d5030e0d4c2c585a30aca0dec201848100c2206a09ec249036d04a62ea85ab0ba613c4083812902571744069c31107e22d2410189df06ca037c24f847701a62854239840f0bdd04a63f688351042061c1e780050316109a060c053098e174c27880950e621cdc2fb873d01ee1c74111818b0009023e0608c11013a02540948b21035604ac3cb808984e6079c34e808f011207ec0388363074209bc11285e9061a11ca095c09507e230445a9800501fe0a844ef80f70f2904a604a871f0bf603dc3a240c180a6027404a87db0c761f84060878501ee1f72060c2330fba1cbc083839f0fbd02760298095013a30445b281ab0c1202c613981e701461a740fd8071011e0d8c1d080c103f90276423866f0fe2027409e8792813b131c2e984f10b9a16c42e7822307e20c441b28bc30665014e04a812b00a609cc0f3809d02520a0c140830d0a0d014e09580b100a620ba00cc22f003102c612a812b0162025212ac09502560fd45dc423983ce09a20eac81d0e9104ae04a812b03aa08e40e384c7000609541ec860084ab02540a285d70ade17542d587c50e4a0a2c3cf4239812a04ac0ea8145090a16e460884c70baa0dfc2d585f90fce209c1458736828b301c2428b3d097212cc0a282ea83ab04ac04a84850b3904ae04a812b071a07544da8b48842307ac1d0412b8256131c2e682110fa21efc396832f0f25084630b8c33000504ae04a812b03ab131c2e685550b9e1efc396881d0f25071e24285b882f306d422240b187e202c407b413d81ee20ba095c311137d03de18888bf03b612e40a240958b5e0132030c3d10bbd01360308ba1009a20140308ba1009a1d5c467833d1189018607b812b1742013409e809500c20cf428a890511f2304c26481870ade17542d5828b0a4e18ba030cba1009a025409e812b01ee30fc3be8c1508fa1dd45df85d309e217342c68031187e1d8c47283af01f20a8c030414b88220a0c5bc40618eea018431784a5046608bc051872680c3000c307861305ca1c9c0d6806509c6255427c806081ef2e84026813d012a03da095cba1009a025448a876b103e0cbc4734095829605e45d0804d038e0cf4478813d174201340a581d502320dfc1318ba1009a131c2e984f10b9a15540958095059618320eac14b02f2071c19e8ba1009a046415f88f0838f2e840268b5301fe239a0bccba1009a04f44208179107a2e8402684c706fe174c41484f104c60254165878e82f30afc414414b827a01345d0877d009a2e84263837f0ba61dbc27882bf04c61de404a82cb0e4d04f65d0804d0e961fac43585db182d04ae2a7841281ef20c421d852d01ee0e9c41e4119920a102c42040f79062204c21d852d0c622ecc1fd827916f22102065c2cd15d5025634e864317a6281c05181fd001e05e409e85a90a26)) (q (ReplayFast.packedGroup 6 0x12c13888608097014c0e6827110cd00c6017805300c21e741388872805f014c0308031000a2c841bf82af035603b426385cb0baa157c2d5804b16a603d407487950c5218ac4d187b30f6a042462381831766149c0178427051a09ec1fe820081d309c408288f680971e24138880e806303a404e818b0996175c2b785d50b5617342c6855505c2014c03081070f5a189c3d487870ae2062412583af006203e40d882a700ca012c3d5817712a5041e02985af020b079c13a80a30d3a01ec2e2822f01ba022c12484ef00c609e43d240e9813a014c03087b104e2235a05ac16d04ee0fcc0a9815f00a10186030848d0b86018424680b5005220943a08819177e17342c68c1d046a202a030cc110af2018407480ef813a2002074c221101d01862bc8053046a01843f182210fc9018607485790996174c2788053046a0fcc2eb856f0baa16ac03081c301d6301c1fd8411081e10841b2823d180501861e6822309da09e41b781830c8e311c13a82f5020a0182074cc11005102d609f8052816720f440f88130bc6201203ac07500ee02cc05a86ce81c31d6c432818711b10366444893f08521e0206bc47708e102e6206843313d102de1c480c309b6087c25640af97c20eba04fcb4b03dd02561eb8c4a804f30a4013409387ea02ba046c275012900ae0e18844800f00ac003405f83ba2c6202dc0f5142501662208c29117e058c16880f30c9900a6014883880ab0244079402980aa20c426b802880ab00a441b84c7164217340d585b10112200c61180ec805320dc014805500a620c202ac83900aa015c41a81a5098e174c27884a108ee09a4413405788820a1422c405580521ce43c688031742163c03e89628083131c2e685d30a8a13c401ccb1900be2542014c029106a010441c832100722e82020c839005220d432e8831000a209c04e83f301d6068417489ab090a200c207823d095e1842014c13f005220cc3c686570cb6131c2e985d709e215bc3f4823112a20f3411184ed08f2059412b402990721974176802910621fa404e88030fbe1e3422f86570cb620d40d283cd021617ac13d827d06ce0dcc4f74029907217c40ee878d005200cc41a87e916321b9426340298cba0bb441c4027837604b200ec01d0812015200ec01d13c601641ed8027057e041c12c402780ae00744f18c0f0082303c02b801d13c603641f7805907b60a3c04680930812035c01484b509a60f941f3832701de027c0018121020e10645f882bd018a15fc2d9816f004e299c56c8ab1147627f40a3805a804f0d2c20185a109f6009c4de80e91389027e1ed85e907222f92014c0d7013e098c6078057003a278c06c805907b60fbc0498409045a030c1bb80c501c2037c2a0816b022600a414b84be805b1e443de85370e5500a6046801d0812137413c89e301ae098c1f7805907b60a3c1b283c50832000c15e85b3005205041f1802d1302051c4b1402d937a298414d8a67005a29a2014c167016e00a40268053035611f439d40b78b42168c27d8535004e06344e9409f811a007462340298052059c14d8400812710241f7835106ae0b0a046c01d0236016202bc40901ae015c26f84b507ce0994238401d981e102400e84dd09be12d41f38171033a17a200ec19d181e00741dd811e803b05cc0468281003900a610382550ad6055200ec3ef0812015c25a83e5009e303c061801d074a0e5c1ed8028811b1024046805709be12d41f38265069902360ce819505dd018e2f482fc8087273422c404187360e2201dc03b071e12c4120804101c600ec1fa8441071e133c614845713b212a409482b509ee236c0b9817100850106220803b07ea0e3c61485bd0082090422b89d90952090c15a8b9d09ee0d04508817b11b6010e236806280830d1c01dc04309620e6c2208457174206ac1678b3f183600ec1fb83ef085e10c41988041094e045c05c808c8083110422b829709260b3c261867680771104267803b08ea097c0218b3f18360b3c14b84c3097d00ee021844108ae2cfc37640018002051410b400180020fc418882c9140627cc4fa847508e602dc09c84b909120ecc1c183e5010a050a000c31107e20b4c267825f04c20fa45cb84b5075201040ff8337071e0e341c9817513f60b0401d82ff000205f41ee812280830fc413582d3099e09841f48b9707520b5c01a82f70126027c020838f071a0bca17fcb9709722cf217bc0dd072612c216bc35f076e0b5a175c88b1282061c3c1426b84e62d3203fc26b00fd06260c48689084d070e1758821102a2e1c15084228377110445f81bb0386193418a802485d720ac41e82d300a50b7e5938b8685bb11fc36f42cb8eda0b343a740ed902223f407687b7059623e409682db83562d92076c86911fa204416d88fb04660b740768c1111f10b7623b85ea81db0d340ee8ba1035603b216dc81111fa07b447f8485059623e422084a9179a115c1928022859723bc4bf87b711fa09c4029422d8812015c11684dc85672b2458884611601003e007824917a6024a074c0e90655066e2bc819a841b00cc23e415384ee0834102808b02a50ac64848889108a1e041dc893e85230f242ef425586122112107c887041e1dfc14889070562095449e42b1852209cc279893284ab210c12a881d0772156c117852b02d601e4214429190861f54107890704aa) (ReplayFast.packedGroup 6 0x11c2598817104619ac014810317422e1c1c28beb037207041508809021a2f641b783070b4e20b421083fb01f1040e411820f07ba0e8c2e387f8813f027c02b883e813f205c4118029096612142378307013e1fe40e38b9d101218b41b2831d12e902c650384d3174901b607f833e808f01b405885e5008e14340cd82f1189206ac25984b70146079c3808513058902c603680470a1a25fc0cd4047808e01960df8be2808f2e840d5806d04ba12cc5c38beb05420414023810301dd011e0cd806d00ca094c023836f04ba0b8412580b10ab200641e38587034213fc191410580da019412e84b317d62e1c15082f1070a0084129819b01da220c3e7853701f61ddc0ee81a10a2101b60cd802f00921452032c4c104ba019417883c5096612145ce82bb038e08741c38399009e0c04299828300d9040e1e38876808f062c023410185c2006207ec14b043103e609d83ec81e721dc0c3891881df21bc0778ba103562d943f240ef90e221bc435802f003a219a06bc3dd05c503561ec80ec804f0a144864007804e001a058c7c31242248c488801d123202c43b6818709da159c2aa824b035606d45d0891e816309d43e1892101aa247c41181b5122204dc05840d5924209d43e18823122204dc01980b184662d7c36680fa815f0aac10840a1903a03fc270409f855a04d200cc0910032008c49a80910032008c04f8003105a24bc47a861d1252071c46a80a112220abc3e583c7036a079204fc003119a03a415d407b80fa10b202ec48f047612aa018c8f108161dba011c03100460174163800280bb008c00181c7013a24b2018c0230062000c0e3805c8063008c2f38002804700c4001807b013e00ec011409f80f630a45d081ab10562e1c23e88f305420a541ea853101fe07a449381610ee101ee02e84850b0a008a02ec82b0f923044496403189ae0284496887d06fe041a00cc09f09ae024404f807b00be000c00c80310b5e014c13b8c05025605841b2810b045e078c102403190f62d941bf81ab01120414026401980be00c449280af11a6006402e40af85b6022203dc091013e017c43f80af0356135c49781e7014608bc05885b70b6215bc2df807b094212ec06b40b18112235461188f4815f092c26b892f0ab21694228409f80be027c459887f015e03543e580b1069903a62208b8717d614ca06ac87f01aa11045b88b8717d61c1a06ac7cb0163077401980fa815f1f2c02f897f125d027e02f809f014f3044024887b10b2009c1198c110dde2d942778b53098e17ac08581ad043609f407a85cd0bae0d0c2a2856f09da060c06a850f0a12150c28181e1175a01e40a381df0ede017413a8b931249027e02f809f00921f1a04fc09d0f5606bc3da405f905a1f9c02f82330f16135c414809d1002206c0e6880e80bf20b426385cd0b1a15142f584770fce017c41480ef10362534407405f9742135c1a681ab00be1e2a048c937105e0244498803311ee0efc23e4091812230443e640918122135c4984091812223da04ac45708b20a840d580ae812324dc04e88d7039a244a037c26104b60602036c41109bd01ae080825080d30a24298406190121cfc03e8790804f018401385cd098d019e04480b080b7154c026402780ce01bc013805b0d5e03dc362805b80de009c030806d00d2016c04e86f080d301ac29280690d6a19140a682710c0501b6013806d089a025435a406d80d61494034809100b619540a6860a80b7019c07b4027813e2e840d580e9014e01ac03480270a8a01b45d681ab03e608bc2aa8525038203cc32286b5029a094402d860281e706e40e0806b0a4a019c03480f30de6199418883ab029a0b5430a40f380d61104292802700d200ec22b82cf052603cc5cc814d005103ce000860a81d3027c22085450a4a009c034806d0d5e18ac5d681f30da208bc01d80ed08ae2e6416782930c0d027e2a2806900da027c079809f0a8a009c030806900da029c0878bad0c8a195400081c2814f189c30f806b0a4a01a40a682350be5027e2a2802700d201b431986b9175a1bc4000870880df160c2a2802700de01a403680a701d2027c5d08633175a07dc384831f045e0d94601870e813f15542a281ab013e092c30f40e9863203e40d580e881f301845d0804d04e21bc2074c3190aaa092c033866103761952053c58300c2029c074802e81e718ac087864a81d31b6c00e86c4814f01bc0348bda813f01a403681f8804f18fc034806d004e188c07e868d013e151c01981f8804f019c053868d02c603cc0138686814f018402982710d0d025601386b880c31a5404a871700c21864034806d01d218dc5d6854b0a56029a074c6f7012a1c5c033806f00d203a429485870e3603dc00e86bd17361c0a074c0610c32029e0358069014d025637b80610c321a5404a87031732000435e85290b0e01bc034831f06ca2e7438d4095812a1bda053c6d5029a19a204ac01d0e350186030863704e21bda030c2350dee07b413a806700d601bc03683f3026e25dc4b9831308da07a40f581970206056c053404b97a6079c124826d0506018a017c09d009603b4017888f012a000a025c02f0006158404e8061009603a407c81ab16ca1ff207cc47b0f5103a6025802f013a2234463839d06e9012e31e8031800600be0178031013a01840258799039a1e6a025c09d00a6))) (q (q (ReplayFast.packedGroup 6 0xbc5d080470062010428a83f3009609d40028013008a00dc006800702ee0c12003c4470922001a006c00301ae06a45b1818e800f09d41f9803702b6003423181d1165e05dc08a819712f2262c4cc8953130625bc19d821301a205a4003404b846a012c0398133026e00140238501170e0a641338294809704dc5d08235008f0044017801911e2106c469404183ce09d4023820b02d608fc0de8041055201dc025404183ce09d4023820b037a05ac11f80730081011e13a8071010e022c0258041826604bc0314031800a0ca2016c47d0385009e1eb80d480230f4c00e8101005a014c0028027039200440498041045200c4209404187ea12141c78b5d0172090c05b402d805a110401d801d0062070c1f584c90b9a01744794031802200740028019098e17342aa803107ae01042be878b182e1c92020c1d50fcd00c600e8011000a03bc2be87b4805b179c013c04d0356004400e8023005a00ec01580270fcd00b6029882880470b6c026401b8036003436c4017875e03ba008c4d700a600744148053003a00c2002c0b10082004400e8017000a00ec5d0802d00550016008801d002e001402f802a800b004424285850966121423783070022005c0208023000a000c1e980530e76201440f80db0f1d0106008801d002e20b2011c0170022008c00e882c8047004400b801d0046027441440238022001400b803b0056007401184d7005b1f9c0d5802780821e2a011c45d0542108c40d4017800a00442598023002e2c6c013820d078a146c06082b7069217744d840278022005c011801d013a243c008801d000a008c00b809d0796305c028401780460014008801d002e0f5c00c40178046004401380170a0a0132013c02700460014008801d08fa13242e6858d005a234c2dd8018805b06d411087aa804f008c0088005003a04045d081ab0a3611f2011c0231742004400e81010022008c01d8027037e06ac260820f000a2e1c15083d3094e026c02380ff12ae00b413f807d0545011e3b687810eb60b2c0a4874e804f00441fa80231852009c26884970932013c0238438809f008c008801d009e0b7c5b8404f80220fd40138499004630a41bb83ff163612cc221804306ee07ac03781110049009e0088023003a2f3416f8011003a2444259847103d2008c5e6830d185200440138047832a1472013c023179a0c34259847103ba004426b83f5063230a401d801d0982083c002841913d210e406183fb018a009c1488018804f16642cf85450aaa15bc27a885b126a1f2c43f881d163204242768bad036614ba011c0270046033c15e898e8047008c260820f004e000c166801107ea08e44c940238022007448840058022007447a80230022001401d80ef174206ac01cc4c70b9a174c2a284f116ca1e2401c802a80470194002c011003a001447a401787ee2c92002c011003a23c401184c90b9a005c0088053004e0fdc5928003042a283c057800480470044011805307ee2c9401381f518220292013c011003a0402011c011003a23c200bc011003a02744784011802200bc00b8027004603e44784023808e004400b84c90b9a1554011802f004e092c0d5804d034223c2013c0110046011c1064023808e004400b84c901da00bc259881300ae00ac01187fd01f2203a011c4fd086d005e008802f008e13040278023093a13242e985d509e216ac00b8027005220ec3f588050b8212940a88527016611dc117823307f6060c21d8019016a1e3a013c011008e13242e68555009e016c0d080268047004401780470046070c014805710521fac26485d50bae16ac2b781a105161cea011c047002200bc02784c90b9a15542c680170046068402d402391a616ec011405d8aaa16341d784c50495014611a876e809f03e4013c04700320b840664017808e004426481850b99004600b80f9008e004407688d9004e285c49c40278022040c0764011802e027c260820f096612d40798051009e1b5c46480271206080c001806d035606d43de824100ba14f42bb812703a602ac098801080db03bc04f8017008e092c2ad8555034216ac2b3828b0ecd013e04f80470966025403680f300a2005c26084b3096e12140e5846f009e0c4c065899f059e0d5420880eb16f2133411240cb8982083c02383dd057a000c0678aeb0406064a036c0f3013e014400b84c1041e011c259848508de013c03683dd057a000c06780ca80db12cc242846f0626072c25a899f059e2e74442835506ca0024098877a80a303cc04f8017008e014408280b1034201b446e87af02f21d6a036ca1900da1dea082c09f120602c44bf87bc816312cc25b80b080a32e1c260804702062324484836f020a2e840dc822b09660a1c00b820f0572265c17c82fb0566134402884ff03b104161ee8245074609ba081c3bd008e0ebc2ca855d03de027a079c09f002e011c47581030dd612cc25a80f3124212142378313059e08f411b81310ed903ce1d788d1096a16442c685870b4e16b40a88527060e0fec4e180f30ed9005e00b89108207234415082af170e247a00bc01711e9009e0138458802f24a400b84c1041e006446a836b0bc1005e47a8911002e24bc02384c1041e12cc5f583dd0746171c00c4017802e006204fc0291046205c04f883f1432202441680f9896612d459e84d11751027e04f802b0982) (ReplayFast.packedGroup 6 0x9600d8041000a027c04e8073012d001626b801b008200740008c490356028c01e822f015625a400280b300e612941b785bf0b1216c40c38c230041008e0068013812209cc0f381db04da09cc04c84ce801b02a400680ad0046079c03a827300aa028c104803f002607ec1b18025011e2f4a02ac0a90046135c00081f1003a019c02880570a7e0172006c02303ce09cc0ed843f04da0d7405081e704e609b403a800d0162079c21f81db06ba09cc02a8b2d008e0822006c1e713e2076c041800d06c502860b58b2d047e02c402a409380420abc049409580de02cc20f80ee8117009c023833280e7028407f809280cb02f402b405f8036017a021c0430082022a021c0a500ca0254039813f002a02e4021404d8052013401540c597420002061c1b50001000e0018000805b00b403640bd802203fc028400b8a92002a055c22f04820302017c02f010b006c008407f80620042017c01d008a00a40c380c3017a01240558011004e00c400c80470056023c058802f046612e403f847508de089c0f585e9039e00940428334817b01140148187003a012404e86ad0a5615b400880310179030e014801d009204940088031005608cc00c809d00c20dbc003c007131203244ad4019804e011c00c40bd89da00aa00cc3e9003102c609c801881330f7c00c408f8276006203fc3a9003101565bf807e809730a402a401d802200c40158019003a012a026c36f0139001e01880bd008a018403d81870132001c4ae8a26809709cc0f3804b01461a742e280dd0162013404785e905021924061404d85060132058c04b04e2028c11780510022016402b83b900c5012e06280b1019a19b445f804b062a04f2066c1e704e612ec22489cf01990316067849d0189033e24e807503ce12ec22480cd968204ec0db40c580ea22fc18a8bb907be04f45e94097813a025c062805d049a00c42aa8967012902ee20880188123079c1398575019a0b9406682790356024400880630aae09c405d40cd84e613cc00c4005800a186a000c0050001018600280608197001406c40c5800a0382060c005056102ee00282ea8173001412a40b7800a26ba05ac005061102ce0028206815f001459c40ab800a19aa053c00511050296002888881430014464409f800a1eba04ec0051011025e0028864812b00144704093800a1d6a046c0050eed022e0028780810f0014395407b800a1fba03bc0050f7901ce00287d680e300143e7406f800a1e82036c0050fb10196002893e80c70014445405f800a252a02ec00511c5016e002892280b300144a04057800a2432029c0050e9901460028782809f00143e14049800a1e42022c0050e7d00860028766802b00144844011800a2122006c315003100160228049000a00544828021002209d460283f7000a00540cc808d001a24c2010c021000a00542b8893a804300440278005002a09d40108183032218c41fd8931176e12f416c402181ea0082027c015000a24ea022c045000a206426485cd002a0614420404d827209b2025c273117e079c078404786220062017c3e500310056029801507e6006200ac02f0332023400280150032003613a813705ea00340234045800a2742000c945008a240c41f80ff110a006c49c800111ba14dc0ab84290636002448f404382ae01ea000c01b003224e4000870d01ee010a023c15b0049010e021804580821dea021c419027e1014481883f01fe250c20c87d3110a04742b484ec808309d42338018806f00dc43b4039970e0a842984037800a21e2016c1b5049d009e1f88018804709c400c4021988e006200dc01d0033006c00c8021008224da00cc82d004e24bc3e581b50046235400c82ab08a9009e26b87cb004e24d443f82330046235400c836d05c200841e98441073a0da44c440278042015c22080fc804708d4010c019003624443b98021014223d2010c01b1059007e0eb896480070ab4001401b800a024200bc4770945004e225801f03d6091c00688a70a410046029800502321df2003c0e3033d001600380130022005c0098011000e014c002803100360f5438989010ec6204c1cf8b65046606ac04487b88037001c02980050026004426485cd0aaa006c04481bd03ce09cc0d581fb074209e4125843b13ca1faa00dc0130022001c02984c90bae15bc2e984f10b9a163400280310826008400d87630e4e0ebc05382a101a50086029843b038a1faa00dc01b065e03bc27687b880370cbc0c380ee800b004c0038011000a0ca40298023102600ac402843b0539005e029802901da102c3ba4013802607ac003800508820eb445381b90099004e0088057088200146148013069a2dc424b8ba10086115c14f81ab054201641b183c301d2097426485cd0b1a005c1d780388027004c008825d0199004e6148441000a0b8402183b504920f0c00c400d848e0572003c23500960044018804104ea001400381ab0036069c00684410382004c01b8021008a0de414a8bcd03ba006423b8027005a132c2e685d30a8a13c4612886108fa2c643c34045970e003201bc0050082001c00d804b04ea069c00684410382004c1b184bf02020a5a009c2f506c60f0a006c04b04ea001c0d380410346056405d8046800f012c008802f008209d45d0804707e6145426485cd0b1a001c04b80f5182a0ec440940078022)) (q (ReplayFast.packedGroup 4 0xa8407f8005008e009c045824d066e037c2ad80790b2605340a783b1024a060c1e282a90032003c01a871101761b72008c009002206ac02b8005011200f403b401180220024020802100ae092c2aa801b0ace17240764011801208bc11980770146135c0d58c4900010026020804500f6010400e802f00920fec119801100120214014819b05b900260c3801b0051000e01880110082000c01880570a6e0142001c041002600240018017006201b200bc01700fe00c402d80bd00a200e41e380c30889000e0018008802f00c402c4003854200ec1738002801300c402b4007808e1104013845b01160cdc02081fc800b006c020800500620024024802b00f60184014804d0466001a004c0250036010400280430012029c0468071046600fc005c00b049500260028043004a01041b78009010e014c00b8001036a092c2ae809302fd005e1198ba10356092c07d855903ba13c400b834c807f06ac01ec1b501890026012800500860dbc01e806f009e002403b403d800a010c0128041007a00040da8055007d010e00d80310085015603e82330a9900fe04a8000807b009403e801b00820014018809b007a029401b836f12be0e745c382fb01de0f1c4b0403d8882006c02080050136009403e8031030e010c4ac836f04660da405f80e51311) (q (ReplayFast.packedGroup 3 0x40018007016e010405a800b002900260208007000602d400a80090017107402f8252801301040038003016a01a400a40078016003c00480410166014c0778063000a01bc29b82a1006e006c00380a7000206d4035400f8016018c00280271771002e0078023002e010400582a5018e003c032806d0466007a005c013001e0044004804100a201b429b82330542002c003805c802f2e840208009001e0004032802c8027003c0048013006600040da806c8027008c007c00500220104004800f0036039c009824b1892156c000859300962fa40034013800a06ac044808712fe0312007c0090022010407f853702ae) (ReplayFast.packedGroup 1 0x18007005600040f680410006001c05a8157015e00340028b1b0182032c11780808003000c003802b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17855 : (runProg 6 (evenMask 217) (s17855,get4 s17855 0) p17855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u53 := (R u117 Z2719 117)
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
  have u122 := (R (R u61 (R Z5947 u52 52) 61) u116 116)
  have u92 := (R (R u61 (R (R Z6563 u28 28) u52 52) 61) u116 116)
  have u91 := (R u92 (R u84 (R u76 Z1428 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s17855 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5365 u45 45) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,Z6874,Z1114,Z1114⟩,(R (R Z2424 u45 45) u63 63),Z4078⟩,⟨⟨Z270,(R Z5632 u96 96),Z270,Z270⟩,⟨(R u93 Z1594 93),Z7274,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2851 u53 53) u63 63),(R (R Z4432 u96 96) u106 106)⟩,⟨⟨Z460,(R Z5776 u106 106),Z460,Z460⟩,⟨(R Z1868 u116 116),(R (R Z7825 u52 52) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3372,(R Z4666 u124 124)⟩,⟨⟨Z754,(R (R u61 (R Z6343 u52 52) 61) u116 116),Z754,Z754⟩,Z2058,Z3668,(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5387 u90 90) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1165 71),Z6935,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2475 u46 46) u64 64),(R Z4202 u96 96)⟩,⟨⟨(R u7 Z314 7),(R Z5673 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1712,(R (R Z7381 u52 52) u116 116),Z1712,Z1712⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4483 u45 45)⟩,⟨⟨(R u92 (R u76 Z592 76) 92),(R (R Z5814 u107 107) u124 124),(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,(R (R Z1949 u46 46) u54 54),Z3443,Z4926⟩,⟨⟨(R u1 Z814 1),Z6716,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2079,Z3753,(R (R Z5245 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5407 u63 63) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1221 84),(R (R Z7034 u52 52) u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 (R u117 Z2538 117) 121),(R Z4266 u90 90)⟩,⟨⟨(R u71 Z332 71),(R (R Z5709 u45 45) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1762 u106 106),Z7613,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z3055 121),(R (R Z4556 u106 106) u107 107)⟩,⟨⟨Z653,(R (R Z5852 u63 63) u124 124),Z653,Z653⟩,(R u7 Z1986 7),Z3519,(R (R Z4951 u63 63) u90 90)⟩,⟨⟨(R u84 Z906 84),Z6757,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z2210 u41 41) u59 59),Z3828,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5600 u45 45) u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1481 93),(R (R Z7150 u52 52) u116 116),(R u93 Z1481 93),(R u93 Z1481 93)⟩,Z2632,(R Z4291 u90 90)⟩,⟨⟨(R u71 Z367 71),(R Z5750 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1818,(R (R Z7774 u52 52) u116 116),Z1818,Z1818⟩,Z3317,(R Z4596 u107 107)⟩,⟨⟨(R u7 Z707 7),(R u61 Z6087 61),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2022 71),Z3579,(R Z5014 u106 106)⟩,⟨⟨(R (R Z1049 u29 29) u53 53),(R (R Z6816 u52 52) u116 116),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,Z2336,Z3899,(R (R Z5324 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5371 u90 90) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u118 118),(R (R Z6879 u52 52) u116 116),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2430,(R Z4086 u107 107)⟩,⟨⟨Z289,(R (R Z5650 u96 96) u124 124),Z289,Z289⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7290 u52 52) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u117 Z2855 117),(R Z4442 u96 96)⟩,⟨⟨Z512,(R (R Z5786 u106 106) u124 124),Z512,Z512⟩,⟨(R Z1893 u45 45),(R (R Z7832 u52 52) u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3384,Z4683⟩,⟨⟨Z778,(R u61 Z6515 61),Z778,Z778⟩,Z2064,Z3689,(R (R Z5198 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5391 u45 45) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),Z6942,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2482,(R Z4213 u106 106)⟩,⟨⟨(R u71 Z319 71),(R (R Z5679 u63 63) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1723,(R (R Z7442 u52 52) u116 116),Z1723,Z1723⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4506 u124 124)⟩,⟨⟨(R Z621 u45 45),(R (R Z5821 u45 45) u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,Z1957,Z3455,Z4934⟩,⟨⟨(R u65 Z849 65),Z6723,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2126 121),Z3760,(R Z5258 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5417 u63 63) u90 90) u124 124),Z88,Z88⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7061,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u121 (R u117 Z2550 117) 121),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u7 Z336 7),(R (R Z5715 u106 106) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1768,(R (R Z7625 u52 52) u116 116),Z1768,Z1768⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z4563 u106 106)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5868 u63 63) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u7 Z1993 7),Z3531,(R (R Z4983 u45 45) u96 96)⟩,⟨⟨Z928,Z6773,Z928,Z928⟩,Z2244,Z3854,(R Z5289 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5610 u96 96) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z7161 u52 52) u116 116),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R Z2664 u116 116),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z5758 u106 106) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1823,Z7798,Z1823,Z1823⟩,Z3325,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R u7 Z716 7),(R (R u61 (R Z6163 u52 52) 61) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2035,Z3616,(R Z5022 u107 107)⟩,⟨⟨(R u117 (R u93 Z1064 93) 117),(R (R Z6837 u52 52) u116 116),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,(R Z2345 u125 125),(R Z3943 u45 45),(R (R Z5345 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5375 u90 90) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1137 7),Z6894,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2443,Z4098⟩,⟨⟨Z293,(R Z5661 u124 124),Z293,Z293⟩,⟨(R u1 Z1672 1),(R (R Z7305 u52 52) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2862 117),(R Z4458 u96 96)⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5794 u45 45) u107 107) u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u117 Z1905 117),(R (R Z7848 u52 52) u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3390,Z4698⟩,⟨⟨(R u76 Z785 76),(R u61 Z6639 61),(R u76 Z785 76),(R u76 Z785 76)⟩,Z2071,Z3712,(R (R Z5206 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5397 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,Z6975,Z1191,Z1191⟩,Z2495,Z4226⟩,⟨⟨(R u71 Z324 71),(R Z5684 u45 45),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1731,(R (R Z7472 u52 52) u116 116),Z1731,Z1731⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4516 u106 106)⟩,⟨⟨Z629,(R (R Z5827 u45 45) u63 63),Z629,Z629⟩,Z1968,Z3471,(R (R Z4939 u90 90) u96 96)⟩,⟨⟨Z873,Z6732,Z873,Z873⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3776,(R Z5267 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5466 u91 91) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7075,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R Z4281 u45 45) u90 90)⟩,⟨⟨(R u7 Z340 7),(R (R Z5723 u107 107) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1787,(R (R Z7671 u52 52) u116 116),Z1787,Z1787⟩,Z3254,(R Z4579 u106 106)⟩,⟨⟨Z686,(R u61 Z6003 61),Z686,Z686⟩,(R u71 Z2007 71),Z3547,(R Z5001 u63 63)⟩,⟨⟨(R u84 Z950 84),Z6788,(R u84 Z950 84),(R u84 Z950 84)⟩,Z2250,Z3861,(R Z5297 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5616 u63 63) u96 96) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7170 u52 52) u116 116),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R u65 Z430 65),(R (R Z5762 u45 45) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1831,(R (R Z7810 u52 52) u116 116),Z1831,Z1831⟩,Z3335,(R Z4627 u45 45)⟩,⟨⟨(R u71 Z733 71),(R (R u61 (R Z6227 u52 52) 61) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2045,Z3620,(R Z5033 u45 45)⟩,⟨⟨Z1088,Z6858,Z1088,Z1088⟩,(R u126 Z2382 126),(R Z3967 u124 124),(R (R (R Z5351 u63 63) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5381 u63 63) u90 90) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1148 7),(R (R Z6915 u52 52) u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2454,(R Z4115 u124 124)⟩,⟨⟨Z297,(R Z5669 u106 106),Z297,Z297⟩,⟨(R u65 Z1695 65),Z7370,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2866 117),Z4470⟩,⟨⟨(R u92 (R u76 Z584 76) 92),(R (R Z5800 u107 107) u124 124),(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,Z1924,Z3427,(R (R Z4730 u63 63) u124 124)⟩,⟨⟨(R u76 Z797 76),(R u61 Z6699 61),(R u76 Z797 76),(R u76 Z797 76)⟩,Z2075,Z3718,(R Z5236 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5402 u63 63) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1209 84),Z7018,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2504 u128 128),(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R u71 Z328 71),(R Z5692 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1754,(R (R Z7559 u52 52) u116 116),Z1754,Z1754⟩,(R u121 Z2961 121),Z4531⟩,⟨⟨(R u93 Z641 93),(R Z5841 u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,(R Z1976 u118 118),Z3500,(R Z4945 u90 90)⟩,⟨⟨(R u84 Z894 84),Z6743,(R u84 Z894 84),(R u84 Z894 84)⟩,Z2194,Z3823,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5482 u45 45) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z7126 u52 52) u116 116),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4286 u90 90)⟩,⟨⟨(R u71 Z361 71),(R Z5736 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1814,(R (R Z7716 u52 52) u116 116),Z1814,Z1814⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4586 u63 63) u106 106)⟩,⟨⟨Z701,(R u61 Z6043 61),Z701,Z701⟩,(R u71 Z2016 71),Z3568,Z5009⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z6810,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z2259,Z3866,(R (R Z5312 u63 63) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5624 u63 63) u96 96) u107 107),Z247,Z247⟩,⟨Z1553,(R (R Z7246 u52 52) u116 116),Z1553,Z1553⟩,Z2831,(R (R Z4362 u91 91) u124 124)⟩,⟨⟨Z450,(R Z5768 u106 106),Z450,Z450⟩,⟨Z1846,(R (R Z7815 u52 52) u116 116),Z1846,Z1846⟩,Z3352,(R (R Z4646 u45 45) u63 63)⟩,⟨⟨(R u71 Z745 71),(R u61 Z6279 61),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2050,Z3653,Z5044⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6864,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u126 Z2394 126),(R Z4062 u91 91),(R (R Z5361 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5366 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1119,Z6875,Z1119,Z1119⟩,(R (R Z2425 u45 45) u63 63),Z4079⟩,⟨⟨Z285,(R (R Z5636 u96 96) u124 124),Z285,Z285⟩,⟨(R u93 Z1595 93),(R (R Z7276 u52 52) u116 116),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u117 Z2852 117),(R (R Z4434 u96 96) u107 107)⟩,⟨⟨(R u76 Z467 76),(R (R Z5777 u106 106) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1869 u116 116),Z7827,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3373,(R Z4667 u124 124)⟩,⟨⟨Z758,(R u61 Z6387 61),Z758,Z758⟩,Z2059,Z3672,(R (R Z5056 u63 63) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),Z6938,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2477 u46 46) u64 64),(R Z4203 u96 96)⟩,⟨⟨(R u7 Z315 7),(R Z5674 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1717,(R (R Z7409 u52 52) u116 116),Z1717,Z1717⟩,(R (R Z2902 u54 54) u64 64),(R Z4484 u45 45)⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5816 u63 63) u107 107) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,(R (R Z1950 u46 46) u54 54),Z3446,(R Z4927 u106 106)⟩,⟨⟨(R u1 Z823 1),Z6718,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2080,Z3756,(R Z5248 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5410 u90 90) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1227 84),Z7038,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u121 Z2541 121),(R Z4270 u90 90)⟩,⟨⟨(R u71 Z333 71),(R Z5710 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1763 u106 106),Z7614,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R (R Z3069 u91 91) u107 107) u124 124),(R (R Z4558 u45 45) u106 106)⟩,⟨⟨Z654,(R Z5860 u124 124),Z654,Z654⟩,(R u7 Z1987 7),Z3524,(R (R Z4956 u91 91) u106 106)⟩,⟨⟨Z909,Z6760,Z909,Z909⟩,(R (R Z2212 u41 41) u59 59),Z3829,(R (R Z5283 u107 107) u124 124)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5601 u96 96),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1485 93),Z7153,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2661 u116 116),(R Z4302 u90 90)⟩,⟨⟨(R u71 Z368 71),(R (R Z5752 u63 63) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1819,Z7777,Z1819,Z1819⟩,Z3319,(R Z4598 u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R u61 (R Z6095 u52 52) 61) u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2023 71),Z3611,(R Z5015 u106 106)⟩,⟨⟨(R u117 Z1053 117),Z6823,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2339,(R Z3911 u90 90),(R (R Z5341 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5372 u63 63) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1127 u118 118),Z6880,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2435,(R Z4091 u45 45)⟩,⟨⟨Z290,(R (R (R Z5652 u63 63) u96 96) u124 124),Z290,Z290⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7299,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2856,(R Z4446 u96 96)⟩,⟨⟨(R Z514 u12 12),(R (R Z5787 u63 63) u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1899,(R (R Z7835 u52 52) u116 116),Z1899,Z1899⟩,Z3385,(R Z4686 u124 124)⟩,⟨⟨(R Z779 u12 12),(R u61 Z6519 61),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2067,Z3696,(R (R Z5200 u45 45) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5394 u45 45) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),Z6943,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2485,(R Z4215 u106 106)⟩,⟨⟨(R u71 Z320 71),(R Z5680 u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1724,(R (R Z7459 u52 52) u116 116),Z1724,Z1724⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4510 u63 63)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5822 u45 45) u63 63),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,Z1961,Z3456,(R Z4935 u124 124)⟩,⟨⟨Z864,Z6726,Z864,Z864⟩,(R u121 Z2128 121),Z3762,(R Z5260 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5433 u91 91) u96 96) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z7064,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,(R u121 (R u117 Z2551 117) 121),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u7 Z337 7),(R (R Z5716 u63 63) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1770,(R (R Z7628 u52 52) u116 116),Z1770,Z1770⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4564 u106 106)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5872 u63 63) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u7 Z1995 7),Z3533,(R Z4985 u96 96)⟩,⟨⟨Z932,Z6785,Z932,Z932⟩,Z2245,Z3858,(R (R Z5290 u45 45) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5611 u96 96) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u93 Z1496 93) u125 125),Z7163,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u117 Z2757 117),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1825,Z7799,Z1825,Z1825⟩,Z3326,(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R u7 Z722 7),(R u61 Z6183 61),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2041,Z3617,(R Z5023 u107 107)⟩,⟨⟨(R u117 (R u93 Z1067 93) 117),(R (R Z6854 u52 52) u116 116),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,(R Z2346 u125 125),Z3947,(R (R Z5346 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5376 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1139 7),Z6897,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2449 u107 107),Z4099⟩,⟨⟨Z294,(R (R Z5663 u106 106) u107 107),Z294,Z294⟩,⟨(R u65 Z1689 65),Z7313,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2863 117),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z5795 u45 45) u63 63) u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u117 Z1911 117),(R (R Z7849 u52 52) u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3422,(R Z4702 u124 124)⟩,⟨⟨Z788,(R (R u61 (R Z6647 u52 52) 61) u116 116),Z788,Z788⟩,Z2072,Z3713,(R (R Z5207 u63 63) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5398 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1197,Z7002,Z1197,Z1197⟩,Z2498,Z4231⟩,⟨⟨(R u71 Z325 71),(R (R Z5685 u45 45) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1741,(R (R Z7481 u52 52) u116 116),Z1741,Z1741⟩,(R u121 Z2955 121),(R Z4518 u107 107)⟩,⟨⟨(R u93 Z631 93),(R (R Z5830 u45 45) u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,(R Z1971 u118 118),Z3472,(R Z4941 u90 90)⟩,⟨⟨Z881,Z6733,Z881,Z881⟩,(R (R Z2160 u41 41) u58 58),Z3780,(R (R Z5268 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5470 u91 91) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1358,Z7078,Z1358,Z1358⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z4282 u45 45) u90 90)⟩,⟨⟨(R u7 Z342 7),(R Z5726 u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1788,(R (R Z7683 u52 52) u116 116),Z1788,Z1788⟩,Z3255,(R (R Z4582 u106 106) u124 124)⟩,⟨⟨Z692,(R u61 Z6015 61),Z692,Z692⟩,(R u71 Z2010 71),Z3550,(R Z5004 u45 45)⟩,⟨⟨(R Z969 u91 91),(R (R Z6791 u52 52) u116 116),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2253,Z3862,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5617 u45 45) u96 96) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7172 u52 52) u116 116),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u65 Z431 65),(R (R Z5765 u45 45) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1833,Z7812,Z1833,Z1833⟩,Z3337,(R Z4639 u45 45)⟩,⟨⟨(R u71 Z739 71),(R u61 Z6247 61),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2046,Z3642,(R (R Z5034 u45 45) u124 124)⟩,⟨⟨(R Z1097 u30 30),Z6859,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u126 Z2384 126),Z4055,(R (R Z5353 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1149 7),Z6924,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2461,(R Z4118 u63 63)⟩,⟨⟨Z298,(R (R Z5670 u106 106) u124 124),Z298,Z298⟩,⟨(R u65 Z1698 65),Z7373,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2876,(R Z4474 u106 106)⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R (R Z5801 u63 63) u107 107),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,Z1937,Z3428,(R (R Z4731 u63 63) u124 124)⟩,⟨⟨Z799,(R (R u61 (R Z6703 u52 52) 61) u116 116),Z799,Z799⟩,Z2076,Z3719,(R (R Z5237 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5403 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1212,(R (R Z7020 u52 52) u116 116),Z1212,Z1212⟩,(R Z2505 u128 128),(R (R Z4256 u90 90) u91 91)⟩,⟨⟨(R u71 Z329 71),(R Z5696 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1757,(R (R Z7562 u52 52) u116 116),Z1757,Z1757⟩,(R u121 Z2962 121),(R Z4546 u124 124)⟩,⟨⟨(R u93 Z644 93),(R Z5842 u63 63),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1977,Z3503,(R Z4946 u90 90)⟩,⟨⟨Z897,Z6744,Z897,Z897⟩,Z2196,Z3824,(R Z5274 u106 106)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5486 u45 45) u91 91) u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1475 93),(R (R Z7143 u52 52) u116 116),(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R (R Z2611 u118 118) u122 122),(R Z4287 u90 90)⟩,⟨⟨(R u71 Z362 71),(R Z5737 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1815 u107 107),(R (R Z7725 u52 52) u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4587 u63 63) u106 106)⟩,⟨⟨Z702,(R u61 Z6059 61),Z702,Z702⟩,(R u71 Z2018 71),Z3569,(R Z5010 u124 124)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6812,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u76 Z2286 76),Z3868,(R (R (R Z5314 u90 90) u91 91) u96 96)⟩⟩,⟨⟨⟨Z262,(R (R Z5626 u45 45) u96 96),Z262,Z262⟩,⟨Z1558,Z7268,Z1558,Z1558⟩,Z2832,(R Z4422 u96 96)⟩,⟨⟨Z457,(R Z5771 u106 106),Z457,Z457⟩,⟨Z1855,Z7819,Z1855,Z1855⟩,Z3353,Z4650⟩,⟨⟨(R u71 Z746 71),(R u61 Z6299 61),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2052,Z3658,(R Z5045 u124 124)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6865,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2401,(R Z4064 u91 91),(R (R Z5362 u63 63) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5367 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1124 u118 118),(R (R Z6876 u52 52) u116 116),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R Z2426 u63 63),(R Z4082 u106 106)⟩,⟨⟨Z286,(R (R Z5641 u96 96) u124 124),Z286,Z286⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z7285 u52 52) u116 116),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u117 Z2853 117),(R (R Z4438 u45 45) u96 96)⟩,⟨⟨(R u76 Z477 76),(R (R Z5778 u63 63) u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1870 u116 116),(R (R Z7828 u52 52) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3375,(R Z4668 u124 124)⟩,⟨⟨Z768,(R u61 Z6407 61),Z768,Z768⟩,Z2061,Z3674,(R (R Z5193 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5389 u63 63) u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1169 71),Z6939,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2478 u46 46) u64 64),Z4206⟩,⟨⟨(R u7 Z316 7),(R Z5677 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1718,(R (R Z7421 u52 52) u116 116),Z1718,Z1718⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4486⟩,⟨⟨Z599,(R Z5817 u45 45),Z599,Z599⟩,Z1951,Z3452,(R Z4929 u45 45)⟩,⟨⟨(R u65 Z843 65),Z6719,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2081,Z3757,(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5415 u90 90) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1232 u96 96),(R (R Z7051 u52 52) u116 116),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u121 Z2542 121),(R Z4271 u90 90)⟩,⟨⟨Z334,(R Z5711 u106 106),Z334,Z334⟩,⟨(R Z1764 u106 106),(R (R Z7616 u52 52) u116 116),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R Z4559 u45 45) u106 106)⟩,⟨⟨Z657,(R (R Z5862 u63 63) u124 124),Z657,Z657⟩,(R u7 Z1990 7),Z3528,(R (R Z4958 u45 45) u91 91)⟩,⟨⟨(R Z915 u90 90),(R (R Z6762 u52 52) u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2242,Z3830,(R Z5285 u45 45)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5606 u96 96) u124 124),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1487 93),Z7154,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2662 u116 116),(R Z4303 u90 90)⟩,⟨⟨(R u71 Z369 71),(R (R Z5754 u106 106) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1820,(R (R Z7780 u52 52) u116 116),Z1820,Z1820⟩,Z3321,(R Z4602 u107 107)⟩,⟨⟨(R u7 Z713 7),(R u61 Z6127 61),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2030,Z3613,(R Z5018 u106 106)⟩,⟨⟨(R u117 Z1056 117),Z6831,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2342 u125 125),(R Z3923 u96 96),(R (R (R Z5342 u90 90) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1128 u118 118),(R (R Z6881 u52 52) u116 116),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2437,Z4094⟩,⟨⟨Z291,(R Z5653 u106 106),Z291,Z291⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7300,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2859,(R Z4447 u96 96)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5788 u63 63) u106 106) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u117 Z1900 117),(R (R Z7838 u52 52) u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3386,(R Z4688 u124 124)⟩,⟨⟨(R Z780 u12 12),(R (R u61 (R Z6527 u52 52) 61) u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2068,Z3708,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5395 u45 45) u90 90) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),(R (R Z6944 u52 52) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2489,(R Z4216 u106 106)⟩,⟨⟨(R u71 Z321 71),(R Z5681 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1726,Z7464,Z1726,Z1726⟩,(R (R Z2928 u118 118) u128 128),(R Z4514 u106 106)⟩,⟨⟨Z626,(R Z5825 u45 45),Z626,Z626⟩,Z1963,Z3469,(R Z4936 u63 63)⟩,⟨⟨Z869,Z6728,Z869,Z869⟩,(R (R Z2131 u106 106) u107 107),Z3763,Z5261⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5446 u45 45) u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z7066 u52 52) u116 116),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z2560,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨(R u7 Z338 7),(R Z5718 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1773,Z7663,Z1773,Z1773⟩,(R u126 Z3209 126),(R Z4566 u106 106)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R u61 Z5963 61),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u7 Z1996 7),Z3534,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R Z938 u20 20),Z6786,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2247,Z3859,(R (R Z5291 u45 45) u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5614 u96 96) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z7165 u52 52) u116 116),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u117 Z2761 117),(R (R Z4310 u63 63) u90 90)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5760 u63 63) u106 106) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1827,(R (R Z7801 u52 52) u116 116),Z1827,Z1827⟩,Z3327,(R (R Z4618 u63 63) u107 107)⟩,⟨⟨(R u7 Z723 7),(R u61 Z6191 61),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2042,Z3618,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨Z1076,Z6856,Z1076,Z1076⟩,(R Z2347 u125 125),Z3955,(R (R Z5349 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5379 u90 90) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1141 7),(R (R Z6899 u52 52) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2451,Z4111⟩,⟨⟨Z295,(R Z5665 u106 106),Z295,Z295⟩,⟨(R u65 Z1692 65),Z7325,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2864 117),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R Z5796 u107 107),(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,⟨(R u117 Z1914 117),(R (R Z7851 u52 52) u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3424,(R Z4722 u124 124)⟩,⟨⟨(R u76 Z791 76),(R (R u61 (R Z6683 u52 52) 61) u116 116),(R u76 Z791 76),(R u76 Z791 76)⟩,Z2073,Z3715,(R (R Z5212 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5400 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1198,(R (R Z7014 u52 52) u116 116),Z1198,Z1198⟩,(R Z2501 u128 128),(R Z4246 u124 124)⟩,⟨⟨(R u71 Z326 71),(R (R Z5686 u45 45) u63 63),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1744,(R (R Z7484 u52 52) u116 116),Z1744,Z1744⟩,(R u121 Z2956 121),(R Z4523 u45 45)⟩,⟨⟨Z632,(R (R Z5835 u45 45) u124 124),Z632,Z632⟩,(R Z1974 u118 118),Z3475,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨Z882,Z6740,Z882,Z882⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3782,(R (R Z5269 u45 45) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5472 u63 63) u91 91) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z7080 u52 52) u116 116),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4283 u45 45) u90 90)⟩,⟨⟨(R u7 Z343 7),(R (R Z5730 u45 45) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1791,Z7708,Z1791,Z1791⟩,Z3256,(R (R Z4583 u106 106) u124 124)⟩,⟨⟨Z699,(R (R u61 (R Z6023 u52 52) 61) u116 116),Z699,Z699⟩,(R u71 Z2012 71),Z3564,Z5005⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R (R Z6804 u52 52) u116 116),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z2254,Z3863,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5619 u96 96) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7181,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4338 u45 45) u91 91)⟩,⟨⟨Z440,(R (R (R Z5766 u45 45) u106 106) u124 124),Z440,Z440⟩,⟨Z1836,(R (R Z7813 u52 52) u116 116),Z1836,Z1836⟩,Z3339,(R (R Z4642 u45 45) u124 124)⟩,⟨⟨(R u71 Z740 71),(R u61 Z6267 61),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2047,Z3644,Z5036⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z6860,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u126 Z2388 126),(R Z4058 u90 90),(R (R Z5354 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5383 u90 90) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),Z6925,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2463,(R Z4190 u90 90)⟩,⟨⟨(R u7 Z306 7),(R (R Z5671 u63 63) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1700 65),Z7377,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2878,(R Z4478 u107 107)⟩,⟨⟨(R u76 Z590 76),(R Z5804 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,(R (R Z1945 u46 46) u54 54),Z3430,(R Z4921 u90 90)⟩,⟨⟨(R u76 Z802 76),Z6713,(R u76 Z802 76),(R u76 Z802 76)⟩,Z2077,Z3722,(R (R Z5238 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5405 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1215 84),(R (R Z7029 u52 52) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2506 u128 128),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u71 Z330 71),(R (R Z5707 u63 63) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1759 u106 106),Z7607,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u121 Z2963 121),(R Z4547 u124 124)⟩,⟨⟨Z647,(R Z5845 u124 124),Z647,Z647⟩,(R u7 Z1981 7),Z3505,(R Z4949 u90 90)⟩,⟨⟨(R u84 Z902 84),(R (R Z6746 u52 52) u116 116),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2198,Z3825,(R (R Z5275 u106 106) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5590 u45 45) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1476 93),Z7145,(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4288 u90 90)⟩,⟨⟨(R u71 Z363 71),(R Z5741 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1816 u107 107),(R (R Z7728 u52 52) u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4590 u45 45) u107 107)⟩,⟨⟨Z703,(R u61 Z6075 61),Z703,Z703⟩,(R u71 Z2019 71),Z3570,(R Z5011 u63 63)⟩,⟨⟨Z1023,Z6813,Z1023,Z1023⟩,(R (R (R Z2289 u106 106) u107 107) u124 124),Z3875,(R (R (R Z5319 u45 45) u90 90) u91 91)⟩⟩,⟨⟨⟨Z267,(R (R Z5629 u45 45) u96 96),Z267,Z267⟩,⟨Z1559,(R (R Z7270 u52 52) u116 116),Z1559,Z1559⟩,(R Z2848 u53 53),(R Z4426 u96 96)⟩,⟨⟨Z458,(R (R Z5772 u106 106) u124 124),Z458,Z458⟩,⟨Z1866,(R (R Z7821 u52 52) u116 116),Z1866,Z1866⟩,Z3355,Z4654⟩,⟨⟨(R u71 Z749 71),(R u61 Z6307 61),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2053,Z3661,(R Z5046 u63 63)⟩,⟨⟨Z1105,(R (R Z6867 u52 52) u116 116),Z1105,Z1105⟩,Z2406,(R Z4070 u96 96),(R (R Z5363 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5370 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1125 u118 118),Z6878,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2429,(R Z4083 u106 106)⟩,⟨⟨Z287,(R (R Z5645 u96 96) u124 124),Z287,Z287⟩,⟨Z1614,(R (R Z7288 u52 52) u116 116),Z1614,Z1614⟩,(R u117 Z2854 117),(R (R Z4439 u45 45) u96 96)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5781 u106 106) u124 124),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1871,(R (R Z7830 u52 52) u116 116),Z1871,Z1871⟩,Z3382,(R Z4670 u63 63)⟩,⟨⟨Z774,(R (R u61 (R Z6443 u52 52) 61) u116 116),Z774,Z774⟩,Z2062,Z3675,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5390 u45 45) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),Z6941,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2480 u46 46) u64 64),Z4211⟩,⟨⟨(R u7 Z317 7),(R (R Z5678 u107 107) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1720,(R (R Z7432 u52 52) u116 116),Z1720,Z1720⟩,Z2914,Z4490⟩,⟨⟨(R Z620 u29 29),(R Z5820 u45 45),(R Z620 u29 29),(R Z620 u29 29)⟩,Z1954,Z3454,Z4931⟩,⟨⟨(R u65 Z845 65),Z6720,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2082,Z3759,(R Z5250 u45 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5416 u63 63) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7060,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4272 u90 90)⟩,⟨⟨(R u7 Z335 7),(R Z5714 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1767,Z7618,Z1767,Z1767⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4562 u106 106)⟩,⟨⟨Z663,(R Z5866 u124 124),Z663,Z663⟩,(R u7 Z1992 7),Z3530,(R Z4980 u96 96)⟩,⟨⟨Z917,Z6764,Z917,Z917⟩,Z2243,Z3832,(R Z5286 u45 45)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5609 u45 45) u96 96) u106 106),Z194,Z194⟩,⟨(R u93 Z1490 93),(R (R Z7156 u52 52) u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2663 u116 116),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u71 Z370 71),(R (R Z5755 u106 106) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1822,(R (R Z7792 u52 52) u116 116),Z1822,Z1822⟩,Z3323,(R Z4610 u107 107)⟩,⟨⟨(R u7 Z714 7),(R u61 Z6143 61),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2033,Z3615,(R (R Z5019 u106 106) u124 124)⟩,⟨⟨(R u117 (R u93 Z1058 93) 117),Z6833,(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,(R Z2344 u125 125),(R Z3939 u107 107),(R (R (R Z5344 u45 45) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5374 u45 45) u90 90) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1135 7),(R (R Z6883 u52 52) u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2441,Z4097⟩,⟨⟨Z292,Z5656,Z292,Z292⟩,⟨(R u1 Z1663 1),Z7303,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2860,(R Z4450 u96 96)⟩,⟨⟨(R Z518 u12 12),(R (R Z5790 u45 45) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u117 Z1903 117),(R (R Z7844 u52 52) u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3388,(R Z4691 u63 63)⟩,⟨⟨(R Z783 u12 12),(R (R u61 (R Z6623 u52 52) 61) u116 116),(R Z783 u12 12),(R Z783 u12 12)⟩,Z2070,Z3710,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5396 u45 45) u63 63) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,Z6964,Z1182,Z1182⟩,Z2491,(R Z4218 u107 107)⟩,⟨⟨(R u71 Z322 71),(R Z5682 u45 45),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1729,(R (R Z7466 u52 52) u116 116),Z1729,Z1729⟩,(R (R Z2929 u116 116) u128 128),(R Z4515 u106 106)⟩,⟨⟨(R u93 Z628 93),(R (R Z5826 u45 45) u124 124),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1965,Z3470,(R (R Z4937 u90 90) u91 91)⟩,⟨⟨Z871,(R (R Z6729 u52 52) u116 116),Z871,Z871⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3764,(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z7074,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u7 Z339 7),(R Z5719 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1779,Z7668,Z1779,Z1779⟩,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R Z4568 u106 106)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R u61 Z5971 61),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u7 Z1997 7),Z3545,(R Z5000 u124 124)⟩,⟨⟨(R Z940 u20 20),Z6787,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2248,Z3860,(R Z5296 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5615 u96 96) u106 106) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z7168 u52 52) u116 116),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4312 u63 63) u90 90)⟩,⟨⟨(R u65 Z424 65),(R (R Z5761 u45 45) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1829,Z7808,Z1829,Z1829⟩,Z3333,(R Z4625 u45 45)⟩,⟨⟨(R u7 Z725 7),(R u61 Z6219 61),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2044,Z3619,(R Z5030 u45 45)⟩,⟨⟨Z1079,Z6857,Z1079,Z1079⟩,(R u126 Z2377 126),Z3963,(R (R (R Z5350 u90 90) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),Z6910,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2452 u107 107),(R Z4114 u124 124)⟩,⟨⟨Z296,(R Z5666 u106 106),Z296,Z296⟩,⟨(R u65 Z1694 65),Z7336,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2865 117),(R (R Z4466 u63 63) u96 96)⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R Z5799 u107 107),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,Z1919,Z3425,(R Z4723 u124 124)⟩,⟨⟨(R u76 Z795 76),(R (R u61 (R Z6695 u52 52) 61) u116 116),(R u76 Z795 76),(R u76 Z795 76)⟩,Z2074,Z3716,(R (R Z5214 u45 45) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5401 u90 90) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1205 u20 20),Z7017,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2503 u128 128),(R Z4247 u124 124)⟩,⟨⟨(R u71 Z327 71),(R Z5691 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1750,(R (R Z7550 u52 52) u116 116),Z1750,Z1750⟩,(R u121 Z2957 121),Z4530⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5837 u45 45) u63 63) u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,(R Z1975 u118 118),Z3498,(R (R Z4944 u45 45) u90 90)⟩,⟨⟨(R u84 Z891 84),Z6741,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z2162 u46 46) u58 58),Z3783,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5474 u91 91) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z7105 u52 52) u116 116),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4285 u90 90)⟩,⟨⟨(R u7 Z344 7),(R (R Z5731 u45 45) u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1813 u107 107),Z7714,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3257,(R (R Z4584 u106 106) u124 124)⟩,⟨⟨Z700,(R u61 Z6031 61),Z700,Z700⟩,(R u71 Z2013 71),Z3566,Z5006⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z6807,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z2256,Z3864,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u126 Z1546 126),(R (R Z7200 u52 52) u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2825,(R Z4342 u91 91)⟩,⟨⟨Z446,(R (R (R Z5767 u45 45) u63 63) u106 106),Z446,Z446⟩,⟨(R Z1839 u52 52),Z7814,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3351,(R (R Z4643 u45 45) u124 124)⟩,⟨⟨(R u71 Z742 71),(R u61 Z6271 61),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2048,Z3649,(R Z5040 u124 124)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z6861 u52 52) u116 116),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u126 Z2390 126),(R Z4060 u90 90),(R (R Z5355 u45 45) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5384 u90 90) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1163 71),Z6928,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2472,(R Z4191 u90 90)⟩,⟨⟨(R u7 Z309 7),(R (R Z5672 u45 45) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1704 65),Z7378,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4481 u45 45)⟩,⟨⟨(R u92 (R u76 Z591 76) 92),(R (R Z5805 u107 107) u124 124),(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,(R (R Z1948 u46 46) u54 54),Z3441,(R Z4922 u91 91)⟩,⟨⟨(R Z808 u96 96),Z6715,(R Z808 u96 96),(R Z808 u96 96)⟩,Z2078,Z3724,(R (R Z5239 u45 45) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5406 u90 90) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1220 84),(R (R Z7032 u52 52) u116 116),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u121 Z2535 121),(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u71 Z331 71),(R (R Z5708 u106 106) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1760 u106 106),Z7608,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z652,(R Z5850 u124 124),Z652,Z652⟩,(R u7 Z1984 7),Z3506,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R u84 Z903 84),Z6749,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2207,Z3827,(R (R Z5276 u63 63) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5598 u96 96) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1478 93),Z7148,(R u93 Z1478 93),(R u93 Z1478 93)⟩,Z2613,(R Z4290 u90 90)⟩,⟨⟨(R u71 Z364 71),(R Z5745 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1817 u107 107),Z7772,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3261 u125 125) u128 128),(R Z4594 u107 107)⟩,⟨⟨Z704,(R u61 Z6083 61),Z704,Z704⟩,(R u71 Z2021 71),Z3572,(R (R Z5012 u106 106) u107 107)⟩,⟨⟨(R Z1046 u53 53),Z6814,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2330,Z3881,(R (R Z5320 u90 90) u91 91)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5630 u45 45) u96 96) u124 124),Z269,Z269⟩,⟨(R Z1574 u29 29),Z7273,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2850 u63 63),(R (R Z4430 u96 96) u106 106)⟩,⟨⟨Z459,(R (R Z5773 u63 63) u106 106),Z459,Z459⟩,⟨(R Z1867 u116 116),Z7823,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3357,Z4662⟩,⟨⟨(R u71 Z751 71),(R u61 Z6323 61),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2054,Z3663,(R Z5049 u124 124)⟩,⟨⟨Z1110,(R (R Z6872 u52 52) u116 116),Z1110,Z1110⟩,Z2408,Z4074,(R (R Z5364 u90 90) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17855 ok17855)
