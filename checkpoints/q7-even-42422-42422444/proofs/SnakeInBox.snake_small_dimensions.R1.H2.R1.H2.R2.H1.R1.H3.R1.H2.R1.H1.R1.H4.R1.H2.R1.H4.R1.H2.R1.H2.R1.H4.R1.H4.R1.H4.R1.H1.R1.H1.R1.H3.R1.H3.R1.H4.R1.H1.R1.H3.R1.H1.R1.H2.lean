import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s19184 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 94566456180780) (lf 1106053) (lf 1106053)) (node (lf 12416639157) (lf 1035937873914544200) (lf 12416639157) (lf 12416639157)) (node (lf 131957436039342) (lf 8191029990041315360788) (lf 131957436039342) (lf 131957436039342)) (lf 900825487650652224)) (node (node (lf 151734483877909) (lf 1035926878798266420) (lf 151734483877909) (lf 151734483877909)) (node (lf 15369543875) (lf 136347898544218) (lf 15369543875) (lf 15369543875)) (node (lf 69826438225983) (lf 130854232637472) (lf 69826438225983) (lf 69826438225983)) (lf 7379400274593406222360)) (node (node (lf 53330676293661) (lf 1035927978309894198) (lf 53330676293661) (lf 53330676293661)) (node (lf 1761491) (lf 1130512369261789222) (lf 1761491) (lf 1761491)) (lf 3522881) (lf 1080947480969560088)) (node (node (lf 6936768500368374268044) (lf 8855337980866691924032) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101321425) (lf 828753600028393480) (lf 15101321425) (lf 15101321425)) (lf 83571944030232) (lf 8486367050803601473564))) (node (node (node (lf 11074117765) (lf 94566456573996) (lf 11074117765) (lf 11074117765)) (node (lf 12953559221) (lf 7114276940) (lf 12953559221) (lf 12953559221)) (node (lf 811059) (lf 7305793440084505690132) (lf 811059) (lf 811059)) (lf 1035937874518523976)) (node (node (lf 152835740336151) (lf 8412580088802280210486) (lf 152835740336151) (lf 152835740336151)) (node (lf 1646665) (lf 9150666050922397696102) (lf 1646665) (lf 1646665)) (node (lf 3547567) (lf 130854233129070) (lf 3547567) (lf 3547567)) (lf 8412526029114077249560)) (node (node (lf 15369281699) (lf 109957203165242) (lf 15369281699) (lf 15369281699)) (node (lf 12618104419007622332438) (lf 1130512370872401982) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3457381) (lf 1116976278928293912)) (node (node (lf 16174686381) (lf 963875881829974080) (lf 16174686381) (lf 16174686381)) (node (lf 195719848296484) (lf 7674701293364533772296) (lf 195719848296484) (lf 195719848296484)) (lf 1035913685262712860) (lf 1035913683047907356))) (node (node (node (lf 85771571798148) (lf 1026919677798334516) (lf 85771571798148) (lf 85771571798148)) (node (lf 105565935485086) (lf 126452293746764) (lf 105565935485086) (lf 105565935485086)) (node (lf 8121147495) (lf 828753600967917590) (lf 8121147495) (lf 8121147495)) (lf 123159664394326)) (node (node (lf 18143619768329) (lf 963870381587398710) (lf 18143619768329) (lf 18143619768329)) (node (lf 114912455598217) (lf 1130525561388253192) (lf 114912455598217) (lf 114912455598217)) (node (lf 3244321) (lf 1071978769453793374) (lf 3244321) (lf 3244321)) (lf 1026904284635545624)) (node (node (lf 12282290339) (lf 1026938369496236090) (lf 12282290339) (lf 12282290339)) (node (lf 2040009) (lf 666607513789169672) (lf 2040009) (lf 2040009)) (lf 3375481) (lf 8412526031313100505116)) (node (node (lf 29140480991253) (lf 9150620994035402981440) (lf 29140480991253) (lf 29140480991253)) (node (lf 15503777959) (lf 93468421619732) (lf 15503777959) (lf 15503777959)) (lf 123157382692916) (lf 85770363420700))) (node (node (node (lf 11879456909) (lf 900818889976905780) (lf 11879456909) (lf 11879456909)) (node (lf 1153027620231151792) (lf 9150666042126304673878) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2039929) (lf 7674737329858134196246) (lf 2039929) (lf 2039929)) (lf 136354475212896)) (node (node (lf 86322065875085) (lf 100062672404534) (lf 86322065875085) (lf 86322065875085)) (node (lf 16040714439) (lf 137999850618918) (lf 16040714439) (lf 16040714439)) (lf 3391797) (lf 900803496814116888)) (node (node (lf 1450121) (lf 1080990361923141690) (lf 1450121) (lf 1450121)) (node (lf 69825498701915) (lf 7231799291609604079624) (lf 69825498701915) (lf 69825498701915)) (lf 10201653272) (lf 900805692213379100)) (node (node (lf 1499191) (lf 8486466154184659615816) (lf 1499191) (lf 1499191)) (node (lf 199018987479138) (lf 108861987061830) (lf 199018987479138) (lf 199018987479138)) (lf 1080963975187660854) (lf 1080949680932519964)))) (node (node (node (node (lf 1204359) (lf 9150485875051465343020) (lf 1204359) (lf 1204359)) (node (lf 12416639129) (lf 1080973870188331080) (lf 12416639129) (lf 12416639129)) (node (lf 62129856716849) (lf 936830091722489876) (lf 62129856716849) (lf 62129856716849)) (lf 1035933476472012864)) (node (node (lf 12147925139) (lf 100061598400566) (lf 12147925139) (lf 12147925139)) (node (lf 1630279) (lf 1035951068054077536) (lf 1630279) (lf 1630279)) (node (lf 1720444884026638398) (lf 936857579513495584) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 8412417942723020161048)) (node (node (lf 1297089473536073752) (lf 1080963974583681078) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 14430134419) (lf 16845832362) (lf 14430134419) (lf 14430134419)) (lf 3293511) (lf 1008889887871205400)) (node (node (lf 12819243183) (lf 105559156686912) (lf 12819243183) (lf 12819243183)) (node (lf 6913040483) (lf 882798994580340744) (lf 6913040483) (lf 6913040483)) (lf 1035911486239457304) (lf 900805692481929244))) (node (node (node (lf 13221798021) (lf 7379517383576880857140) (lf 13221798021) (lf 13221798021)) (node (lf 12685058205) (lf 1026943867054456908) (lf 12685058205) (lf 12685058205)) (node (lf 2023651) (lf 7674737328758622568468) (lf 2023651) (lf 2023651)) (lf 109960223506504)) (node (node (lf 100615985504407) (lf 9150449851752004452406) (lf 100615985504407) (lf 100615985504407)) (node (lf 44535120437257) (lf 136347898544234) (lf 44535120437257) (lf 44535120437257)) (node (lf 3227913) (lf 7305793455477668479024) (lf 3227913) (lf 3227913)) (lf 7084369463003828371480)) (node (node (lf 15369347237) (lf 1080973869248479290) (lf 15369347237) (lf 15369347237)) (node (lf 14430036119) (lf 1130525566220091472) (lf 14430036119) (lf 14430036119)) (lf 3457383) (lf 7895981168451274506268)) (node (node (lf 16174686353) (lf 1116998268757950528) (lf 16174686353) (lf 16174686353)) (node (lf 1062975421309026468) (lf 8781532959386884407304) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 136349911810076) (lf 85770363306012))) (node (node (node (lf 1187975) (lf 7379562419573154644020) (lf 1187975) (lf 1187975)) (node (lf 35738356162593) (lf 136347898544204) (lf 35738356162593) (lf 35738356162593)) (node (lf 8523800663) (lf 855785094336987158) (lf 8523800663) (lf 8523800663)) (lf 117656804900950)) (node (node (lf 1261025489527668744) (lf 1035927976699068470) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1687755) (lf 138004682342510) (lf 1687755) (lf 1687755)) (node (lf 3227941) (lf 7674737351848366751806) (lf 3227941) (lf 3227941)) (lf 864774696439644184)) (node (node (lf 1368229) (lf 123151745499194) (lf 1368229) (lf 1368229)) (node (lf 16711753881) (lf 7231790284410349322248) (lf 16711753881) (lf 16711753881)) (lf 3473785) (lf 7379517370382741323804)) (node (node (lf 101716973740181) (lf 105561572851776) (lf 101716973740181) (lf 101716973740181)) (node (lf 16175128805) (lf 891794099475628052) (lf 16175128805) (lf 16175128805)) (lf 98965107064884) (lf 8855446047466539712540))) (node (node (node (lf 14027202705) (lf 1026919677798481972) (lf 14027202705) (lf 14027202705)) (node (lf 13624713411) (lf 1080987063388209242) (lf 13624713411) (lf 13624713411)) (node (lf 3080313) (lf 108864000442438) (lf 3080313) (lf 3080313)) (lf 15301853284)) (node (node (lf 103364630364308) (lf 8412724203990356328502) (lf 103364630364308) (lf 103364630364308)) (node (lf 53331750395977) (lf 138001461231678) (lf 53331750395977) (lf 53331750395977)) (lf 3424567) (lf 1035911484024651800)) (node (node (lf 11678351531) (lf 136347495776314) (lf 11678351531) (lf 11678351531)) (node (lf 123160269340878) (lf 882790198487318536) (lf 123160269340878) (lf 123160269340878)) (lf 14362402902) (lf 1026906483658801180)) (node (node (lf 105015777091751) (lf 963880279876485192) (lf 105015777091751) (lf 105015777091751)) (node (lf 16175177957) (lf 891803995080278054) (lf 16175177957) (lf 16175177957)) (lf 12885426234) (lf 819749695282135084)))) (node (node (node (node (lf 1597587) (lf 1035922479140929580) (lf 1597587) (lf 1597587)) (node (lf 12416622745) (lf 1035945568885194828) (lf 12416622745) (lf 12416622745)) (node (lf 16175194321) (lf 7674593213570546450452) (lf 16175194321) (lf 16175194321)) (lf 1116998269764829248)) (node (node (lf 12147957909) (lf 100062672142390) (lf 12147957909) (lf 12147957909)) (node (lf 179227241136199) (lf 9150621013826612281444) (lf 179227241136199) (lf 179227241136199)) (node (lf 17248821441) (lf 111062084272166) (lf 17248821441) (lf 17248821441)) (lf 6715389545532692463640)) (node (node (lf 15235113123) (lf 963875879145439290) (lf 15235113123) (lf 15235113123)) (node (lf 14094467220) (lf 138002669322320) (lf 14094467220) (lf 14094467220)) (lf 3490135) (lf 1026904286380720152)) (node (node (lf 12819226791) (lf 105560230428736) (lf 12819226791) (lf 12819226791)) (node (lf 15369789603) (lf 855785093397463048) (lf 15369789603) (lf 15369789603)) (lf 83571944439832) (lf 8486403079600620503068))) (node (node (node (lf 1630343) (lf 8412535051706494795828) (lf 1630343) (lf 1630343)) (node (lf 69823350956091) (lf 1117015860944044108) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 936833394955386902) (lf 2056403) (lf 2056403)) (lf 15033172044)) (node (node (lf 6715326495144419672198) (lf 900819987072614454) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1477224663142137864) (lf 137999045165064) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3277077) (lf 891820490707484740) (lf 3277077) (lf 3277077)) (lf 8486322012608304431128)) (node (node (lf 125906229502117) (lf 6040420410) (lf 125906229502117) (lf 125906229502117)) (node (lf 2040023) (lf 84671791693832) (lf 2040023) (lf 2040023)) (lf 3285391) (lf 774704906270769180)) (node (node (lf 3959857203) (lf 8855446067257749012544) (lf 3959857203) (lf 3959857203)) (node (lf 13208400242012121219142) (lf 936859782294929416) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 963864887317676076) (lf 963856089278496796))) (node (node (node (lf 1302663) (lf 8412580087702768582708) (lf 1302663) (lf 1302663)) (node (lf 106115691421881) (lf 8855446079352376918102) (lf 106115691421881) (lf 106115691421881)) (node (lf 7986667575) (lf 999900282413105174) (lf 7986667575) (lf 7986667575)) (lf 9060565082)) (node (node (lf 12416393365) (lf 100064014467126) (lf 12416393365) (lf 12416393365)) (node (lf 14027448523) (lf 137998775877654) (lf 14027448523) (lf 14027448523)) (node (lf 3211559) (lf 8191291226307494019142) (lf 3211559) (lf 3211559)) (lf 864774699795087384)) (node (node (lf 1515687) (lf 123152416636986) (lf 1515687) (lf 1515687)) (node (lf 745549) (lf 8191020976244990836744) (lf 745549) (lf 745549)) (lf 3219847) (lf 8264961085922410414108)) (node (node (lf 103916265447573) (lf 109957203198024) (lf 103916265447573) (lf 103916265447573)) (node (lf 1892553) (lf 1071938084570775572) (lf 1892553) (lf 1892553)) (lf 105565330604086) (lf 1026906484061798428))) (node (node (node (lf 12013707411) (lf 98964502839348) (lf 12013707411) (lf 12013707411)) (node (lf 14161600707) (lf 126450951569498) (lf 14161600707) (lf 14161600707)) (node (lf 2039993) (lf 891803990382395424) (lf 2039993) (lf 2039993)) (lf 136354877866086)) (node (node (lf 10671579287) (lf 1008906380545622070) (lf 10671579287) (lf 10671579287)) (node (lf 132506252353681) (lf 138003608715358) (lf 132506252353681) (lf 132506252353681)) (lf 3391803) (lf 83571340050456)) (node (node (lf 20133052461) (lf 136347898544186) (lf 20133052461) (lf 20133052461)) (node (lf 1008928926440472734) (lf 747672307484590088) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 16644104312) (lf 1116978477548388380)) (node (node (lf 105015642742935) (lf 1117002666804461640) (lf 105015642742935) (lf 105015642742935)) (node (lf 1957999) (lf 13557497996) (lf 1957999) (lf 1957999)) (lf 117656804573242) (lf 9150404810258172526636)))) (node (node (node (node (lf 10000343173) (lf 963864886713696300) (lf 10000343173) (lf 10000343173)) (node (lf 172627486793778) (lf 117656200593484) (lf 172627486793778) (lf 172627486793778)) (node (lf 9445818464107209818288) (lf 891813891221798932) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 963880280480464968)) (node (node (lf 12147925125) (lf 864791189114060854) (lf 12147925125) (lf 12147925125)) (node (lf 8486430125394151096454) (lf 1080989263351119972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3318163) (lf 8781505954281794551846) (lf 3318163) (lf 3318163)) (lf 774702707247513624)) (node (node (lf 160532187676709) (lf 105560230330426) (lf 160532187676709) (lf 160532187676709)) (node (lf 52232641372183) (lf 138002266718256) (lf 52232641372183) (lf 52232641372183)) (lf 3440993) (lf 1116976278525526040)) (node (node (lf 167130062790700) (lf 8412679173491640680512) (lf 167130062790700) (lf 167130062790700)) (node (lf 1876069) (lf 999900281473581064) (lf 1876069) (lf 1876069)) (lf 85770967285788) (lf 963856087936237596))) (node (node (node (lf 17717329929) (lf 98961147248692) (lf 17717329929) (lf 17717329929)) (node (lf 106115691372703) (lf 125352782102604) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728691) (lf 891795194289324054) (lf 1728691) (lf 1728691)) (lf 16643981388)) (node (node (lf 7896026205551422750854) (lf 900819988146356278) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14027399367) (lf 1130507969201946632) (lf 14027399367) (lf 14027399367)) (node (lf 3227927) (lf 999907981276201030) (lf 3227927) (lf 3227927)) (lf 819738703521300504)) (node (node (lf 19730448423) (lf 7114162234) (lf 19730448423) (lf 19730448423)) (node (lf 14430052505) (lf 891789701160681480) (lf 14430052505) (lf 14430052505)) (lf 3457393) (lf 810733699934355484)) (node (node (lf 12148170899) (lf 8855464081656258527296) (lf 12148170899) (lf 12148170899)) (node (lf 15504007367) (lf 675621317361451028) (lf 15504007367) (lf 15504007367)) (lf 12080070708) (lf 1026906483659063324))) (node (node (node (lf 1695903) (lf 864790092957876276) (lf 1695903) (lf 1695903)) (node (lf 141300197695665) (lf 1035945570495938646) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577781975) (lf 8191210135125922136086) (lf 16577781975) (lf 16577781975)) (lf 1035951068658057312)) (node (node (lf 10604478619) (lf 8855401025763917086774) (lf 10604478619) (lf 10604478619)) (node (lf 13893198023) (lf 1130511268676403222) (lf 13893198023) (lf 13893198023)) (lf 3391789) (lf 8412616101106624823320)) (node (node (lf 1515685) (lf 1080989262411497530) (lf 1515685) (lf 1515685)) (node (lf 630813) (lf 765694409152053256) (lf 630813) (lf 630813)) (lf 3408255) (lf 8855256896282189807644)) (node (node (lf 846777897163571348) (lf 1117002666804346952) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 2040049) (lf 882787999732498454) (lf 2040049) (lf 2040049)) (lf 125356540198966) (lf 9150620974244193681436))) (node (node (node (lf 14161207443) (lf 98963160776756) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 131948912394330) (lf 1613893) (lf 1613893)) (node (lf 2105581) (lf 107764488110112) (lf 2105581) (lf 2105581)) (lf 1117024658043895920)) (node (node (lf 14966579351) (lf 1026920779055136822) (lf 14966579351) (lf 14966579351)) (node (lf 8855446076609906933904) (lf 138001997414432) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3375425) (lf 9150548914451132366872)) (node (node (lf 103915460059277) (lf 8265042170506912530496) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510338081) (lf 891787497707929608) (lf 6510338081) (lf 6510338081)) (lf 819738704125280280) (lf 7896071240443822080028)) (node (node (lf 9076626847213796245654) (lf 9150611991234194735176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69826438324327) (lf 999913475881549904) (lf 69826438324327) (lf 69826438324327)) (lf 15435874362) (lf 963864884029112364))))) (node (node (node (node (node (lf 1204357) (lf 864785693569187884) (lf 1204357) (lf 1204357)) (node (lf 101717107974297) (lf 1080973869248757832) (lf 101717107974297) (lf 101717107974297)) (node (lf 1080995317645164718) (lf 747678904554356756) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 963875882433953856)) (node (node (lf 151736094523413) (lf 900819985864540214) (lf 151736094523413) (lf 151736094523413)) (node (lf 13490495621) (lf 1026943868799320160) (lf 13490495621) (lf 13490495621)) (node (lf 1720444884563640414) (lf 891820483057057824) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 702645109854011416)) (node (node (lf 53330676293657) (lf 1080963973644107830) (lf 53330676293657) (lf 53330676293657)) (node (lf 1728707) (lf 138002266636326) (lf 1728707) (lf 1728707)) (lf 3547567) (lf 1116976278525394968)) (node (node (lf 8707709976289488486564) (lf 9150485886046581620800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 17248821457) (lf 7231871349203642138632) (lf 17248821457) (lf 17248821457)) (lf 963853892201398296) (lf 864776897476165660))) (node (node (node (lf 13221601413) (lf 1116987274044571692) (lf 13221601413) (lf 13221601413)) (node (lf 12953559213) (lf 131948912263244) (lf 12953559213) (lf 12953559213)) (node (lf 679987) (lf 7674728321559367811092) (lf 679987) (lf 679987)) (lf 109960223342664)) (node (node (lf 152837887819799) (lf 8486367065097252634678) (lf 152837887819799) (lf 152837887819799)) (node (lf 44535120453701) (lf 1117019159881777254) (lf 44535120453701) (lf 44535120453701)) (node (lf 3383707) (lf 882809991978319934) (lf 3383707) (lf 3383707)) (lf 8486313005409049673752)) (node (node (lf 99517413499043) (lf 1008916274136809530) (lf 99517413499043) (lf 99517413499043)) (node (lf 12618104422856248573974) (lf 138002266832958) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3506533) (lf 774704901707366428)) (node (node (lf 132504104607917) (lf 1008911876090445888) (lf 132504104607917) (lf 132504104607917)) (node (lf 15369789637) (lf 8191210127429340741640) (lf 15369789637) (lf 15369789637)) (lf 126454307012636) (lf 85769021128732))) (node (node (node (lf 94567664820356) (lf 1035926877187293236) (lf 94567664820356) (lf 94567664820356)) (node (lf 864796144030826654) (lf 131948912394316) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8121147479) (lf 8191102048734865047574) (lf 8121147479) (lf 8121147479)) (lf 1035945571099918422)) (node (node (lf 18143619751945) (lf 100061598548022) (lf 18143619751945) (lf 18143619751945)) (node (lf 1646789) (lf 137998642544660) (lf 1646789) (lf 1646789)) (node (lf 3277089) (lf 7305793463174249873470) (lf 3277089) (lf 3277089)) (lf 83569997725720)) (node (node (lf 15503646887) (lf 117654858416186) (lf 15503646887) (lf 15503646887)) (node (lf 1646745) (lf 6124985639985762959368) (lf 1646745) (lf 1646745)) (lf 3408249) (lf 8855247889082935050268)) (node (node (lf 169328347856932) (lf 1035933475868033088) (lf 169328347856932) (lf 169328347856932)) (node (lf 127008828350631) (lf 101165003014164) (lf 127008828350631) (lf 127008828350631)) (lf 125356405981236) (lf 8412724189696705167388))) (node (node (node (lf 14026940557) (lf 963869282075770932) (lf 14026940557) (lf 14026940557)) (node (lf 1153027620231119024) (lf 1080981566769725526) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 25233924214) (lf 8191246163922941165590) (lf 25233924214) (lf 25233924214)) (lf 123154363039840)) (node (node (lf 103914386186389) (lf 1080963973643976758) (lf 103914386186389) (lf 103914386186389)) (node (lf 16040845519) (lf 16845717658) (lf 16040845519) (lf 16040845519)) (lf 3522869) (lf 83568924131352)) (node (node (lf 1515657) (lf 1117019159478976570) (lf 1515657) (lf 1515657)) (node (lf 69825498701911) (lf 7674521149379438624776) (lf 69825498701911) (lf 69825498701911)) (lf 10470088732) (lf 85767007715356)) (node (node (lf 34638307581975) (lf 963880278534307912) (lf 34638307581975) (lf 34638307581975)) (node (lf 199018987479138) (lf 108861046964256) (lf 199018987479138) (lf 199018987479138)) (lf 131953610063926) (lf 1116978477951549468)))) (node (node (node (node (lf 1335431) (lf 900814491930394668) (lf 1335431) (lf 1335431)) (node (lf 12953526453) (lf 1117002667207360584) (lf 12953526453) (lf 12953526453)) (node (lf 202317723713616) (lf 999880487445200916) (lf 202317723713616) (lf 202317723713616)) (lf 126456722931776)) (node (node (lf 99516339658901) (lf 1008906378532044854) (lf 99516339658901) (lf 99516339658901)) (node (lf 56630687899719) (lf 9150666047623862812768) (lf 56630687899719) (lf 56630687899719)) (node (lf 17249018049) (lf 999907975236206624) (lf 17249018049) (lf 17249018049)) (lf 702645111867277336)) (node (node (lf 11476967587) (lf 1116992771602710582) (lf 11476967587) (lf 11476967587)) (node (lf 1728709) (lf 138001461362750) (lf 1728709) (lf 1728709)) (lf 3457353) (lf 1026904285038542872)) (node (node (lf 11745452199) (lf 1008911876090331200) (lf 11745452199) (lf 11745452199)) (node (lf 7181475939) (lf 7231916385199915925512) (lf 7181475939) (lf 7181475939)) (lf 1080947482513244184) (lf 7896107269240841109532))) (node (node (node (lf 1122439) (lf 819754093328646196) (lf 1122439) (lf 1122439)) (node (lf 12684992669) (lf 1035951066443415628) (lf 12684992669) (lf 12684992669)) (node (lf 2023635) (lf 8191246162823429537812) (lf 2023635) (lf 2023635)) (lf 117656804573260)) (node (node (lf 118208171548823) (lf 864791192469504054) (lf 118208171548823) (lf 118208171548823)) (node (lf 1477224663142154308) (lf 1117024657439916144) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3260681) (lf 936853188446388286) (lf 3260681) (lf 3260681)) (lf 7379517368183718068248)) (node (node (lf 12148056197) (lf 1117002666804314170) (lf 12148056197) (lf 12148056197)) (node (lf 9076798001593970114710) (lf 1130534362313244752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391851) (lf 774704903854850076)) (node (node (lf 8855301943827497320592) (lf 105561572720704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1892455) (lf 909835985507368968) (lf 1892455) (lf 1892455)) (lf 98967589650476) (lf 963856088204754972))) (node (node (node (lf 1302673) (lf 864790089602433076) (lf 1302673) (lf 1302673)) (node (lf 175926223028272) (lf 1080981565830021206) (lf 175926223028272) (lf 175926223028272)) (node (lf 8523800631) (lf 882806692101259286) (lf 8523800631) (lf 8523800631)) (lf 15033172058)) (node (node (lf 84122774184073) (lf 100062672289846) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663170) (lf 137998641659924) (lf 1663170) (lf 1663170)) (node (lf 3260709) (lf 8191246185913173721150) (lf 3260709) (lf 3260709)) (lf 8412580072309605793816)) (node (node (lf 12416589991) (lf 131948912263226) (lf 12416589991) (lf 12416589991)) (node (lf 1117015867253129368) (lf 7305577260705321746440) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3506553) (lf 819740899189112860)) (node (node (lf 103915996995749) (lf 9150666030031676768320) (lf 103915996995749) (lf 103915996995749)) (node (lf 1892581) (lf 111060607664148) (lf 1892581) (lf 1892581)) (lf 1116991672695062580) (lf 9150593952646429409308))) (node (node (node (lf 936845489248239752) (lf 1035926877187440692) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 14161584323) (lf 1117015860944044122) (lf 14161584323) (lf 14161584323)) (node (lf 17249018103) (lf 13557498010) (lf 17249018103) (lf 17249018103)) (lf 15435907174)) (node (node (lf 103364630364300) (lf 8486511180285328752694) (lf 103364630364300) (lf 103364630364300)) (node (lf 62127843418185) (lf 138001863884868) (lf 62127843418185) (lf 62127843418185)) (lf 3506487) (lf 83569997873176)) (node (node (lf 11544125602) (lf 8456585274) (lf 11544125602) (lf 11544125602)) (node (lf 1008928926440472734) (lf 936833394015862792) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 15033491552) (lf 1035913683047759900)) (node (node (lf 105015777091735) (lf 1035937872303833160) (lf 105015777091735) (lf 105015777091735)) (node (lf 16175177901) (lf 12349423756) (lf 16175177901) (lf 16175177901)) (lf 109960223064122) (lf 7896026213243641315372)))) (node (node (node (node (lf 1597603) (lf 94566456328236) (lf 1597603) (lf 1597603)) (node (lf 16711622837) (lf 117654858416204) (lf 16711622837) (lf 16711622837)) (node (lf 16175177937) (lf 8191102047635353419796) (lf 16175177937) (lf 16175177937)) (lf 105562176995392)) (node (node (lf 99516339626117) (lf 1080963973643714614) (lf 99516339626117) (lf 99516339626117)) (node (lf 127008023060679) (lf 1080989262411546724) (lf 127008023060679) (lf 127008023060679)) (node (lf 1157561459784024256) (lf 891813892429758502) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 8412490000317058220056)) (node (node (lf 8338730055520019054755) (lf 105559156588602) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1761367) (lf 138003608846430) (lf 1761367) (lf 1761367)) (lf 3178845) (lf 1035911484293300248)) (node (node (lf 16040583343) (lf 1080969471202000960) (lf 16040583343) (lf 16040583343)) (node (lf 15504007363) (lf 882806691161735176) (lf 15504007363) (lf 15504007363)) (lf 819740903148535836) (lf 900805694495195164))) (node (node (node (lf 1122313) (lf 819754096684089396) (lf 1122313) (lf 1122313)) (node (lf 69823350956087) (lf 123153758814284) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056371) (lf 747680004065984534) (lf 2056371) (lf 2056371)) (lf 15301640268)) (node (node (lf 7895918115861830975622) (lf 8265042165009354391606) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 114912455614661) (lf 137997836353544) (lf 114912455614661) (lf 114912455614661)) (node (lf 3293461) (lf 936856486981271620) (lf 3293461) (lf 3293461)) (lf 819738702179123224)) (node (node (lf 125906229436549) (lf 123151745384506) (lf 125906229436549) (lf 125906229436549)) (node (lf 1761433) (lf 76974941011976) (lf 1761433) (lf 1761433)) (lf 3375473) (lf 6715425576528734748700)) (node (node (lf 3959873587) (lf 1008911878103760960) (lf 3959873587) (lf 3959873587)) (node (lf 13208400242012121219110) (lf 8191291192222633558024) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 11543756844) (lf 8855401011470265925660))) (node (node (node (lf 1433735) (lf 8486367063997741006900) (lf 1433735) (lf 1433735)) (node (lf 106115691389105) (lf 9150593984532266614870) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712130791) (lf 1071957876451164182) (lf 16712130791) (lf 16712130791)) (lf 136348502523994)) (node (node (lf 828746454143238280) (lf 8412679167994082541622) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14027448519) (lf 138000119021590) (lf 14027448519) (lf 14027448519)) (lf 3227943) (lf 900803493458673688)) (node (node (lf 1368201) (lf 1080987063388209210) (lf 1368201) (lf 1368201)) (node (lf 745501) (lf 8781316786604770230280) (lf 745501) (lf 745501)) (lf 3416479) (lf 8412535038512355262492)) (node (node (lf 101716973625493) (lf 1008916274136842312) (lf 101716973625493) (lf 101716973625493)) (node (lf 1974501) (lf 82472767586326) (lf 1974501) (lf 1974501)) (lf 900819990092513334) (lf 8855464061865049227292))) (node (node (node (lf 14161191059) (lf 8412679166894570913844) (lf 14161191059) (lf 14161191059)) (node (lf 15235342531) (lf 1080990361923141722) (lf 15235342531) (lf 15235342531)) (node (lf 2105595) (lf 936839987327189024) (lf 2105595) (lf 2105595)) (lf 126452897923174)) (node (node (lf 12819095707) (lf 8486529194683838267446) (lf 12819095707) (lf 12819095707)) (node (lf 1080987069898670280) (lf 138004682457198) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3440955) (lf 963853889181499416)) (node (node (lf 20133027876) (lf 900825483691229248) (lf 20133027876) (lf 20133027876)) (node (lf 122609909481630) (lf 792708304429383688) (lf 122609909481630) (lf 122609909481630)) (lf 1106046) (lf 85770363158556)) (node (node (lf 7010591510958326464662) (lf 8855446071655795523656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62129856929895) (lf 122058139861086) (lf 62129856929895) (lf 62129856929895)) (lf 737338) (lf 819749698637578284)))) (node (node (node (node (lf 11074084997) (lf 9150611975841031946284) (lf 11074084997) (lf 11074084997)) (node (lf 172627486793778) (lf 123151745499212) (lf 172627486793778) (lf 172627486793778)) (node (lf 974947) (lf 936849887495585812) (lf 974947) (lf 974947)) (lf 109960223211592)) (node (node (lf 6641530511650192507012) (lf 7896071254737473241142) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8486466154191170060422) (lf 1117018060370149476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 3449251) (lf 7674737338654227218470) (lf 3449251) (lf 3449251)) (lf 810731499703140376)) (node (node (lf 1315106070263595045) (lf 1116998268757737530) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 65426780905495) (lf 1130534360165761072) (lf 65426780905495) (lf 65426780905495)) (lf 3514795) (lf 83571340296216)) (node (node (lf 167133284016172) (lf 963875880487796800) (lf 167133284016172) (lf 167133284016172)) (node (lf 195719848542276) (lf 1071957875511640072) (lf 195719848542276) (lf 195719848542276)) (lf 963856091224653852) (lf 85767947386908))) (node (node (node (lf 7379382255801213173892) (lf 963869282075623476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 864796144030826654) (lf 126450951569484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1126035161941164210) (lf 936831191234117654) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 9060728908)) (node (node (lf 1253401) (lf 8855337975369133785142) (lf 1253401) (lf 1253401)) (node (lf 14027399367) (lf 1130512367248523272) (lf 14027399367) (lf 14027399367)) (node (lf 3277079) (lf 1071965575314260038) (lf 3277079) (lf 3277079)) (lf 864774695634288664)) (node (node (lf 19730841639) (lf 131948912148538) (lf 19730841639) (lf 19730841639)) (node (lf 1843401) (lf 936825697434468360) (lf 1843401) (lf 1843401)) (lf 3482023) (lf 7896017197248293535772)) (node (node (lf 12282388643) (lf 9150611986836148224064) (lf 12282388643) (lf 12282388643)) (node (lf 16577847527) (lf 84672328597524) (lf 16577847527) (lf 16577847527)) (lf 105565196386356) (lf 1035913683048022044))) (node (node (node (lf 1695919) (lf 7896107282434980642868) (lf 1695919) (lf 1695919)) (node (lf 869299194305118384) (lf 1080981565830152278) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781943) (lf 7305793441184017317910) (lf 16577781943) (lf 16577781943)) (lf 126458870415456)) (node (node (lf 10470252690) (lf 9150548930943806783542) (lf 10470252690) (lf 10470252690)) (node (lf 14966972619) (lf 1130512368188047382) (lf 14966972619) (lf 14966972619)) (lf 3178801) (lf 900803495471939608)) (node (node (lf 1351817) (lf 1117018059967332410) (lf 1351817) (lf 1351817)) (node (lf 1567305452923486236) (lf 6493929528659879837704) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3441023) (lf 9150404801462079504412)) (node (node (lf 828761849185206420) (lf 109959619117128) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1974473) (lf 891795198987255830) (lf 1974473) (lf 1974473)) (lf 1035927978913873974) (lf 1080949679992946716))) (node (node (node (lf 12013756563) (lf 1080962874132348980) (lf 12013756563) (lf 12013756563)) (node (lf 55530505183301) (lf 136347495776346) (lf 55530505183301) (lf 55530505183301)) (node (lf 2105533) (lf 108863999754272) (lf 2105533) (lf 2105533)) (lf 136348502573176)) (node (node (lf 14966841503) (lf 1035927976967716918) (lf 14966841503) (lf 14966841503)) (node (lf 1080987069898621072) (lf 16845979680) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3408193) (lf 963853891597418520)) (node (node (lf 97318390243469) (lf 8412616123096857378880) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332689952801) (lf 111059801473032) (lf 53332689952801) (lf 53332689952801)) (lf 83571943882776) (lf 864776896402423836)) (node (node (lf 9076653869361651826838) (lf 1026930674659786824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131957436235982) (lf 828744804740546580) (lf 131957436235982) (lf 131957436235982)) (lf 868410) (lf 1008900880973905964))))) (node (node (node (node (node (lf 1335429) (lf 864785694911365164) (lf 1335429) (lf 1335429)) (node (lf 12953526455) (lf 109959619362888) (lf 12953526455) (lf 12953526455)) (node (lf 131407076245678) (lf 101165002129428) (lf 131407076245678) (lf 131407076245678)) (lf 105562176700480)) (node (node (lf 99516339626131) (lf 100060658876470) (lf 99516339626131) (lf 99516339626131)) (node (lf 15369543813) (lf 8855473106447699329120) (lf 15369543813) (lf 15369543813)) (node (lf 1720444884563640382) (lf 936856480001851424) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 702645110793535512)) (node (node (lf 1297071879269613592) (lf 100064014712886) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 1728659) (lf 1130517866820010022) (lf 1728659) (lf 1728659)) (lf 3293509) (lf 83571340165144)) (node (node (lf 8707655931444491223180) (lf 900825487046672448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 140752589668560) (lf 7674593206973476683784) (lf 140752589668560) (lf 140752589668560)) (lf 83571944144920) (lf 8855301932278463594524))) (node (node (node (lf 11074183301) (lf 819754092120686644) (lf 11074183301) (lf 11074183301)) (node (lf 12953559197) (lf 136347495645260) (lf 12953559197) (lf 12953559197)) (node (lf 1666396739890462770) (lf 8191237155624174780436) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1080973870792310856)) (node (node (lf 152837888065559) (lf 864791191127326774) (lf 152837888065559) (lf 152837888065559)) (node (lf 40136939708425) (lf 1117024657037197418) (lf 40136939708425) (lf 40136939708425)) (node (lf 3178761) (lf 111063426482238) (lf 3178761) (lf 3178761)) (lf 8855247886883911794712)) (node (node (lf 125906229436579) (lf 1026930672914726970) (lf 125906229436579) (lf 125906229436579)) (node (lf 14967038151) (lf 1130525565012131902) (lf 14967038151) (lf 14967038151)) (lf 3359079) (lf 7379472334386467536924)) (node (node (lf 12953460881) (lf 1026926274868363328) (lf 12953460881) (lf 12953460881)) (node (lf 15906676933) (lf 8781505937789120135176) (lf 15906676933) (lf 15906676933)) (lf 1080949681536499740) (lf 1080949679992700956))) (node (node (node (lf 94568470151309) (lf 1080962874132086836) (lf 94568470151309) (lf 94568470151309)) (node (lf 105015575691422) (lf 8456585292) (lf 105015575691422) (lf 105015575691422)) (node (lf 8121147447) (lf 101166479491094) (lf 8121147447) (lf 8121147447)) (lf 1080981567373705302)) (node (node (lf 1261025489527685140) (lf 1008906378532192310) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1712329) (lf 137998776762390) (lf 1712329) (lf 1712329)) (node (lf 3178789) (lf 7674728344649111994430) (lf 3178789) (lf 3178789)) (lf 83571339903000)) (node (node (lf 8486322024707295297670) (lf 1080981565829988410) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2039961) (lf 6493920521460625080328) (lf 2039961) (lf 2039961)) (lf 3424633) (lf 819740897981153308)) (node (node (lf 169328347856916) (lf 1080969471202246720) (lf 169328347856916) (lf 169328347856916)) (node (lf 135805189808295) (lf 855765302456598548) (lf 135805189808295) (lf 135805189808295)) (lf 1035926879402246196) (lf 8486511165991677591580))) (node (node (node (lf 11879456905) (lf 98962086920244) (lf 11879456905) (lf 11879456905)) (node (lf 1153027620096901296) (lf 1117010363788755030) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 25233924214) (lf 12349423770) (lf 25233924214) (lf 25233924214)) (lf 15301689444)) (node (node (lf 103914386186381) (lf 1116992771199811638) (lf 103914386186381) (lf 103914386186381)) (node (lf 8781650092566125297862) (lf 138000521707568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3359031) (lf 1008889885857775640)) (node (node (lf 828759099600830600) (lf 126452293746746) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 69825364451415) (lf 8191029983444245594120) (lf 69825364451415) (lf 69825364451415)) (lf 12886007872) (lf 85767947239452)) (node (node (lf 11437512784544503578646) (lf 8855401035659521736776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 24294309995) (lf 114358605185056) (lf 24294309995) (lf 24294309995)) (lf 1116992772206690358) (lf 819749694074175532)))) (node (node (node (node (lf 1597575) (lf 963864884029259820) (lf 1597575) (lf 1597575)) (node (lf 106115288703129) (lf 117653784674380) (lf 106115288703129) (lf 106115288703129)) (node (lf 202317723713584) (lf 7674584206371291693076) (lf 202317723713584) (lf 202317723713584)) (lf 12885770304)) (node (node (lf 10537345173) (lf 1026920777309962294) (lf 10537345173) (lf 10537345173)) (node (lf 179226167279687) (lf 1080987064327864416) (lf 179226167279687) (lf 179226167279687)) (node (lf 17248952545) (lf 1071978764487606304) (lf 17248952545) (lf 17248952545)) (lf 8855139800492854706200)) (node (node (lf 11476983971) (lf 900825483422728250) (lf 11476983971) (lf 11476983971)) (node (lf 1728661) (lf 138001998233670) (lf 1728661) (lf 1728661)) (lf 3490121) (lf 8855464059666025971736)) (node (node (lf 12819226795) (lf 1026926274868248640) (lf 12819226795) (lf 12819226795)) (node (lf 7181492323) (lf 7305703361494888349704) (lf 7181492323) (lf 7181492323)) (lf 1116976279532273688) (lf 900805693421453340))) (node (node (node (lf 1237127) (lf 7896026217641687826484) (lf 1237127) (lf 1237127)) (node (lf 1564735) (lf 123152416637004) (lf 1564735) (lf 1564735)) (node (lf 2023603) (lf 8191291198819703324692) (lf 2023603) (lf 2023603)) (lf 737356)) (node (node (lf 118209782145171) (lf 900819986133090358) (lf 118209782145171) (lf 118209782145171)) (node (lf 1477220814650114056) (lf 1130484879457419272) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3293449) (lf 999903583229689918) (lf 3293449) (lf 3293449)) (lf 819738700165857304)) (node (node (lf 15369412773) (lf 109959619084346) (lf 15369412773) (lf 15369412773)) (node (lf 1843415) (lf 666609719791747080) (lf 1843415) (lf 1843415)) (lf 3441003) (lf 8486276978811053899804)) (node (node (lf 1466419) (lf 8412724209487914467392) (lf 1466419) (lf 1466419)) (node (lf 61029808365639) (lf 7674737322161552801800) (lf 61029808365639) (lf 61029808365639)) (lf 100067101294636) (lf 8265105201110486532124))) (node (node (node (lf 1433745) (lf 7896071253637961613364) (lf 1433745) (lf 1433745)) (node (lf 175926223028256) (lf 1117010363385856086) (lf 175926223028256) (lf 175926223028256)) (node (lf 7986798679) (lf 891813891356016662) (lf 7986798679) (lf 7986798679)) (lf 15301640282)) (node (node (lf 12416393367) (lf 1080963973643862070) (lf 12416393367) (lf 12416393367)) (node (lf 13826089154) (lf 1130512368053829652) (lf 13826089154) (lf 13826089154)) (node (lf 3309861) (lf 8781587032269226901566) (lf 3309861) (lf 3309861)) (lf 864774698452910104)) (node (node (lf 1450151) (lf 8456454202) (lf 1450151) (lf 1450151)) (node (lf 6376087635) (lf 909808497716264968) (lf 6376087635) (lf 6376087635)) (lf 3539321) (lf 7896026204447548293148)) (node (node (lf 103915996995733) (lf 1080969472141819968) (lf 103915996995733) (lf 103915996995733)) (node (lf 1974503) (lf 936830095749414932) (lf 1974503) (lf 1974503)) (lf 98965107228724) (lf 1008892086894460956))) (node (node (node (lf 10134659219) (lf 98963160662068) (lf 10134659219) (lf 10134659219)) (node (lf 15235326147) (lf 123153758814298) (lf 15235326147) (lf 15235326147)) (node (lf 2040055) (lf 936838887815544864) (lf 2040055) (lf 2040055)) (lf 1080990363466727526)) (node (node (lf 846763051944411276) (lf 1008906379203444790) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 62128917192781) (lf 138001998102598) (lf 62128917192781) (lf 62128917192781)) (lf 3522871) (lf 1080947480969445400)) (node (node (lf 11678343330) (lf 1117024657037197370) (lf 11678343330) (lf 11678343330)) (node (lf 123160269340830) (lf 999883788799164424) (lf 123160269340830) (lf 123160269340830)) (lf 15436144742) (lf 85769020981276)) (node (node (lf 135802505339063) (lf 109958277054536) (lf 135802505339063) (lf 135802505339063)) (node (lf 15906676909) (lf 107763549175876) (lf 15906676909) (lf 15906676909)) (lf 13422362682) (lf 8264961094718503436332)))) (node (node (node (node (lf 873787397950718084) (lf 8412679162496524402732) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12953526425) (lf 1080981565829988428) (lf 12953526425) (lf 12953526425)) (node (lf 16175177905) (lf 7674638249566820237332) (lf 16175177905) (lf 16175177905)) (lf 12885934144)) (node (node (lf 10537312389) (lf 1116992771199549494) (lf 10537312389) (lf 10537312389)) (node (lf 127008023044291) (lf 1117018059967381604) (lf 127008023044291) (lf 127008023044291)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075)) (lf 774702705905336344)) (node (node (lf 1351717) (lf 1026926274868150330) (lf 1351717) (lf 1351717)) (node (lf 52232641470487) (lf 138004682588270) (lf 52232641470487) (lf 52232641470487)) (lf 3162463) (lf 9150620972045170425880)) (node (node (lf 1450033) (lf 1116998268757835840) (lf 1450033) (lf 1450033)) (node (lf 15504007331) (lf 891813890416492552) (lf 15504007331) (lf 15504007331)) (lf 85770967138332) (lf 9150485866255372320796))) (node (node (node (lf 17716936713) (lf 864790088797077556) (lf 17716936713) (lf 17716936713)) (node (lf 69823216705591) (lf 125351439925324) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859795) (lf 101165136347158) (lf 1859795) (lf 1859795)) (lf 15435874380)) (node (node (lf 7896026202252887867526) (lf 8412616117599299239990) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13490512069) (lf 138000118906888) (lf 13490512069) (lf 13490512069)) (node (lf 3162391) (lf 1071964475802632260) (lf 3162391) (lf 3162391)) (lf 8855256894083166552088)) (node (node (lf 8412526040113556504708) (lf 125351037075514) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15101255833) (lf 93467884716040) (lf 15101255833) (lf 15101255833)) (lf 3408241) (lf 810733698726395932)) (node (node (lf 12282405043) (lf 8486529200181396406336) (lf 12282405043) (lf 12282405043)) (node (lf 13208400238163494748198) (lf 8781587002582412951560) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 819754097288069172) (lf 963856090620674076))) (node (node (node (lf 1695879) (lf 864790091615698996) (lf 1695879) (lf 1695879)) (node (lf 141300197744825) (lf 1026938369899003990) (lf 141300197744825) (lf 141300197744825)) (node (lf 16712130775) (lf 7231979443291280621590) (lf 16712130775) (lf 16712130775)) (lf 16643981402)) (node (node (lf 87421711769747) (lf 8486466144289054965814) (lf 87421711769747) (lf 87421711769747)) (node (lf 14966989007) (lf 1130500273559961622) (lf 14966989007) (lf 14966989007)) (lf 3260711) (lf 7896107267041817853976)) (node (node (lf 11879620745) (lf 123153758814266) (lf 11879620745) (lf 11879620745)) (node (lf 794701) (lf 693636815114125320) (lf 794701) (lf 794701)) (lf 3359103) (lf 8486322014807327686684)) (node (node (lf 103915996881045) (lf 109958276939848) (lf 103915996881045) (lf 103915996881045)) (node (lf 2040037) (lf 93468555837462) (lf 2040037) (lf 2040037)) (lf 100064618446902) (lf 1026906485403975708))) (node (node (node (lf 10403111059) (lf 963869284760207412) (lf 10403111059) (lf 10403111059)) (node (lf 14161633475) (lf 1117019159478976602) (lf 14161633475) (lf 14161633475)) (node (lf 2056429) (lf 999890383049900064) (lf 2056429) (lf 2056429)) (lf 15436071014)) (node (node (lf 14966579355) (lf 1026920777712959542) (lf 14966579355) (lf 14966579355)) (node (lf 1008921229322158224) (lf 16845717536) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3473723) (lf 8265105198911463276568)) (node (node (lf 97318390292621) (lf 7896107289032050409536) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843297) (lf 101164196823048) (lf 1843297) (lf 1843297)) (lf 702645113813434392) (lf 7379562406379015110684)) (node (node (lf 9076653869361651925158) (lf 9150593976835685220424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69826572574827) (lf 891817189219811390) (lf 69826572574827) (lf 69826572574827)) (lf 15301640250) (lf 900814488306401324)))) (node (node (node (node (lf 13221568645) (lf 9150620983040286703660) (lf 13221568645) (lf 13221568645)) (node (lf 21072691259) (lf 125351037190220) (lf 21072691259) (lf 21072691259)) (node (lf 974899) (lf 7305766418486741418004) (lf 974899) (lf 974899)) (lf 1008916276754251848)) (node (node (lf 1237015) (lf 864791190053584950) (lf 1237015) (lf 1237015)) (node (lf 8486466157489772093574) (lf 1117019159479009382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 3482023) (lf 8191246172719034187814) (lf 3482023) (lf 3482023)) (lf 7379508360984463310872)) (node (node (lf 160535408902181) (lf 109956263641146) (lf 160535408902181) (lf 160535408902181)) (node (lf 12618104422856248672326) (lf 138001998348358) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375461) (lf 9150666008041444212760)) (node (node (lf 16174686383) (lf 8855401031261475225664) (lf 16174686383) (lf 16174686383)) (node (lf 195719848542244) (lf 7231979435594699227144) (lf 195719848542244) (lf 195719848542244)) (lf 123155772080156) (lf 1008892084881031196))) (node (node (node (lf 95118293049477) (lf 98962086772788) (lf 95118293049477) (lf 95118293049477)) (node (lf 105565935550638) (lf 1080990361923141708) (lf 105565935550638) (lf 105565935550638)) (node (lf 2023543) (lf 999881586956828694) (lf 2023543) (lf 2023543)) (lf 117656804606038)) (node (node (lf 18143619768341) (lf 9150485880549023481910) (lf 18143619768341) (lf 18143619768341)) (node (lf 1646791) (lf 138002266390536) (lf 1646791) (lf 1646791)) (node (lf 3424537) (lf 114362766786640) (lf 3424537) (lf 3424537)) (lf 900803493190123544)) (node (node (lf 161635054829607) (lf 136347495530554) (lf 161635054829607) (lf 161635054829607)) (node (lf 2040033) (lf 999876092217769992) (lf 2040033) (lf 2040033)) (lf 3359091) (lf 810733700873879580)) (node (node (lf 12282388627) (lf 1026926276613275712) (lf 12282388627) (lf 12282388627)) (node (lf 16040911047) (lf 81373255958548) (lf 16040911047) (lf 16040911047)) (lf 900818890580885556) (lf 85769021243420))) (node (node (node (lf 927837191354318982) (lf 8412616116499787612212) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 9445602264933595545776) (lf 1117010363385987158) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577650871) (lf 7674728322658879438870) (lf 16577650871) (lf 16577650871)) (lf 1080987064931844192)) (node (node (lf 10604470418) (lf 963870384271835190) (lf 10604470418) (lf 10604470418)) (node (lf 16040714443) (lf 138002266505238) (lf 16040714443) (lf 16040714443)) (lf 3244337) (lf 8855337958876459368472)) (node (node (lf 12416589961) (lf 125352782102586) (lf 12416589961) (lf 12416589961)) (node (lf 1826911) (lf 828744803935240200) (lf 1826911) (lf 1826911)) (lf 3473791) (lf 819740902544556060)) (node (node (lf 846776247694688404) (lf 8265105225299742343240) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2040009) (lf 936831195261042710) (lf 2040009) (lf 2040009)) (lf 126456051843126) (lf 1116978477548781596))) (node (node (node (lf 1220629) (lf 1008905281033994292) (lf 1220629) (lf 1220629)) (node (lf 178125984563269) (lf 8456585306) (lf 178125984563269) (lf 178125984563269)) (node (lf 1941693) (lf 114361557975072) (lf 1941693) (lf 1941693)) (lf 16644030584)) (node (node (lf 35736342732825) (lf 8855473083357955145782) (lf 35736342732825) (lf 35736342732825)) (node (lf 1728595) (lf 138002668584992) (lf 1728595) (lf 1728595)) (lf 3440961) (lf 1008889885857890328)) (node (node (lf 130304007577741) (lf 8486403099391829803072) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223393) (lf 936823494652723208) (lf 6510223393) (lf 6510223393)) (lf 864774700399067160) (lf 8265006121918684200988)) (node (node (lf 9076653868811560468630) (lf 1035937872572366920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131957436235950) (lf 7305586274501646270484) (lf 131957436235950) (lf 131957436235950)) (lf 16107044922) (lf 94565114003500))))) (node (node (node (node (node (lf 1597573) (lf 900814488574951468) (lf 1597573) (lf 1597573)) (node (lf 106115288719513) (lf 9150666034429723279432) (lf 106115288719513) (lf 106115288719513)) (node (lf 1974385) (lf 891794094777696276) (lf 1974385) (lf 1974385)) (lf 125357211287616)) (node (node (lf 10537312403) (lf 963870381587251254) (lf 10537312403) (lf 10537312403)) (node (lf 1026930679425286276) (lf 9150621011627589025888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1720444884563509310) (lf 999906875724562464) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 8264843990133075312664)) (node (node (lf 1297089471455658008) (lf 9150666024534118629430) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 14430134467) (lf 138000521838640) (lf 14430134467) (lf 14430134467)) (lf 3162439) (lf 8855446045267516456984)) (node (node (lf 8707709976289488437388) (lf 963875879145537600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1859683) (lf 8191102041038283653128) (lf 1859683) (lf 1859683)) (lf 1008889888475185176) (lf 864776898818342940))) (node (node (node (lf 13221666949) (lf 7084369478396991160372) (lf 13221666949) (lf 13221666949)) (node (lf 12685058221) (lf 8456454220) (lf 12685058221) (lf 12685058221)) (node (lf 2056439) (lf 909835986312675348) (lf 2056439) (lf 2056439)) (lf 1117002667811340360)) (node (node (lf 100615582834835) (lf 8855301946572114755638) (lf 100615582834835) (lf 100615582834835)) (node (lf 44535120453641) (lf 131949851967594) (lf 44535120453641) (lf 44535120453641)) (node (lf 3211529) (lf 855785096081817648) (lf 3211529) (lf 3211529)) (lf 819738698957897752)) (node (node (lf 12148121765) (lf 109958276907066) (lf 12148121765) (lf 12148121765)) (node (lf 16577716439) (lf 138002266898502) (lf 16577716439) (lf 16577716439)) (lf 3424615) (lf 774704902915325980)) (node (node (lf 16174817457) (lf 1080969471202115648) (lf 16174817457) (lf 16174817457)) (node (lf 15369543845) (lf 8191237149027105013768) (lf 15369543845) (lf 15369543845)) (lf 1116978478555529244) (lf 1116978477548535836))) (node (node (node (lf 94568470126724) (lf 98964502691892) (lf 94568470126724) (lf 94568470126724)) (node (lf 1581121) (lf 131949851967564) (lf 1581121) (lf 1581121)) (node (lf 8523800679) (lf 111062084141078) (lf 8523800679) (lf 8523800679)) (lf 1117010364392734806)) (node (node (lf 1261025489527685128) (lf 1026920777310109750) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 13826089154) (lf 16845471776) (lf 13826089154) (lf 13826089154)) (node (lf 3195173) (lf 8191237178713918963774) (lf 3195173) (lf 3195173)) (lf 7379562404179991855128)) (node (node (lf 11879637157) (lf 117656200593466) (lf 11879637157) (lf 11879637157)) (node (lf 16711950537) (lf 828743704423596040) (lf 16711950537) (lf 16711950537)) (lf 3449251) (lf 7084369465202851627036)) (node (node (lf 1387137825643986964) (lf 1116998268758081600) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076870067985174806694) (lf 882786900220870676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 126455917625396) (lf 1008892085552283676))) (node (node (node (lf 14026940553) (lf 1008905279020564532) (lf 14026940553) (lf 14026940553)) (node (lf 13356277955) (lf 123152416637018) (lf 13356277955) (lf 13356277955)) (node (lf 25233924214) (lf 13557383322) (lf 25233924214) (lf 25233924214)) (lf 131956697071716)) (node (node (lf 103914386137229) (lf 100064014581814) (lf 103914386137229) (lf 103914386137229)) (node (lf 1712209) (lf 16845832346) (lf 1712209) (lf 1712209)) (lf 3408183) (lf 1026904284635693080)) (node (node (lf 95669055742114) (lf 131948912394298) (lf 95669055742114) (lf 95669055742114)) (node (lf 1576329145255452762) (lf 84671522406408) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 13422878792) (lf 1008892084880883740)) (node (node (lf 11437512780695877238806) (lf 9150548940839411433544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 24294285410) (lf 101166210973734) (lf 24294285410) (lf 24294285410)) (lf 100064618856502) (lf 7379517379178834346028)))) (node (node (node (node (lf 1335443) (lf 94564040409132) (lf 1335443) (lf 1335443)) (node (lf 136902151184565) (lf 1008923970718318668) (lf 136902151184565) (lf 136902151184565)) (node (lf 202317723467824) (lf 7305658332095684329492) (lf 202317723467824) (lf 202317723467824)) (lf 131954281152576)) (node (node (lf 99516071190661) (lf 1035927976698921014) (lf 99516071190661) (lf 99516071190661)) (node (lf 179227241021511) (lf 1117015861346893920) (lf 179227241021511) (lf 179227241021511)) (node (lf 17248952513) (lf 8781505953182282924068) (lf 17248952513) (lf 17248952513)) (lf 9150287705672744402968)) (node (node (lf 12013887651) (lf 105558217064506) (lf 12013887651) (lf 12013887651)) (node (lf 1613973) (lf 16845979818) (lf 1613973) (lf 1613973)) (lf 3359063) (lf 9150611964845915668504)) (node (node (lf 16040452267) (lf 1035933474257207360) (lf 16040452267) (lf 16040452267)) (node (lf 15369789635) (lf 7674638242969750470664) (lf 15369789635) (lf 15369789635)) (lf 136349643374616) (lf 8265042150715703230492))) (node (node (node (lf 1368199) (lf 8264961099116549947444) (lf 1368199) (lf 1368199)) (node (lf 35738356244535) (lf 1080987063388209228) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056419) (lf 8781587009179482718228) (lf 2056419) (lf 2056419)) (lf 123154362794060)) (node (node (lf 118209782210711) (lf 7896107283534492270646) (lf 118209782210711) (lf 118209782210711)) (node (lf 1477224663142154248) (lf 1130485978969063432) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3195157) (lf 1071961177267748926) (lf 3195157) (lf 3195157)) (lf 8412535036313332006936)) (node (node (lf 99517413499013) (lf 117653516156986) (lf 99517413499013) (lf 99517413499013)) (node (lf 1761481) (lf 675616919046504456) (lf 1761481) (lf 1761481)) (lf 3457387) (lf 9150359765465805717532)) (node (node (lf 3691421747) (lf 1008911876761583680) (lf 3691421747) (lf 3691421747)) (node (lf 61029808136231) (lf 8191246156226359771144) (lf 61029808136231) (lf 61029808136231)) (lf 11543199788) (lf 8412679153700431380508))) (node (node (node (lf 1695889) (lf 8265006135112823734324) (lf 1695889) (lf 1695889)) (node (lf 175926222913568) (lf 117656200626262) (lf 175926222913568) (lf 175926222913568)) (node (lf 7986798647) (lf 936849887629803542) (lf 7986798647) (lf 7986798647)) (lf 126452897726554)) (node (node (lf 10268876937) (lf 1116992771199696950) (lf 10268876937) (lf 10268876937)) (node (lf 5436448837) (lf 138002266488852) (lf 5436448837) (lf 5436448837)) (node (lf 3162407) (lf 7674737355146901635140) (lf 3162407) (lf 3162407)) (lf 9150449835259330035736)) (node (node (lf 12416508041) (lf 1026943867054456890) (lf 12416508041) (lf 12416508041)) (node (lf 794715) (lf 7674512142180183867400) (lf 794715) (lf 794715)) (lf 3187075) (lf 819740900128636956)) (node (node (lf 99517816152213) (lf 1116998269160849472) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040039) (lf 999880490532716564) (lf 2040039) (lf 2040039)) (lf 12080627764) (lf 8486529180390187106332))) (node (node (node (lf 10403094675) (lf 1080962874132234292) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 125352782102618) (lf 13624729795) (lf 13624729795)) (node (lf 16712130745) (lf 101166210138144) (lf 16712130745) (lf 16712130745)) (lf 1117019160485757030)) (node (node (lf 103364630315148) (lf 8855446061760190873654) (lf 103364630315148) (lf 103364630315148)) (node (lf 62128917192777) (lf 16845979802) (lf 62128917192777) (lf 62128917192777)) (lf 3359035) (lf 1116976278525280280)) (node (node (lf 1417261) (lf 131949851967546) (lf 1417261) (lf 1417261)) (node (lf 123160269275294) (lf 738665108095631368) (lf 123160269275294) (lf 123160269275294)) (lf 16107233392) (lf 1080949679992553500)) (node (node (lf 101717107859607) (lf 1080973869248626760) (lf 101717107859607) (lf 101717107859607)) (node (lf 131957302001836) (lf 104465953816638) (lf 131957302001836) (lf 131957302001836)) (lf 622650) (lf 819749697295401004)))) (node (node (node (node (lf 9463472261) (lf 963864885371519020) (lf 9463472261) (lf 9463472261)) (node (lf 9150449853405433594008) (lf 1117010363385823308) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17248952529) (lf 855785094202769428) (lf 17248952529) (lf 17248952529)) (lf 109960223096904)) (node (node (lf 12147990677) (lf 7379562420672666271798) (lf 12147990677) (lf 12147990677)) (node (lf 7896134315035445444742) (lf 9150666049822886068324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 3252619) (lf 8191210143922015158310) (lf 3252619) (lf 3252619)) (lf 9150359763266782461976)) (node (node (lf 55528894341157) (lf 1035933474257109050) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834326425623) (lf 1130507971886301232) (lf 47834326425623) (lf 47834326425623)) (lf 3318163) (lf 1080947480969691160)) (node (node (lf 62126769446957) (lf 105561572606016) (lf 62126769446957) (lf 62126769446957)) (node (lf 1035953273856082082) (lf 936849886690279432) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 900805696441352220) (lf 900805695837372444))) (node (node (node (lf 145140366901257) (lf 900818886352912436) (lf 145140366901257) (lf 145140366901257)) (node (lf 1432213954964701238) (lf 1080989262411497548) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1859763) (lf 882787994900365334) (lf 1859763) (lf 1859763)) (lf 136348502523980)) (node (node (lf 7896026205551489900678) (lf 8486403093894271664182) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 13490512069) (lf 138001058430984) (lf 13490512069) (lf 13490512069)) (node (lf 3211543) (lf 936857586492899398) (lf 3211543) (lf 3211543)) (lf 9150404799263056248856)) (node (node (lf 1368103) (lf 126450682921018) (lf 1368103) (lf 1368103)) (node (lf 16711868617) (lf 101164466110472) (lf 16711868617) (lf 16711868617)) (lf 3441009) (lf 7084360458003596869660)) (node (node (lf 12148170915) (lf 1026926275271098432) (lf 12148170915) (lf 12148170915)) (node (lf 16040911075) (lf 8781650052977196253192) (lf 16040911075) (lf 16040911075)) (lf 100067638165556) (lf 1008892084881145884))) (node (node (node (lf 1433759) (lf 8855301945472603127860) (lf 1433759) (lf 1433759)) (node (lf 106115557171377) (lf 1035945569153761366) (lf 106115557171377) (lf 106115557171377)) (node (lf 16712130743) (lf 7305766419586253045782) (lf 16712130743) (lf 16712130743)) (lf 9060728922)) (node (node (lf 86871888846994) (lf 963870382929657910) (lf 86871888846994) (lf 86871888846994)) (node (lf 16040730831) (lf 1130507970141470742) (lf 16040730831) (lf 16040730831)) (lf 3309863) (lf 8265042148516679974936)) (node (node (lf 1450149) (lf 125351439925306) (lf 1450149) (lf 1450149)) (node (lf 794653) (lf 675614713043927048) (lf 794653) (lf 794653)) (lf 3383707) (lf 819740901202378780)) (node (node (lf 846777897163571364) (lf 1080973869248512072) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1876169) (lf 101165137231894) (lf 1876169) (lf 1876169)) (lf 963870384875814966) (lf 1035913683316555804))) (node (node (node (lf 12013723795) (lf 1008905279020679220) (lf 12013723795) (lf 12013723795)) (node (lf 8338874188302428700867) (lf 126452293746778) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056381) (lf 104465953177632) (lf 2056381) (lf 2056381)) (lf 136348502524010)) (node (node (lf 12819095703) (lf 8855464076158700388406) (lf 12819095703) (lf 12819095703)) (node (lf 1080978823360086160) (lf 138001460477984) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3277119) (lf 963853890255241240)) (node (node (lf 95119232770189) (lf 900825484630753344) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510338129) (lf 882780298318970888) (lf 6510338129) (lf 6510338129)) (lf 810731504870522904) (lf 864776895462899740)) (node (node (lf 9076653869361651925142) (lf 1008916276150272072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69826572574823) (lf 999907978323411014) (lf 69826572574823) (lf 69826572574823)) (lf 126452897726522) (lf 94563100737580)))) (node (node (node (node (lf 10000375941) (lf 1035922480751755308) (lf 10000375941) (lf 10000375941)) (node (lf 21072666674) (lf 126450683035724) (lf 21072666674) (lf 21072666674)) (node (lf 811091) (lf 7674701299961603538964) (lf 811091) (lf 811091)) (lf 1026930675263766600)) (node (node (lf 47832447000599) (lf 8265006136212335362102) (lf 47832447000599) (lf 47832447000599)) (node (lf 8486466157489704943750) (lf 126452293779558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 3514795) (lf 108864000573510) (lf 3514795) (lf 3514795)) (lf 810731500911099928)) (node (node (lf 12148056227) (lf 963880277192015930) (lf 12148056227) (lf 12148056227)) (node (lf 12618104422856248672278) (lf 16845979832) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391845) (lf 1080947481909264408)) (node (node (lf 12953460909) (lf 9150548936441364922432) (lf 12953460909) (lf 12953460909)) (node (lf 1603336999258325028) (lf 7305766411889671651336) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1026906486007955484) (lf 1026906483658948636))) (node (node (node (lf 774704907479523460) (lf 1008905279020417076) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 105565935550622) (lf 1117019159478976588) (lf 105565935550622) (lf 105565935550622)) (node (lf 8523817079) (lf 7674584207470803320854) (lf 8523817079) (lf 8523817079)) (lf 1008923973335646294)) (node (node (lf 13745439023113) (lf 900819989488533558) (lf 13745439023113) (lf 13745439023113)) (node (lf 14027399365) (lf 1130517864806744072) (lf 14027399365) (lf 14027399365)) (node (lf 3490073) (lf 999913478834339920) (lf 3490073) (lf 3490073)) (lf 1008889885857628184)) (node (node (lf 161635054829607) (lf 8456339514) (lf 161635054829607) (lf 161635054829607)) (node (lf 1843353) (lf 5534689829625983565832) (lf 1843353) (lf 1843353)) (lf 3252619) (lf 8264952078723155656732)) (node (node (lf 1482805) (lf 1035933474525855808) (lf 1482805) (lf 1482805)) (node (lf 16577781959) (lf 747678911399510036) (lf 16577781959) (lf 16577781959)) (lf 963869285364187188) (lf 1080949679992815644))) (node (node (node (lf 9731940489) (lf 9150485879449511854132) (lf 9731940489) (lf 9731940489)) (node (lf 1153027620231151800) (lf 117656200757334) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1117028512710705334) (lf 8191237156723686408214) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1117015861950873696)) (node (node (lf 1286173) (lf 1008906378532306998) (lf 1286173) (lf 1286173)) (node (lf 14966972615) (lf 1130517865746268182) (lf 14966972615) (lf 14966972615)) (lf 3375413) (lf 9150485864056349065240)) (node (node (lf 1515697) (lf 126450951569466) (lf 1515697) (lf 1515697)) (node (lf 53332690034775) (lf 7010438362724686807048) (lf 53332690034775) (lf 53332690034775)) (lf 3539327) (lf 864776894657544220)) (node (node (lf 846777897163456660) (lf 8412679177889687191624) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1117024664420122824) (lf 104463940550718) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 12214681654) (lf 85770363551772))) (node (node (node (lf 29139004497941) (lf 1026919679543509044) (lf 29139004497941) (lf 29139004497941)) (node (lf 13490495683) (lf 131949851967578) (lf 13490495683) (lf 13490495683)) (node (lf 140754267504828) (lf 122058139484192) (lf 140754267504828) (lf 140754267504828)) (lf 6641530511643681980440)) (node (node (lf 53328528777241) (lf 9150620988537844842550) (lf 53328528777241) (lf 53328528777241)) (node (lf 6107619411) (lf 138000119152678) (lf 6107619411) (lf 6107619411)) (lf 3473729) (lf 83569997987864)) (node (node (lf 130303739076749) (lf 900825485704495168) (lf 130303739076749) (lf 130303739076749)) (node (lf 1585320401457250336) (lf 999873890375434248) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 900803497418096664) (lf 8412580074508629049372)) (node (node (lf 106115288719541) (lf 8855473093253559795784) (lf 106115288719541) (lf 106115288719541)) (node (lf 1080995317645164718) (lf 7674521155976508391444) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 136348502523962) (lf 1116987273641410604))))))
set_option maxRecDepth 524288 in
private def p19184 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b8a30ac6151a1a2c3a26bcadb09ae2b3230acaef15ca05d406e806f16062b7456784d783c602fc26b410595a6041457a42e585ca0b6c02d861485cb0a240ba80dd00220b9c16582e4885f0b6c5798ae1075e0a24213842f078e2bc424086748c2b05d45778b0f1a7a03722e8c6150ba12b2e10481f4958f00441654ac585b60b224d5c2d506e525360f184d69227063c0b6801305ba0b3211bc481046d227606080a2820b0304082417580b2015c0ba8ae302da004c1668aee8c83025c18846158c2a08bc119894c8ba322744d58235122512d625280348953109c239843115ea2c3c2548cf91a920c64195838516220dec320417582ea016402b84b515fe05b400982cd160512d66868b1482eb2b9402b8ac502ea2b940798ac515ae2b4425a8433084e04dc0fe847708e6098456a82490ba12b1625a8ae509ae352c0608acb15b22b1a444c0c109af222428b84d70271222625680348c2b239c118888889ef14c427b44b5896a03cc572847708e62b4456b8ac504c22c5c12485e9046a1852562cae500ae05d65698175158912d607981e315ee030401a84a50a9e12d40798af7018203d459280a306322c8467c8b22962f2c5c0f18ad496130624584417582ea05a26b0c4fd049d352e05f8d4a9abb06241204d5b8462092a6acc55909e3154c2784105820a028425c84c09a97030c56844fd8a8a13f2686c10d031605b2277cd0d09dd15162a385449a8f2b945734d4583620712585c0dd001e2c2c0b6805b05922c8a696c163157113e612584f909dd051e0a381f49a37346c0e14d2988920d8c2434b278362070a586cac9161303cc1224b0782d605a4007805701b92bf627185030a9a337257cc43f1aad2b960788d2c95b301bc07080da9593064c0c48176957f06cc11a821a8aab155c2aa8d20894706c410d84a309dd19ae02f8d4a89a7012c69444a9961e33e458644978a7e134a24ac4c10a7e12a2163c0c1020905de0bb8ac91606351458382c715fd05de6a28ac902ee2c1a163c18d02da004c16680590482081412241778cd635140bb8ae502c60b1c67c8add157a2b6424b819b07e6125224bc4dd092e12a455f4ad982de34bc58742c782c60b1a55acd4702750b1e0bb8d45058e2b2455a8abd164e125609d84cf092a129455fc03501822bea55ac1771a8a0b1c6ac866b08ea11cc55a83af07e60fe455d8d55157e1c7a55ac13b099e12542528ab5157600d455fc0c115f12ad6267849509b62b646a4817715ca2afc204819b02de34bc55a4ad9899e12542528d47006a0a9c0608d4915f90b1e56e8aaf15b60ebc09d8d47054e0a9456f82c715b119ae5648b091a8a356c3358b0f031a09040798aee8cd705dc217842719f20f1c6ae818d15fe2c341d7866a9abb33e421884270482016407d82cd0656004c0b68d5d15fd356e56e8ad3031a05b4120801300b20b32584cd4515922c2456e8d6115a52c266a28ac902ee10bc2138d5b19f20f1c5848aff1ac306340b68013160e0b341028d5f80b20912584c433084e35840fc8b091abd35861028d5f00b6063416680111a6e2b8a6afccf90862109c122805901f60b34195801302da35765868b13075e0c6452b4d5b961e06340b6800f1a6e2bba6acc215041208f26abcd1b08c92c9e58183af164d35566a484189aa72b8457783af19f22bb26a8cce10a39353e03180429a9b018c01180429a8b03dc23b84731a8a0634120824503d609926a5c017007d352616882c89a8f133c24a84a50071351607b8d2d15c52c260c68b089a87135c28b85089a8305bc0214b0788ee11cc219842703f2099411e4ae5960e03cc5724b0795ca2c1c69fc0dd031a34f6007816c9a7306340b644b98a7e12e258dc54f09692b260c88ac9162b05445844ac9821a05b20bbcac91a7205dc58d8175162905de0bb8d3908ee11d40ca8183031a05b40078d3715e505de5648d3902ee2c5269dc54f099d141e2a785069a7334bc58a4d3781e6037225dc4bb0a62135269ac4b50a9e1292699c551095d126624c84d69a631564295c5530a5534be0c681689a5b01d406e4d2b82ae0992694c01f007d338e0258539809a091224ec49d0a7113b60968cf6847f10fc671423d847e015c11e44a1894213b2683cd0709dd349e6888d2589461552691c44108c5348621f84869a07340c2774d1f8362347623381c51a37150c270c55309c1126e2a2849b09fa092a251c4a30a82119a68cc44d05160c7268bc1b503b1345603e81c49a2710fc23344f9894613e2688c44b090d343e081824c9a1b128c27c824c9a1709340f28d0989f213962ab84e49a0f155c26f4d05835e071225fc09f03c9127e24f84be9a07155c2a04d01893613a40f2450f8aae143a1cbc00f00220e5a67fc451063f027c18f4cfd8316059a67dc5550aae14ca17dc5450a8e1462179c2f3009e0bea67cc2d904de0b3267bc20b19eb08840eb4cf3844611fa678c055002933be01882d9052d145616d82cc86db153c28a42c784d20b1a1b4c36d00b20da2160c02b00ce0b0401d42c785a20b1a676c22b08fd33ae112847e99d311941ce8ce78a86147e2a9851e83ef10e421580f101e607da672c43f078e0fc4671c465090a1504670c5570aa9337e221846699bb11142334cdb86060c1400a4cd9832e103a66bc1b3045e086266ac10d03160512669c28b0555) (ReplayFast.packedGroup 6 0x90a6d5c1d1044a023410b4da989c2070a6d3c3890735342e68584689b4b0e941434da380aa01441b84da19b362e526cfc223034609926cbc2e90b012d260188b49054e0aa46104b49806200ac5a582a31691362e016802b1b2d32fe2388cbf00aa0144198834106e2362c30ec61d069e186a6c5cd8b00560a9c5cc4d9d861e30626cdc2a7055232c2146c4a50a0e0a326ccc3ed08fd36262c382ef0b1532fe02a80511b1232fa6cbc13f1b2e2d1c016802b16bb02f45ae4d97805a04fc25dc02b16e904fe09f80c101862fea09fcc05017e30d2052c13f0976029265fc4710682364c65f4d95818231fa6c9c05500920bd26c8c54705f1363e05f80c118153636016802b16ca2dfc05e8b509b1700c465c4d8986620dc26c3c24b1b0b14042af4d838c3a15fc08186008a2303040618bfe89d714442754d81806200b40158c4d172a030463d4d7f8b1215fc14585828b8f0fb409885c703ad35f6017802d036a07e2627c02d0056313c5cb80c118f93426153828c80bf34241264017802e017c01d42e185c20a626bdc04f009a10126bcc269059935de070865a9aeb040c56bcad708d1038e071865a988f00bc0168c470af135ce2a1851f073535c6029800b02ce00bc62385e49adf0c046b6c45d087533ce2488cf29ad70e2c1cd4d6984f60e6a558c47d01d62ac40744d67837202240ee4d6587e60e341f04d63846609326a9c023008d352e65a8b9b054a32ea6a3c1270301350e09381de9a7b0bac2054d2d848a0972693cce10909342e2a184e11a892bf60d7807f0389071e0d78afd038d329611a823e9923150c2708b26897f114425f4c47994a311c0f18c90876f0edc21d4d01893a102a27ac21f07c6149427a4cef87160e72673cd010ab512860f284a10a99335611280ea822311140d9822f1a15043e087811108752cae6a7822b00812ace1338ab2965303cc06b4b25888e1212591c2e105392c8600d803a8aab15542a04b1f871633a258cc3a1162f339c2324b1587160e7a588c40d093a1522585cad719b92c1e1c4838d11e92c160c6805c960701ec06e4b0185420bd2014c02900292bfe1c9845b08752bee027804d08012bde078807501710c9619282df053917e616c85f895eb30041928bfc95e706d411481d895e303cc0c6823a82fb05f4030c06100852bbe11a8d26959f0e241ce4675824e075a338c091041a076232dc06f01ad18d61fa84848b472b6c2d1833d0ce117e613782988b8f10dc1d445a38b4618d210ec2310439168e33a8543159e196c27883590b46171c2fc4aed841a077a575c221025a077a574c48d08fd2b9e0d7823303c919d6689867495c7088423f460b836a076a2eec22103b10f961fa83e48b8f19d410f8abf043a06c42ee822d0462171c30581ff0452124412f4ae1891e069c1324adf8a86119a56ec391071e005256dcacf0cb52b662338ad789fa093256ac09703b905c60cb817095a306c410f4acf86aa18d2296c5450a592b360cf825c8a130e2c1f344998a12126409d42b584ce0ad414b4ac18046010255ec07b01ad2aee07d837084e709cc138843a957308a40eb4ab7836a075a559c2b705312ac600f804284af095c23f45578002010224ac495020d154e0d882188aa30b4c14b4547882e104c23f453f809a012c120425584aa11fa29ec013050d14ee06f8080830b01b40584181830a11f40c0453181be0102297c193048114a6007807703b204d2293c01f008d09b6280824c84d709b4135843a82ff00840bf80428a37064c12144af895e00d20fdc329052d07ce0f9842d03f50a3e6a1828e8947111425144a986ba12a2281c5470a4d13a62a384e8897b151c25e44d98aa61362264c53f09911406281850089c7140c27145118a361442286c51b0a19149629d852e8a4314ec294450b8a76142a28bc53b0a4110962ab84248a27155c29244cd8a2e1332261c5310985131e2a884c6884b14f4212435b8a260d6a0a2c02f02890a660188298816300b405840b7805a02da05cc02d017100ee015803a816b00b405a40b3805a02ca14dc03105350a76018829c852f00c414b4aaf84de33ba556c02f19a91d7e06c8ac08c2b036455d454f81b22aca26dc0d9155d135e06c8aac899f036455844b181b22ae2257c4a7086315442578080885f007c020429f802e017c020426380620a7a12dc26308f6096a0aec3f714e1053e58f82c102ba036455e814f16062c8c5728add03c604e4267854f09b62c6457d8249033205bc5838b0e814302f405042e581b22ada0aec2e502ba2c7a172c0d915790b0657380d902c62ac2129c01d058107a606c8d2c8313005c02f804282eb1d14119875e820b14c425840d9820a03640ba82e503d20416129818905ca2b340bb40d982ea036406f82e5032209140f881e10482091c686810483d3064412281e915cd094e1728aef159205d406e800f01b2037c57282e5048209140b6824703c204120c4c2e502ea10cc2138189048209141298d4703f10b960ba82e516162ba2172c61505ca34340ba8ae3158e0372172c61519f205d41728aed16022b9406e806f09ad0b9630a8acd19f205d42198427086210bc57280dd03fa004416682e505a20b6c56f8b0516562ca419581e309020c6446e442f959a2bcc5708d53085e0b341348aeb054a2ad2566c17505ba244c166801101ba)) (q (ReplayFast.packedGroup 6 0x19160f188888c8700b40188c6100a60144644838501822224248894d03c2090c664451185560aa419a82a10c8614440188c0d1851190e15582a904b20a8402a804900622dac5b6451181a20aac1548335054201540248b6b006200b46308d9d19110aae19a8259019200c46588c21055614446418031196211c46678c2101a200b462d835d018216341c28491091a057c2be85910b1632a42fbc409049208fa288c031199e03440168c5b0cbe0dec06085868557096419a8031005a316c64180c105ce32c461080d1055611c426bc50b0b1a105e2a48468866b0a8412c82a5054e036402a8049005a0cd462e82f7082e151c5ec4335866a2ecc0644335854e0a9412c82a100aa0124018851109ae034419a82f516d9144606c80550092308c17b84170a8e2f1a26bc2a7054a0964150802d09ae31746ce8c8489af0154024832d05e90966150830f184e032402a8049005a00ac12c833f06660bd426b8b3f16822e9c5a744d7805a0a9c288425985420034000830f050e03246138055009200b412c84d7054e0f4c17b851197662ffa26bcbfb08e20a8412c834b00560c3c61380c906ba00b459f831909ae1234321838489af18ac1508055009200ac17b864505d62d3a12cc0010542003414383a517f611c4015830f09ae0c2c61380c906ba01540298049006200b4196832b05ea116422e8511042e095c1e984030bee2d3c5a28b5304b2102433645f7805e0a9c6088c2f0adb0ebc2b6451181920d74018802d05420034000830b0656117422c843d085a0154024830f065a0bd414383a717f611c46138053001607746d68221044e059c1e98403059a311c6b884630a8613c42fb8259054e14446044259805e00ac5a183af16a5095e12c8256984f0c3c02a80311af2309a2fbc6090bee335c2ed4c2d87ee0ec2612c031005a10d4214832a980b0fdc1198b2497f70c3c602802d17f600ac5a380c11837034c2b04bb3863215a2321c02b005e2d0c0188b4b001a0004208828716a60f241d78642974f0dec18c863e967b002400082270456026a1f4c05500920fa417b475f849215922aac5551a25151e02480011656353c28cc3eb08fd1076024800108390e06029802b001605bc0b38b34863b11146ab8d0481930324150831d0a320e04015875f00aa012400082f70a8e2cac59e4519863a14640158c2518362ecc151830f174d306e60d80c8984b0c74015803101922ebc60dc05500a2146e1968372890f09045cf431d819214641508031005e00b428d82a9054a0cb419f833d063a326c6308c89018216342c1844308c615046708591129a121a18ec0d9006200b41c083831972318c64580c10b1a160c22184630a861504270850f063a303423f81d1038a15da606c05500922dae20982f68a37146428d80c88cbf320c1538c848a37146c5b54495892a00d228dc30f006200b428d82a71b71146e28d838118be0304643451b98ba030464240c9819215aa28cc0c9054200c400680010a32146c6148b490cbe2d36317828705d60f4c32e465f8a3200c40158b4b0a3630a40168bfd180e03045a482a1001a0004143833f0b020bac1e9858a8a3700c428c8c2b0702032428c82e70542015402482f9079a196465f865f0882118c2a485410a16143c155827906220bf41808d190c7d146628c80c905422d346c982a7005a2ffc60d851b0b0e0304604451b842a146a5a6c2a10a320a94153802d169a0e046048bf78a222dae19f856096a3151c17b4b4d865a00b46168c01184a363c59dc0550092003400082f7050e0f2419f8d7e8a33032428c832d0ad514660158b51054214646cb802b00aa0e045a78b491af22d322b1c463084a150228cc33f0056368c5a840c985420154024802b06ea0df45fb80c905ea2d3a064c375019112f60048001091e11fc5718225013512661d7829189320a4207fc4690b1903265fb8cbf06fa03fc1bf8519097a03242a2802b08d216340688b7481ff0a8402a804917ee0bd4015837d172e0344015856116762dac07f80e10ac52fde1be82a1005a2fdc606830f01a232cc1528cd11b2631746cec0c10ac133461878d93190932ce02a80510062364c1b78cd0983f00c4016888917b530561ab85a6981b0df41508055009200c460682f5185130365fb837d0542003400082a51b26308c60682868a3700bc608802d17fe01446048511111200d44a681e1094a307c69d851b02760ebc6174c0d87320e9c6068cb302de047426484c709ba129c0af8c15033200d40818c0899670124000804317992fde1be82a100aa01245fb82f51835312e62580c118f12fde187803105420df46c98b6d996e2bd61528cb28aaf0a846c9441d81ce00fa1bec03100562db420e8b951b360df46ce441d95ea2db420e805500a200c41be836b185514c6024855686fb2db41be8dbb0176012401880011b7a2fdc29884ae9b7b2bd46d1441d81a236ea18ec423083a0c726ddcaf50542365e65f834a95eb0df41548b6d006200b46cb8af5061e36e662d80c119052bd66cb837d16da00b461c80c301822bd261cc031005a30e46dbc0bf180d365e1998d969b6b10fc2414db386260dc21bec03116da00ac1be8b7887d3003400083e9050d2db61538b6c9a4308c46904b6d80aa0144015836f16da36c6004805101b936be02a800d059936b6029805104a2) (ReplayFast.packedGroup 6 0x96406480d70542030c153802d00aa0124006800105ea02f41438399074e30fc01a84a7098e04746a08bdc81af00ac051802d01ae002c12c80d9017a2d8c19a82a1001a00045a640d9805600b426d82a100aa01246c840d78016028c12c80d70056028c0168b2f01ca2d5206bc2a70aae00b45ee80e51861002e051825901920a8400580d701b20e0c016802b09b601540248b6b08fd0366152802d0056136c15080d9186e12cc5e940d9854a0a840618049005a000459580ff17b1035e005802d0056028c26d825901b2035c1be40d9854211f41f483808017028c12c82a1001a000405e8da5005a028c01580d916c612bc26d847102be2d6c073847f00a600b4015800b16b22cbc0bc816681cf00ac016848d09222d5c2b885650ade17dc2b940d984b2028c01680c900fa0a9c5fb8c3a817b00b42d882a5054e3172051c0e70192028c05f85608147032405180bd005636c45b340a38146039c12c80c905420664124807d01b10926124834a8333039c257819908e216320ccc0e701460964064807d054200c4017832d0b0635fc18c831b0622118c21584350a820f1c67083f109061642051c0a30192039c05e8560814712bc23880e70192066415582790146135c15840a381920964257819905560a8423a80a301ff0cb459d40a38192096425780e703320aac23880a305f603fa051c58706fe10c405142ab85560a8401580bf16fa12cc59942ab8056153a124c4b7197d08ee692848283330a840738259019200340008199017a0cd42c38287065a16046bf82eb0792162a0ccc259054e0a8407380c9095e00ac599847102be2dcc015802f16e201240068001050e010c0208399074e05bc06f8b6f023a131426584c91a76041426e8139010606640f081bf048e085a073c33f0666121c6d7802b16f6096424380e71b5e08ec150800d00020cd431f828b0cb20924175828707921972124c4871b5e08ec19a862e84770a8425d802b1761039e28880e681af014c028802b0012002c11d8b31166a059c11580d6847701240008b2a81cf12bc0738107842a1592073c02b090e14c412c80e7095e0aac124824701760324028800904760a8c19a8b9d0972041c06f80d716d112e601584c1097202845c48b6903c22bc211dc2ab049200ac5d0824700a60144104823a8a63057c2574487890e144615084bb867e364a243c259019212bc05d833f08ea12ec243803489770a9c02a8051006a129458d80a3113a36cc5fc447585420a9415380310cbe2f9423a815918d910c61ab8430895f032403e8d8b095d12ce1f480550092000417a82f716562ba223ac049001a0004143804308ea0e640b784b3099a047225bc3190b0512be01580c900fa00b460d40a38632028a218c431096d121e2538d3308eb0124000853b008110762ba83530b090dee0cb824e84b30324018847504b20144004848701be1074064825908ea0dec243c07d187212ba19ac375066911d623a82590192030c257447581be00c4024802d000211d40208bda88eb037c0188049005e000423a804117d111d606480df0012096423a80c3006214c44a68b2917e911d606f8031009200040208be081cb014400480e501ad107606b8be086fb0e0c23f437b81be14c219ac37b06f9096601580311b5e2eaa071c4350621032615080550092038c17a80c881b30c0418840c981b20964018802b01922e545c982a3172d032612c80d901c60324018802b05560cd45d6837b0ad50cd612c80d90a22034423882a101920d74018802d01c60d2c186832b08b20cd4155802f00561074151837b17062ea41d78658883b00bc0158b850ada2ed219ac05500a61012155c03100562ddc5be82a316f1039e5c582a3171d038e06c8259019200c401580e301ce2de40158b77005600b419a8b5706322d040688383097a0a8420e847f0a8e0aaa20ec35d08fa11d219ac2a300562df2073c0e301b212ea071c0d904b20a84018802b01c60b945a38b9517260a8c5cb8b37066a107407382271689038e06c80c9054200c401580e316962ce4068802b006218541ae805300a2151c19a83850922057c5c6875f090d0cd61c1833508fd151e59e841c866b11e402a80490a8e0bda071c0c906ba03642b48479070a12f419a82a101c515a606484bd04b2036419a847f070616c418c85688b6300b40158b6105462d8a2b4c32d0ad114460158b49169d12f6028802b00120374267447580aa012423a847916a20e121c0c2a100aa0124016802b09b62d841518b5116c50cd6016802b066a2cfc0e88b4501ce2cba19ac31906ba11ec1c2804900022cac155c38100560aac1158227168a2cb2155c32d0b61038e02a804916a103661508055009200c401780d9066a0aac15480e31926303c64d8b5101a200bc0188b3d083a2fa2071c33501b201440188511097a190c1c18b011686306423f80e318d12d160048001067e026a5a1c38301b2014c0288031005a2d0c5fe847f01822d14128864518392d16444894d03c208ec60e4b4388e20364004800101a211fc0e88b3d013610746d581e1183d2c0606c8031180e31ec068847f167a10745f1464380aa12f40248b00897b144415582a9066a036412c80c906ba0a840298051006200b465b8c2918c2034423881590c860d2c1868c2506560ea422c845d07be12f41218c891992))) (q (q (ReplayFast.packedGroup 6 0x2f4e3ab8b9586b2232a200c3611a21015e02b80590801029e05381f895c308945704b75844a03ba543c2310d4d29ae1428b9490ef21dc5438a6a96bb2f4c4e74a598592053a183c30704ed08ee11d8a58968f35ec20c4aff836a2bfa09fc13f16ea2d745a34bf585020c0c188493397ea25241a8893297eb0d3c1aa893097d311ec0774be5846608c43f242d585aa0dc25f1c22f10652f7607880b2859703c403a80b084d30b2c1c7826907512f6e009800f01ba34dc02c82cd029d2f660fc81f501ee02ca1b9c04b06e510160c9840481ab03540744ae788962b9a5e9c971045e242a5dac23104992c960da8d6c8adf15bc16444a1887e1284689407380e62c925d9c23111052ec6117896a975b099c5d34bab83f22ea603c843a810b021400a4ba7836e06e400a4b9584520a045ca41bb83762e9a5c2c02f00a62e125d3c1bd00292e5604b8854971f32545cc8c51111231fa592c91b046a22a2543c363149921566b381dd036e0052031c06310a9198e04b81de8caf198c32b835f0c9129d617f83651a3112262448b2514ea0d845434b8d8116077a44ac2310466221a382c2eb19a51bd611882188d8b08bc36246f38de61bf41b286f48df71c141af86fa80e708cc118889480e301c4039843a91b710fc46d4b8b9922344a5c4c23108612e160168051048207ca52cc44114b12e0e1fa8b7d846608fa5bdc975112e027c3634b77914a1b3404f899a93db27541a889ec96e70e2c6b44b6f948e2db61a88a7e96d710fc2218a6296d310fc222890896cf0d9457c4b6386a221ba43cc35110f11c0e38183510ddd2d86026804b04852d6e08a816496b3099c14d431f86ca0c7a5aac20b15c12d4e24883ef15c50b8623a8aeb045a0b825a8c117099313242108416969f2a240eb4b4d8466092a18fc2ff063d2d2e0268042895f0fcc25748db8892112c46d4b49841e097a1b9c04f06e514a65628528968b116421d81678726059a514ca290029105e20b839c8c03123c300447188e234a2544c11f0256005228bc30715fd105e28b84168ac711142b145339a4e14ca536c1971b0d237e46f823314d912ee25d8a8915192d0e04b81d896830d841b18a4a8de70d841b186f287c70e2c1f14b3f832e336427f824a967b09cc1314b3b87de11fa59ac443166913fe24e84fe95d70fd457540ed804603b259cc19708192a261f98a88966f11e41324b35871a0fcc3164b33801615fa1c8c43f088a11044804121872204841d44b3180161872597c2db1af12cae2228443105926a64d4831090cf219c1aa834f10c92ca6027836a8a5333e4164852906552c6e1778cd8962f0d541a788c296030d445344af987ea36d2542c2fd08462a12578c54905d63402577c3651b692bae5888d12950b34541884a8391be0d444624a67948a0d643ef4a2d822e10fc5164a53887e11144824a2d9a2633a42a184211b511f1e3e38355069e28823e3ca6706a228b2321c7c706ae190a3e3ca2d06b21f1a0cec19d02c928ce1198d28946328cc1a8834f146128ce5358355144926a6046834a91cb23944d48233150128a622d8395087521de1b2836114a5219e433835110ed268e4d1834f06aa289a4d1ca3306a229b24c5ca2913160d444d14a29869e0d544c449ff84f20c424a6c33f0de1227622c843a8f9b1f343d383550f951f361ac835714611f0e1198cdd0a5a15041bc8ce11a211d7e3af835506ae1e7a3bec7c313160d643be47c386aa0d5c3bb475f94520d643e147418e8228cc1ac87cc8e830d541ab87a88e7f2a0c1aa8a388ce319c443383590e7d19c61aa83570e71197e43483590e8119761fc83e11a622c9224dc49b08c9196658b8d6a8c870d3c3de463f87f2111c2414563835e158a317c363090518b614584670a9214841d8444f835e113c2124615871a0fe42574601834e09722fbc45b03f115b62b68cdc8b8f0f6c430406380c621622d8c2e707e210622c3c1170b0b06bc0e143e1871a0fe41f045818016174a031c3f910a5010603180408adf0b4416e841884db09b42af456d835e346a2b4c4690a8613846a281c5035e22422b2c4631a26110c22288dc8aaf03f4296454f801618a22a3c00b0c4d14ee00586008a630404296c233161514a602c80b08a3335842334511889608cc24244db871a11042b144d79a0e154a268c2311a26340c2a944cb95f23512158c44105623592238c4710ab5132668d8468898f111c1fb848289830fd41fc89fe89770fd41fc8a8489730fe411f44b786ca1552259c48d070912be14583b089530fd40af44878462256a0bcc179140511d61fa823e88e31514689443187ee2c921fec00b0b790fee005859687d30fd465243c99ab212121c1c44b15dd0e06036852886ff111c616409d813a12a21bec48f1b3d0dbe1108670866b08cc688431b84162baa17dc34f06aa18b217acad10be90b8e1d78ab485c3065413042b18a5a119a155c43903f100de69a803684b30b740c783fe84930b8c07d836e847711342218449154506660bc8a0107e628120bcc3f707ea27f20b3c3950029057e21f823a821b099c2a840ff877a0b82073c10d19f9039611385c681b308ac246851881af0fec02d83fc8193131c26840bd88820e246b9846481470ebc09d400b805a00ac0518259001602f45ab802d0542015402482a705ea30ea05ec00b0146) (ReplayFast.packedGroup 6 0x189e2a185410c27196413c8c108a7b001429e461186a21e62304c201156d180e0ec8477087517fe4e18917046a228a2f8c18f02d9179e169829c89f3335c11784f88847108c19045e19b0a358a0e9c22103a609922edc3510e550ace1a88700821b0acc08645d58096016417b45c5800617122e6c1b3043517260d6821a81f303e405b41f183e207bc12d45c580220a1a2dfc74f06a21d2a2dac7970f1e0d843c6457d80ea2f722b9c0b7016a012c001803a84c70b6413782628ae3005c0b2456180da02d2292c09103bd137e04b8af2898f0fdc652448387ea0f8a237c22d1819115611c825a857f088415f43ad85d61e721bbc4311aa22b3a1b1c48b04c90c9e103825a862f07fc68b42bf83fe2ada0fec52507c5068e11181a3091e09820f6c44b19ce3442083c19516b50346016802b176d02862218d1e806f07b42b58031005e00b415f837719be150467080370b9a0d8c694815f045a0fc405085b503fa10dc1e385c50c7e1722050c0370ad60afc1bb85cd187215dc1b18cdf0a82143c241842319fd00de1bb82bf00aa01441b8856b064e041c18b80a1017603441048c1f006e179a050c2bf06ee07b41938107062e15ac66f854119c2118402a805106e20d2c61d8363098e02841ed85e0862f15ac230805500a20dc418b820504120d2c1d683d10ce50eb60058031005e00ac1b183d10c12193c2c4431780161152050ccdf0a8233842a184e1088600c4017802d06c634a40af822d07e207f40d68317075e2ebc6318561017e071201bcc37001600bc016802b06c6057c0508c4318ea2e1c01b8c12814300c401683af175e322c6318c2b006f00dc0504107857e0ddc193856b19be150467081af08de28cc0838482862f00c4017802d193a310c1d683170849120e15f856b06ee0d8c66f854119c2002c230805500a20dc4018802d00560d2c24183d10b12131c1ed858a8907337c2a0836309ca110c04f81e716ca1924631446f987615aa193c56b19be1504670805500a20dc42378327187511be2b5805500a20dc461d8cdf0a8233840058031005e00b41b18d29197232541168c3103e6115662385da864f00bc1b183271a510dde315856a857f0afc22a8646857f0ddc15f805500a20dc42b58455184211760168d8d08ba302c0608c0088bb02fc0618c3c88ab195c65f43778ad611541bb8c2088ab0afc03e81ed0ad600c4017802d197e19ec2e5844908aa17942ff8d4509be33846948483045a0fc40fe8437078e19bc31f867688ab172c0d7809f18460d262248ce71a510afe22a82bf0ad632fc1a48c2888ab15ac2c68c27197d0c9e6178c9484870d5c2b541ed83da090c65f8570848707b42b58243064e11541bbc00b18490c9e323832f0a8d090e0f6856b0626090c61042bf8686151a121c56b0626189c0f68243001619e41a484570ad60d8c2f38313005a309c081809f08de30d2121c56b0c2232fc22a861306c6180a0f6c627048614ec0f6832f0c0507b6313824303da15ac1b18612849b08bc2a942438ad607b41bc856b087a119c2a68501049a0d5412182bf0baa11742b9863c857f15ac0f683630c75090e0f6856b04860ddc21e84670a9a1404126800b085607840d7822f1a3a01f418885eb08c2189c1a18217057e31f2121c1ed0ad61184313832707fa17342da856b00a601441b18233048616fc19c8577042e040c63b432788ba30b42df41ed864e15ac313805500a215f418985f106e218140f0843d08ce1534280802f005a00ac328824d171e07b464b8ba311123162328c02f005a08b410481f28be3002c19385f10686174a2f8c5f1087a119c2a08ce100160c9c19a83430c5117c61938627068614ea2bec3270c4e30fc2be83390a7515f62be8327187e10f4233854119c2002c2f883390ba517c619a83390c5115f6313845d0c7a180c2aa8573846217c2193c56b0c4e01540288031005e00ac2b9857d00161944193845d0c060dc432743278ca215cc31385550016118410b8b99064e0cbc6c14327864e31fa5ccc6030466175a5bfcc511b2a2e62328c5730afa189c2b5800b00aa01441898371006200bc015864f0c0b0d3c302464f820631d46458b7f0c9330c455a457d8ae6189c2be8555046215ea31ec45d0c91189e2b58c3b0c7a15ac313864f069e002c1e8861a8c9f057c1a7864f07f21942623c3d10ba52ede04680d28b330d5c1aa8598975f00c40158baf075e2eda61fc00b0686186260ec1af17ed18f62b58c1d0c7918ae1aa862a98770d5431d459386ae164a61cc34307f930de1f8815e98630ebc0af4c2f805a078c6284c2d86c6173232bc56b0c7b195c1b183610c7930a60058678984f16441b185828c4f30742b5800b0c4e32fc612c3410cf318641b186288c4f307433c82050016189c1e8845e984708d42ff46798016189c60e86470ad601540298051005a0f6c33c83710cf6308462883430b1a027c2f2845b0cde100c1fb8cc0984319ec1b18646983f175c1b185e6983b002c197861c983700bc0168437085207e260cc1b10849304627081b1150a10925ffc54304f22ffa607c43b061a0772606c19504b9038e1f680e307513026087816c971b08a45c64b5584422d52147c4910709028e1d7828f0145301e00c803a97ff147c1d04675844e19d25fec22708fd2fee08a83a097f306c45fbc07f1a39)) (q (ReplayFast.packedGroup 6 0x1b161aa83590f911aee118822f0eb910266558ca7081232ba354c10301fa1d9a33cc14d1a1a0602322c2310aa918f65198a868c5f08c42a94613885a10cc21c8c088be308d469445678716184a2adc445087e2372228c8db08a2242a27ec8771501115608184fc889311243174207840e115211dc461047515460de8baa8a67110c316431f88920c7a1c0c003070108ee21f823a84cf099c4a342ab88560aaa28acda1196d13f65da84fd1a25141e173840e8a070fac67644c3845e12d2131c09f04c50d2604f823503660d2225ac1b3097d12b65888464894b0a8c1d844a190f221b224cc3891ad1104607e8cdf09fa2ed21d8c3890761100e22080bd04f2348c2a18c110a810ffe1ff8aa107f22a921ffc3f507ee2a721e2caa315560fcc55443c38cf22e42060cc8118a603045cd43bb89222b8a1dbc53308150ece6378c4101822e020c8c19102890e860c480d286f30e242ac855b0a3e140c1d94117822e147c270863d07390ce61188d130aaa15341bc850117690c5e1188d288613069413242e38016151c11f862885bb122c1108b48852f00c45d6428d84e60a5a0c6c22f046a2612075c28d0319007e075801f01d10b660da8aff145104c656e813102110b5e113813110a9010600f8040858f30dc1e342bd912a226a15cc89f06aa226214cc877151d0a4e1088b8c852308bc07e8b0a84070884576402584420afc0128316811f06d4101808f03b50a2607e8ad684c711a4062849f0a95096621f8443065a293a123c227024e18220a3c221036a0afc0ff814704b907ee1af8a6283df29a45a08a7e83c303d406e418f8516327a0c5c491044a097a0a5c3f3081504f6564824082130fb41d440f384522b52078c3f51a79033611a81b3013e128205dc27917f502e618882790741029660a856a80eb1aa43628233046a1aea035c22504c101761108316801f0edc596800f177228740078bb9076e2cb402e824700d612ac2618bbd058e0d5c084406b876e00d4596405d80d6017402680f1048101ae03a800f17722f141db82b91659003e02e83b7165a02ec189800f00d22f340358507065234245e4406b801e052c25280bb06260ca40668bc8801f02ec05c800f177e03cc2528d3b00d6029409d406b876e01ac02e40f3801e2efc05d8313019b0edc5968291014a06345e6400f801e03c406681ef016102ee00780f1017502e61948bc880bb03cc5e680b9179200c41dd8bbf076e2cb400780f1178201745e382a9027a2ad425283ab1a762f2c2fc826302720b640f08b05178a078c5dc8339016101765e080b9179200c41dd8bbf076e2cb40788bcb05b22c1402e8bc5031e0eac0c58ab505422aba0c7c0b917922f2c16c8ab2827b0aa401c40f3979602e45e4829307560b141dd80b9179203cc5e28bbf155e0c4c25a8329177103ce05c8bc905a600c40788b05178102ee06680b281730eec5df80f3179a02941db8b2d001e03c40c781fb062602e405981e1017604f2052c3af014907ee0798bcd07762efc24c80a4831f03cc5e6818f014b02945e8418f87762efc5dc80f3179a03c424c8313063226ac5e740f385120eec5df83b7165a03c417180f3054e2f4455a83ab1782063c02e856717960f6c12c418d854e00e207fc4cd095903ce5e48bbf01e62f4417181fa81e70b745e540a5978602940a88bbf00ce2cb40268bbd08220b5c07f80f3179103fe1de83fe81e703cc00780f1027634ec2528035017603045dc80b306260a42052c41105ae0b1417b407b84ce03fa007c00f179e00441e2400f801e01d61dd8bbe801f01d45dc807b17920c640078291075e2f442f88bc080f7029403d83c1177d01ee03a8bb900f6078c5e2818d00f607840788244831b06345e040a58022029415e829880f701ec052c2d9179501ee00882bd05320eac14b8309062601d45dc8ac3014a2eec5df807b0785052e0a58bbe80eb01d45dd43c58a2a2f2a1e1c3c3078a10ea15dc2bb0aa103ce1d5840281e307ec0788bc501e62eea078c64501e128760608bbc8c8b0eec5df82b98c8a2ef2149c2b90bf107ee1db8b2c81e32ee40788bba8297052c5e1418b8756016c189829303f62ee425a8bbf03162f0225ac1e3014907ee14a81fa80ef01dc5d4402984d600a20f7c1ef178504f609e8d3b09690b8e15382e2877705445e140cd819a2f0a1dbc16317850ade1dd83b681ff0adc07f448986a62872242c485087e1222537c7d506a629ba4b2c3eb0342193a243c487137501ce0398a870bfe02f45ae45ff8bfe25941178900950f23e44de822f12b901ce039888f017a28ce51988a1046a2452519c23304622232447c5ff046608c444749c397ca1fcc11788008d8b1aa436286d08d531aa435c49a180e62d724a4cc4b1725251e13883108d532a1c35447ed905e1fb408b88e8922f019c60348a384662eca44ec94711ba08bc4d0488991820d643a6474f93ee0d544ed472b915a0d643a447098602227237dc5011ab51bce101860a89f3065c27c467b99ba17866818cd6866b178419a467998ee03046244677817e305a339c223159919be1108d668caf110c32c46518ca225241ab87648ca30d4c1a787668c9f089c093818287672b3c1d98115026e0592324c14307bd18fe1e383de8c7b10840e1463b8de61bec384460184161802313c38b0c4e1192315c0710029) (q (ReplayFast.packedGroup 6 0x12f4000800f0416081412b800b07fa174c22281af005f347403e802b82fa03ba007c54700a200c40d38107032a003c2c5857f1b12103c29b85451a261642007c00b00a2015401881a700d215ac3128c4f05da185a004c009065a15ac197854e8013041c015800f0002002404d8d8b020e00ac0178036801f041c007841c805f0cec599400f801e00c4102859f001600ac01b802f0676174a017c00b005e30740e183fc801f000400481070056026c02480510062067c01f858d0b4e172c03f800e805701440188221041600ac016c15703bd00ae01880510056055c15f402b820e0004018820b009201440cf803f005a00ac2c686470bca034604f8bd68057167c2338549093a041c20e8337005500be19d8596805700c4105802f005a00ac2b580d1076636041ab80510062069c0ca85a5081a0ebc1e885a080a71244132405180a60cec028405380a20b0c2b5803100a6082c28c859880a7070c028cb3101d6151c196833f00a200c4017802b00162ccc1fe861900a6174c10281650c5217ac08a8b8a80a7337c2a084e50886002c0188491035e307425f8597045a01aa028c0310922014c028822100ba082c69640eb8a8e2cc4075811500621244004800102020cfc0e9809a8203002c03e8031012e03141fe8205038e174a075c07d006200bc0158165040a082c00585d307fa111468f85ea81a302441a540c58922089413240bf868e0772041c09706e100c6080811101a2080c08380310b121104233854309e2020c100836e814b0fcc59c408383860832018c20d067603442b58103010602940628243017e00c40158db716f102fe2b580d10206031401b80a5048602fc041805100aa0c641b5845c817f02fc04181110202034410085810bad0316197820c817f020c052800b01a200c4017802b066e15ac0818c7116e202fc60180c518e603ac1898243812e00da062c2c50419020e017802d010630cc06880c50419020e121808305550cde19d820c8557002c55a424381a20834062802d00562d5a041c20d01a2020c062c1030555020e088844108ce152c24f80c5018e029406f820d0016070c0df8039094e34cc0414111841a044419d856b069e194a088c20d066e0402052c20d065e083419d8341014a08340e1810104020cec2b5859304860344106833b0ad6041c2cd8575013e040c08885948487083419d824286e303cc1a3c43906210836005861706a2186a101c101041a0d1c2a3821304050cde1098336868f0aac197820d02020dd401b8355042618da171c12701e50aae19d856a841b0f4415584610016034410682e3046217aa155c00b07560f34155853b04190aae31283d10cd908361e8862883e711041f984ac820f002c1a183468203040419d8101065e0aac2b58107041a16340688583006e337c0df854303e613c41b7c57919ae15ea155c343020107ce016802f03e608b460d82ab097a15dc592858308e21642083c1070202070e197833b006d041e080820d01a20154028802d0056362c6c0832f0676025c2b58103186a041c323831906e22dfa083c02d0ad6040c61a802b005e0ecc2c0859303e635f4116843d15b1040610680d1005e00b4015800b0a8e040413c81c3020e146404883fb166603f41d98c3506de174c2c0c1e31615041e06883fd041a151c00580a10ad616046c1836f020e174a2c0c1c3011a153e1ab83fa8143070c03e800b065a186405085ea8a33025c1148379862210e40ec436f805e00b40f9822d15ad040606881c306de0cfc187808d0ad631e408083fa86df070c599830f005a00ac4a44347867e18720e1c02d0056034c09f8b32820f1114233854309c200bc01581af0386041c28c4337866e0d1c01b420d970a0f641ea820d07ba0344015836f0896002c312861f0a7614442ae849d081a06541e783790c4114ee1fa862286df0f742a7420d87ba1602101c33d066200da076c3eb17f90346068833b0a750346302856a8173009c076400d842a08841b782031a2e10e40dc8115067e0d14199800d151203442b580a50b3e118c05c820c8b3f110c22285d68173150c28f80b8841b0d5c2cf400d842a1dcc1068345067e1f3410a8773041a0ccc1108d17001a110c2228888801b080c09582150ee60834006833f022a196c3af846317fe167231fc1490c7d1ede1ac876887430d5448e420d844202441068d17066603a40778af70741196e0db836e83ef07dc32d455b8886156a2ceccdb062109d613a8afe88330d541ac859c85e30bc420c477785162f8233bc67717211dce1138d4282ff05fc07746c58d8a1e941ab8a2e8d77012c02c82f882eb05d435d87728c5700ac00c862a87ff03dc058406980d20be21e2c3ff07891d9e1008af28b63082c570452388720c0c1828a8901e509b6136843085b703d416d80dd0a1b0044166428d851a0f1a1d8c28b089a11ec23e851d0a46144c28683b10b62334a37ec6fd065a1d9a277c22f09de335a37ec7b70dfa342c3bb4855914624b23dbc32d0456089c33846fd865a089c115867106661bf43db822b069e0d543cd484786aa1e823dbc3570dfb0cb411587b70dfa0d4c34347b784560cb403f87b706a21e723bdc76100fe1af23bbc22b065a19423a3c7470ef60d443bb474786a60d644c4417582ea1aee35d8787046a1d1a3e4cbe3108d1d9e198822b0f99) (ReplayFast.packedGroup 6 0x23322bbc12d0a4903b607689651226053a2bac73906a21cf22b5c35906a6230a2a8c35706b223122a7c8d106b21d722a3c54f137915162a385448a9f2afc48a4455914223a447c86af08aa22322a3cb0b08ba040c360454588ba253a29dc75306ae23a2257c4af129d14de4748355118d14c63a98359118d148e4d888ef0cf6254a283c9bd0cf6257227fc45d12ad13ae42783551095139e230834a8357013c0d54255825a1822128c25104a9135e1148ae8895b0d4c1ac8a1e894f129c25644cf8a8612f6278862e896f0d4453b44af86aa24d2256c7c506b228aa253c357108d11c6001804288070c04195401f803e010c66a440180da07e21fec04b165107ae438835510f901b60da81eb016601b40ec431581320c5216bc2d713590fee1ab878a86df0d94690436b86a61c0219ac1ff09bd0c56044801484131ee41a8879e8223116c0a18209014e023c08843138efe06f61a989a4814f06f405342d9810e005216bc3551319090e0da805d048601b40fc42578aa22f62047c12b011d090e04d82be842b10fc062818b032a08b423185550a920d7424e8507051d08364ea83590f25014e10a805283db1c941ac880680ab01a416b8069041a07941128055091e01a445e892b141608d44fc85b110be0cfc0d3806b03da202426b858683db0fac6768b0d19c6007c01d84ce83cb0c4c034c06903da0794689854309e22afc16c8761070616d419f8681019a0cb43c541e583da01540f280690f2e090c18a822d0f2e111419f86e115be138457e825710c10c5649681b3067e0cb437089e9097e10042734257844218020f6c0690e550796034818d0e5612f40f28d13095a07b20f2c72b031a344c2a184f10b9a0cfc0f2424386ae27da0f6c90d0ec214c449141e5921a1d842ab86bc80d301a43a7825708ba090a034c1ed00aa0fec034836b1a2615042728543088a0cfc2aa832d06de06cc0f283350b620ff436d86d50d3a0e2c18a856287fb13c4066855310b50cd636c80cd13bd01a619f892d066a08b437085b110c212dc0d984bf00d2139a1fdc1ed00aa22fc19a822d0aaa0cb4457836511610dae1168335834e01aa0f6c18d03da0dac1b783fb066a25e41c1836112ed0fee0f6836f031a0dac19f83350d8e0334196897486df24741a8892086d712bc4964335836633742a184f10de907b60c688bf1106225c0f688b308aa11c43558333115d07b619683fc80ab015445e8a0b13e224ac0d98235069e27d4196833f13ce1b7c04f836503d90c4e4958a0b13e20c4c1a7833f13e90c4e4c188bd0dbe0c4c4f3832d13ea040c1b08334862708d418f84eb09690156189805506d60dbc0d98403088a1e5c4308d1d06ae01fc4fb833f0dc10dbe1b588bf10521d24265836f00fe0cfc355436b910620dc22281af1a3a0dac19f877a8627015418983fb094e13fc2918403883a100a291c4ff10c2100c5a88541101613940cf89db06aa27dc19f806b065a1b8411684b513d113fe45f88bb09fe08b44148a2d0fce067c035825689ff22fc11f83f51171129e4fd88b510ba128e11a84a287f724944948883106e24b451687f5094e067c116806b04850c4e02a818d0806150c27885ed0b9a100c2a184f10aa620a202ac3fb00aa0c4c2578235097b1e5c1ac89da896f0cb44f443fb8e5601561fd8313096e111423185430a8213c42728abf001a1b8425e822d00aa1d3a25ec4b513d20cb43a744b787f60c4c0c684af888a118c256c543080313c42e643fb862622ec20083fb045a015412b43fb84ae0cb41fd4401831a22fc689854d0a02150c27888971ab6065c3f385c905c50c4e1898883125a12b4200822d00aa090a256c92d11060634200c401124101ae248806a894f344c2a08ce1088a18d4493447f84161dca200cd130a8233842aa840106ca248c196891e88bb337420ec54309e22afa206c1970df5100e2328d13088a22fa1fdc8bf117a22c425b88ae831b0fec44b83fb031a24321fec8bf117a225c44188b1115e0d9432243fb90aa08bc45188be821f043c0b543718b8a0002028c05106e10ece1c48402875f0d5c36b400d812200321d0c30102f90dc63c683510f110dbe3a4835711650dae3b0835712450cde19b835906ae274a19bc78f06aa1e22097c227062202fc1828303025e048c00a43138ec20b661ac891c85af1e541a989f0858b0d644b942ab81ba3352146c279150a158a12bc8b306aa22b2121c3a11245017e117810300be12d205cc0b9050d08364ec835513e9080e16580e8838f025c3b341c3886a10e41464001800216720ddc0010a4505fe00082d68263000409841678002059a0bec0011689044600082d880530004014410780022b72080c001174d03ae0008a6a814300040dd409b80022a2200ac001002902160008cda80ef17541c2406989e2154a02ac20b031501461ac835313a1012622c834a806f00045a7403186f613fc59c402f8002024c042402d95e2118a007c06d0165002e03b80b280030cdc00083dd166100261c684ae8003000401880090416070a004c001038601440188009044a025c01640018062002411284bd0092003c248847f0002002c04b817f03bd002e000800f0a8e002c05085bc800300c410583fd001608142e981af0a8e111402884bd00120894007849108fe0004017400f8012151c018822500a2))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c02a842d086e0724121827904e20cac1f883c704ce0ad405c80591605023e2ad8463019a1534280808f01761634575841d12310e0619680b2865711a42a1851f06560e046b5863d047e2a621c0c41712050cae2ad802d052635ac51c832b118d0a4e2ad8a4512721074465427184f20cb42ad84650a86147c2e5424388720724188400b8796002a0fcc439060a0c0c04d81da819b14c42a781f906b2033444c41f98e9a1d5c3a5827b0cad03361ac86ad11821044442408f849e023c12540bb8f0e0d644cb40b38e8215443be852d08ba1f0c35486be80170f34005406d8e7e01b422a408f8a7601d203cc5a100db18f42a2400b80da0034005808f00d9002e036800d00da002c03c833f09c608442c484630a86147c27880b309120a4c05d851881670d5c2334079866601b6066845b036a050c10081f900f2088415f8381036a116c100814303ea07e407b822100da0cb40da845b0402050c0fa81f901ee088403681c7045a090c3a04079819a06d422d8201028607d40fc80f7045a002c09e827100da02cc12b822900f22dac23185430a3e0e6c163c9b90e1a0a243e9427187a20b1a10ac71f139a298c261896e819b11bc138800b16d21184231854309e2085425f809705060d6449d858106d60d4c066821f12dd12fe10585d70bb9085610a8357050616941a5446f84e2082c0058b69065a118c2a184f1042a0d541ab82830a32029c13c8115163228da141c76f0eb22afc3f0427180162da423285430a3e1624138809703760c4413c8d6b0506240a138cb6908ca150c278848904e2229c35a88931212106e1188288882f2da4141caa7083a259a138c5570b1908564778a8d157e254a0b3c701069e1c1a065c2830695029e114866280170854005800d011f06d422d8201028607d40fc80f7011e1bcc6ae80cb02c9023e10081b508b6050c0fa81f901ee04f4053808f0222026c0b382710a5e0f1a005c215036a116c100814303ea07e407b822d07a2105c0058221057e01b41c08243847e0fc401282010286116c1218167059b0a541e3400b836a116c100814303ea07e407b813d058e002c2be84350726043c120805b059a319a163c1b508b608040a181f503f203dc09e8d5d0a7e0c5c1634417836a116c100814303ea07e407b8417044201b40e3832d0e81105e0da845b0402050c0fa81f901ee04f41168d5d0a7e0b1c08a8317001601b41c38229082e0f8e38889bd05121f5218bc1b508b608040a181f9015a145c04d42c78402182c6038164842b0f442308055058e0854006841b07c60cfc2ad84630a9a14042a08ce109fe224447688a5062e235a20dc00d0ab60cfc2318549093a17fc47887f3163622aa10ac2c707a2139c23080550ab6118c2a184f1097e106c110820b0922085423784f5157e2f4a27ac76d06b224e2237c47508de2baa20dc55b08c6153428083e30836156c231854d0a02107448c85d50ff9107620e8462897f156c27a84bf120a23e432c827b11a112fe10584630a8213942bc896b0e36297c0d984bf045a062c533457988c6150c2788579163e045467b85d788662d4a2bcc95d043f06cc10f44f58ab6118c2a685010b4213d448286b90fe622ac32c8b1f032e09e408a824b06f6020c29dc0fd02e913d623185430a56142427a44e7858e0f4427344ff89fe26bc4cd85f1123113fe22e87c30baa1fea27ac9c90a9a14042a084e50baa175a1f1cd130a8614ac23a83f507c618f2163c32d058d106e44885e50fdd0cae31e847509fd05f614b817c858f0ccc1e884610602116429d83e90452025c28c802f03b2077c13c8393052a06b408a80e905960cac1ae863f02920fc4163873f0b3a2c6420d84f514a514ee230820b092608f418084590a7608a404b8311040615e40a78cf9165e0caa2bcc229167514ee23485430a5614ec284864287370e1c1c9839507360c544ff453b8a7615e422e85a0804f04ac01381de895f335c25745ff931617b622284630a8613c466b89328bd70c5404d81de8bcb22940cb8d5a8baf20144008699098620622eac19704962d345d845d3888a118c2e6c5430a56120a211c09f084612fa01bc20b044210e41828303006d0fa62a887410ca20fa432145cb841235ac2e487bd06a21e8a2e4c35306b22882037cb7500de33522bcc76906ae253a0bdc8e306a22332099c57911dd049604b8083062204cc092406182f60182066c0cd149512263ac878519ae1dba104c20906b212222dec34f0f39014e111819f00a516d61ab87b289c7110c22288d888cf23bc4d88cd712a511062da84e30a9a119c222844111e516d65938585111916c644785fe8b0f25043fc8587110d169e426883b19ae20b22ccc4410b31169610582828b43141c47c4283812e08a428c81d904ff0a0c13f81008b3f0d54442459d92aa0d5449f40938de22864261893e805f024c095811f005d024e1148ab903be024c080402f845200bc08081d88aa315443a583550ea1166e1fc8b7c8b33110c22288d48b2f1d541ac88c880d30f4c0344125824a02122cac46100d1164e50a8a47063e288a159c2b30dd916462c887a506a21efa2c8c35906a6288a2abc3590dda155c523458d93260d643c2458b91261344484458991ee256433d89b88b070dcc1c24581919a0d643ac457f90de0d643a1457b850206dc18a457986aa) (ReplayFast.packedGroup 6 0x24ec004892e84c71ba407e8262848703242cc84630a8613c4121877519ae1d82148c2fd05220d344bf42fd85221e4a131c54d0a0228f41bd881084870a44064859904861e043bc838d04c5090e06380cd052203242cc846305fa0f4c23182430a910bf62a184f119ae1daa148c0c90b32118c2a0850f09ca0bf4148899b0d9a2ddc191c28b08460c8c190841f0c5a12044e4429181921664231854105220d36064859908c6150c278835919ae24e217eca570e2626fc171c4c312bd0a4628784e50f061a2c3eb87b10516108c11987de819b1184066834a826316f43cd40cd82620332126c8a116e62262066c0cd0b2906f624c88ca826303240988595052209340de859908c6150c28f8b7309e2087e10f890e852309341ac82930dce0a4407e852d12b90a4e2cc828988c6150c295850884c718b41fc8786849b16642318543049a165423185430a3e098c3448b730d05098e23185410a1e13942a1851f04c612641cd4263871a0dd43cc828b013e14cc191832107f20d341b3836d06b5093628f87910f9e2dcc3d042438486127429083f300122ce4394424388c6150c2788488826303242cc84630a86147c098897f137e0a4c4db41318b32118c09885430a3e090c2cc84630a82143c230829101fa01544af8957128602f4145809f04c609e4190807d05fa0c42121c7130db6090c38541318a86147c3c987d70fa212643d140c782620f4c1bf80c90b32118c2a1851f08c20154063824d05120ad41ac82e30d4e1abc1d986b085c716645fc888485131ccc3aa875307661d12126c4a10eae1acc5fc8890818f1184098805506fe085c064859908c6150427282e30716031c08a8b1f08822104439885109861a82063c4630a8613c406381c1051a1b0412686ca818f118c1ac81a10a96127c2a4852107560e341f1813702ca00cc425867b0d3603f414481e3018d0f8e1da828b10c50eae42983ab0d450e2e1c5828d07371a243d7877f09861da21c5c73b0e6e19fc261873485c7118c2a084e50a86138428f84a1082e0c741cd82e304850dfe098846106d70d2c076c3eb0342089c2468ae9047a053c0768d54826304c41f18129019216641bf836b0b2e0ac42f1436b88c61504272854309c20e2c20e842115fa0daa210c7b30f0a1a34261876e883b215c3a186a5052221121c5c2b10b450dfe2cc84630a921484250838b11721d5c47d89030d66235c1458bf7120a10841bf438b863a01f41c5839b01c609e420e84250e2e07043ed44258a92142c382820c883b1bac0e087a282630f8c094813102ff0a04142830f02fd04c61138d670262026405f44178fa21c2c57e84a087c7118406483de87570a44421439b8fae01fc389438b8f6201fc37b438191ee23cc47a800911a50b366b58b73119a0b3446442f1936a26e40048998859b0fcc252814a852712644c8424389321baa0e2c48d05e104962218450801b088400640eb81d604920e0c44518390026226800881930f4406441718a3e2d441c58d6b0fd61f9413c8443182104ee234854109ca2d441c08802823b335c34d40c9879a0f2c2308055038a090c14981c1019223dc4698443118e00b41fa88f881930714230805504860a4c0e08469075611142b6811d0c0e0eac064854309b205c433340c98d26032440a411d8ada11142308055038211a40b7811d0d9603244cc411d82de15b4222846100aa0704234854309e2093436089410193150427281af013e079c09d80c902390706234854309c2147c2a0838b1ad633bc5b9828d04f20704542842508862302149c24308c201540e2831d0bb211a42a18d0b063a147c5b988848487002c0e2824310ae214414988268487118402a8243001611a42a084e510621a84439826789862102121c4690a86147c0e28b730016099c0e2c3cb0cca002c121846100aa071425084690a82139410b8b510c1a0b341c0c6950fde205c26187fc859b08ac03e84690a8613c416685de86570d4453e42cd81de03a400b82cb19ae04fc36141c5894211a42a184e10a3e0c740e288f5084235a4465424387a2090a163c2eb19b10ad64188b7310550a36234854309c2147c1c5828d1ad50a4e2e9885884870f34149824305260f2c23081e5056a18f41f18475058d090e005824305990b8e03f87b10f06130c3b6424388d2150428782428527002c1e5846103ca0a4c25042cd8ad2128215ac38b08d2150c28f84e116e635ac13c8a850ac615ac3a542939656118c2a1851f0cbe2dcc13887388487090c03f83530dfd09c61a9886484cf21bc425882b170621c2006c20b0aee0032020c561016a06e42ee400b801601041088227024e1492121c7df0d161d5c3d8831f0f7902ce07e8d6281271bac1ac868a8083002c02083d1011f067c23f820b044e02640498d0d166e193a036c459086e0b340804041801601b41238127014e0e04005824700da1dcc04c8127014e0f2c1e88461079a01540208093032a023a049c675024e059400b803b1a8e013430940418016091c0368773024e029c33c8d0d029a10bc020864f08f2160c059406d80160f2c123812701260cb405984690106150c13c851f13161f1c6b5806c817317243d140938016089c1e58247079a0f440a880b908c201541718591019a156c232854109ca150c295851f0b96082413d82930906024c4cb40b988c2)) (q (ReplayFast.packedGroup 6 0x11140198063065a0b5a031c4630a86147c0198d6b04f202f403140eb82ee053a06ac03301aa1114231854d0a02150c27880eb065a03e466b86c081f319ec4a7863d1a1d03ae22284630a8613c4146811d065a03ac66b883e81d735d43e187c881ab1114231854309e2151c22284630a86147c6b58279060213c4270831100fa341441a8abf10b10336196875e80c70cb43be403583420fac0404033806a0f5c0194035806a018c019833b11da03261aa88ca816f15ac2df40a39ad614da031c033067600d429b80c9052500d601983d700c603242cc84630a86147c01a80a3016e033406a80bc819b028c05b8035019a0b5a06ac2791ad60b5a066c28d09d502de30680a3806a018c01980c90b32118c2a184f10a3e028c05b80d50b460b0c1c6854109ca150c27880cd023a130c06cc83f069e20f206ac0bd04f235ac25740b7816e35ac06a8279017b06ec32040a3806a1f1a031c03300c60cec3be406380660324031859908c61504272833b014602f434383550d05031e063835906a61b8a063c68506a21a0a031c33b00c61eb41aa8798817b0d641ab86e48147130c328406386b20d5c5074035867600ce0648033006a22dc45c859507a60ac445d40358066028c03180c9018e00d405e838d07a60ac446c853307f2242205ec0bd0b6e166423185430a8205c42ec40bd88c2085c2cc84630a92127429085430a3e02f420380df01b203ac12640d984f22d646b588d305162c7406c834a81d705bc1c685410a1e1524290854309c22a1460c80eb051614cc68c83b50272135424b84f709ba08dc0cd849a81d7147c4698b731181037e28f82b4817b1664166838080c7028c01980c7019216642318549093a142c45288d700c602f43f780df07a6240a06fcb3907ee241205ec0bd07a609e448187051195018e2cc806308c5028e01980c90b32118c2a1851f014623ec2cc84630a9212741e988fd119234f41fa8900817b0fb4094810901c604841c7809505b1028e47d88f316e6232201ac0c70192166423185430a56147c0dd809700d20c4413c8035160e0f9c031c5430a3e06f447a403591e635ac47d4033818e03242cc84630a8614ac0198063006a21244bf897d051a25ec1e98d65130100d606480350066166423185a3014616542f083d30a92127405e40c389e2335a05ec7f5014a24a2051c59908c6150c2788cd7124d018e03485948067031c064859908c600cc14880a30b4602f403183d308c6152429080090c1d018e148838d0b3218b4031838d0b32118c2a0844f05fe0a344d240bd8a8614ac27880d513320f4c6b2899c8147118c2a1851f0376025c034831104f235ac4da8999071a18b41fc89bc806700cc1e980a3020a0e3401a80c90b32118c2a084e50a92148405e80090a660fe410a40bd8b32118c2a4849d0a8613c405e83f3005a2ce440640bd99ae2512019c461017a085c0518105071a00d406380df01921664231854d0a02150427285490a42142c2a184e101d60a2c1da8137051203e42c28d05019a045413c82ad069600cc1ba8165032a093c061849481f3099c35040eb8a8613c427080d510e6335c2c340d5851a169a05ec0a3020a0e3406380c90b32118c2a184f10a3e06ec04b8069062209e46b580b70a660fe428340b799ae2502051c035018e03242cc84630a8213942a184f108c2028c10b84a1063a04ec03e8263016e0f4c2a084e50e1629542618956816f152424e83df17ea0a6c05e828b069602dc04f86950dd60b1c38b40b7989a035405b80f908f601da05ec81714b60b1c50940a38376025c188827904c601a405e8cd712ad01a609680ea806b031c064859908c615042728549006a01a44bf897d12ea2dec363812f109206bc0f3824307a608ac4bd80a303f9090e1588980825f049c075859480d300d4064859908c61504230812f00d2150c2788cd70b460ac4494412f89ca3384064846113fa278c36d809f025e0dac2508ae7140904be5018c05140900d6064859908c6150c28f8541006a0a4409783d30b460e34121828b0c5a08ac1fc86d0848726645b98986825f1184064859908c6031c01a8291025e15242908243035e041426d82af00120bfc4d342af85622672097c5490a42150c28f8097024e0dac09780eb04f235ac17842918b32118c2a0850f09ca1b345bb899b064626fa115c50f09ca027c190842305fe174201ac105019200d42cc8463071a150c29583e6820b03242d14035818e08ac064859908c6150c2708461006a0fac0d0836b042e12842c281150103060c0c38aad0ae100d6063822b01be03242cc84630a8213942a4850b0a8613c427084610522085c2508d0500fa098c162828b01aa027c04086eb0e2e041417584ab006a0aba06ac5410a1e150c2708321150a2d6462680b501aa02da162ccd712850a462a084e50a92142c06481bb012e049c18880eb04f2098c05e8a3514aa1c14549426394ae0b8c3894243909a214c0048856819b150c2708541150a113a063c0c9019a031c121859908c615242908b9506b222b446088c900120f4c2c04243818e03243a687550eae1d241c6853307f21d72063c291019a031c064859908c6090c13182c5019216641e984630a9214841ac858d131e00244c342638a9212741ac83d304c60bf440380a513ad0bf62a183590a9214842788cd704c6) (q (ReplayFast.packedGroup 6 0x82c67b81d902aa074a006c20b001900666048180801b0084006815b057d00365aa800d00420884276812d063610b421b81b70c56033c00c803b0502069459b83a8801b009c006802102aa006c01d8ce304b5009e015833119ea008411081df003200ac0a9816107be01b412d8193048a012c067803a8043008419a80368043008401b820b024e029a010c0370442082c5a18027006e082c015822100aa022c5c680d304b609945f480ab00422d2c1224055837210b401b820b0056088404b851902e203a416581e10805009e013805480c319dc6244027806e082c11080970a32009c03080ee80ab082c0538037806e0cb4015403784160b9401b40458782059201bc02b066200dc110825516aa0f7c15f8317005500de01b8331005500de02a81010bf200dc0cf81a5008a082c5f84101841600dc02a8b5500560c04006822102ae0f7c0ef8cf50342026421684370202059e0b3830680ab082c015822100aa0a5410b8709037206dc2f54055806e055c110820b16aa0bcc0ef830f079605e201bcb55041600ac02a831b07be08840ef812b029208840ec800d04b604040dc83ff006d01565aa820b03ce06dc0e7816500aa064412d405596aa079c1058099020200ac17983cb052a015418781ae83cf022404c802b09da0e841ef4171804e0a5a0b4c1af066d059e5638528811f059c04782a5055233220b3ccc5173a0a9c6614037885a01b414a8249080500ae01b816709160884107809703b210cc5718519004e00ac1214167806e08841058167018a062c04b84df161203a2089c1690225053650389d905da27d201bc20b006d051e36e86d305da1b5a047cb9f05462e8201bc00d044200dc06881a50082090c1a5403f849e1c1c17586e4806f051c01b803f09222b141c2403f82e2051c1108491011e077c04c803f17e100de0a6817102ca051c67a84330776105419e808f057e079c2f3800b0796015401b819a829b051c1108491029a09920b8c147044205c20bcc1af00a905c62488d2a828f00341a583d9028d023e006808e828f00341a58461028e05e2086c10d02e108560808214849f0ba417786ec849b28044f0836513d503fe07f8118848708841078362843f32b462881e3192907ee29c82f683df0ebc340419988b62b2a086c19903f50346590803b0132077a020c491061100de0b38491044200dc0b08264806f003404781670922088417281ef05ce087c2f382bb021a0ef41818aff006e010412f822d0456049406083f514ca034448541258df21c84092823787ea0eda115c71d14c20344483421f89220b9457181e7892208840f3826502ae19bc67a8439086e06dc2f581f39a9209da0f7c16709220b94571800d011e079c0d78aaf07de0f2c59183c5197a2e6c1548cb4806f124411080370622026401fc309007d079e1d283ee835f14540f38af5172d059e006834a828f0cf40b3833d079e035c006814703de06640d783fb13b906be107804118a60b740d781bd19820a7418c8cba83df27cc50486dd117627941a4892882cf059c1e780d7001a051c16e83cf037a0a74110820f091609940ab816103be0c3c6a583f50e81063e0f981ee82cf059c2da8a5082cf0b74006808f079e083c0a38d2f001a01040de829d031e059a10bc43707260e5410ac31503b1063e0c7809f1889063e0c788fc83f7130450441ef94a22a341b281ee83e72d040fd81ee83cf366c1518b92837b016c6af41af81f62aec02d824483430e9c2bd8cf482f305e40cdc7dd06a629ea0a3c457036a0afc245820f0442051c11c8149080105fe192827682f30cf432140e582fe03920b8c1791409047608380a11add037e02880df027604dc0a5811d0c2a0d4c3d4414b941a0d4c3cc413b86a20d643e087ab0c2a1eea09bc4ad0f4104be20c813106ae0d4c50d40f981f20024507411d944e274430a8a1e820b04141ac85da820b1c9c1a9880e810304141ac8080820b24c41a9876281bf110c12c83530c2103263db893480fb04540b9403380fa00ca051c115099100ce01980d4809f013c217408186a21d9203cc0810ae900ce019833f0bda01e2040c35904e101f619f803280f300cc19f898a80c702540438106806700cc031807901920cb447640798102018c2a88033065a018c03c80bd04f201a423485430a3e028a03cc08100fa01e4031803305720cbc234854d0a02152424e80df106620bc19c882481bf162c06f888b09a223c206fc0df0d562c6c34840df820635d41bd89c281ab2c5c541407d80660cb41e9807c80f301e4040c32d006501e601986fd00c601e42348549093a118410b807d02520fb41e583d70102065409981f3081e22dc47582e9119101f601980630a6e0c04234854309c2147c6b5827906220cbc03e859516e6037c4628d450b3d01e619683cd08c20f4c23485430a3e1bf403c811519de1152031c10500c61114231854309e20354019410580c600cc19689af06aa264206ac32d19ae25441aa893880c7018c06a8033065a1114231854309e204145c18cd70b39041629187c306aa291a07cc2ef0295018e019832d01aa1114231854309e2018c019832f0796111410f8355136212ec016897881ab0f4c0314079842e0f6c01a406380660cb406a800b00c601e43a0859b094d01e60318cdd0a86147c01980bd065a09e46b5807880c7) (ReplayFast.packedGroup 6 0x171429e80b501b6008c1138d5302d600845ea4023934208f40ee842d086e0f1c14b802317bd007611e89a109620cb40f28311017e0c1423d80b50336013c1de808f006e0b9c00e88db0095013e21a842b03860f1c16f82d3070901260068032808f001c0ac8013001a084c10881c903a20cb41878561047a079401989a10962012404782e7006e007402388db046e066a025c01d046e011a024c3b9077e303a023c0590e3900de62a8b5f054a315a015c75b06b2233a010c1050e0602dc2c88747013e2cfc175814a803b2994390809f1215004e003821300260f7a008c22900420042009c00704260034025800702b2054400682130422004c0dd834b003a359c04b808301e610cc0d6842d086e28c4234854309e2086c2ce8ce5004205f200ec0970696080c4d0809701e610b4041801d00da008601180ee803b0fc403d840306ba057c058859d06aa265c11788d080271f343a0855108ba1942003c013000e08a4006833f068a00aa009c01d04f20084009800d000e08f4113822907b20f4c0398036805300a40ed40379aa62fba00ec061061e022401b832d016a0084003833d08be003423e801306760f4c0f28099047a089c23b847b00662684023830d021e0f0c00e4047922e05845a3803a806f0034003801307b2012a010c3cd0025007638786ef04f6328a009c0130682003411e804907a2004e009833d003a003411e8048803b00341e7801d0796079200ec01d02b6001c00983cf003a075408f812d02560cfc000832d0b8a001c0ea812b023e000413c812d022a08a4006804e803b001c00983cf08f600340108037003a0cb419f82530b0600ea01bc033134208f4187832d03b60cfc0dc80b500a900860038021006e0d1c0ed4037844e08a404c804717e10086009832d000e00341e780331342089c11e8229155e0cfc010803700c307e41884037865a15cc3358033134208f404c891700762bec032840904550086196808f05ce0b4401083c30a1a02d2010c0370e31004e0038013025a075408f812b0396008423b8001050e09ac23683de804300340198229079e1f32009c00d000e089c11480cf079e004c0ed84390372035c179823d06220cc41a28d5316b202d406d8369020204fc0b080c1031a00843bb85b08027033c1e780d7001a08f4033806100ce034400680cf079e035c179823d061e0434009829b01c90436003830f00ce0264068800d0112073406783cf01ae0bcc11e847708da010c072c08f02c20da40604067800e0034114806681a30cc4067c00d000e012e114802a808709cc6788b3c805f12cc1b981e1156100460dc8042800f00445a18011005e004406787730372001c021c0e901de010c02580dc819f025c00840b192aa26cc11788f08043227415e8235112a2442008c011067e0082055c95b152e26ec54d8b89152101d601983c51546270428888fe8043004401083450f99008600880910a4a04b408a83330ab60de413c8b190ebd004600883db00220d0419d802080c304346574059920e027c530401180220344006801716c22fbc0408747045e02da024c0d7006626841e28cae80230044006832d067a01240ef81d906f2045409681b904f2013e05a823d009e268402ac0610e05013e2ad8b1904110126008833d065a0034019823d0ac226841e18054803300641c28ac502fd00662f381f2802300443b98675036e0c542198127087210b400c813300ea1dcc072830f00920cc433a800d037202d40bc81af00b20f3c027829c80eb04cc1794059835e09bc5f84049801a0d2c0f283df052a02aa022c3310f99004600883d9001a00aa008c01102b60112015c0330f990046022811f02560854008812d001a01640928045025a00ac213804907be11ac59d404988a60122015c30f008a073c006812d023e04ac02c8179042a021411e802b07be0cc403384b1078609cc0d786bb05aa18ec5d18cc7054a332a033c17506a60d5c46f877c8057085c0154059842a004411e80b501620cc402c849314b22cea022c1d71ace077c04c800d00660114068804b0162019c1ea87cc80cf005c2198439085a043c0068afb00ca019c0db8075047a2bec026814507be0cc41fe80c1047a16c40678bd517e632845f3848107e6078c482407580ea05c2060c409031e32b203ac15300d901160ef830f03ae10e421681b71ace17ac21b800d047a00cc02283cb07aa0bcc06b834b078a055403a818d029a32aa03ac23d018201d401f8ccc82ab0ca40b3404583be00340198155008a05e611e818d078607ba022c1df03ae0c3c0db817902ca01141ef81450662013402d82f9053a06ba022c045015505e6006830f05e606bc0bc83df06620a7402d81aa82f30c3c0d7829502e30f3c1a54155861e08f42b0818506620ca435d81e5011e05d41a988e48267049c1e680348033034400b8065009a0062092c13f008e040603a823d01b62f7a067c18f043e04ca055c2f3035d029e52483590fc5022e3d383531449015634783590ddd003602a833b001901561058055001a08840ec843904fe0c4202ac00d07b6025c00683410416015411687cd0d8a1d0423a87c680ab096c0ca801a806f049438e402b85ca10ea013c877053213f41af8a6480430f4436287cd01aa1d0432884c715b5006e32186c50f9a2bac3a0400d801a10cc23980210442)))) (q (q (ReplayFast.packedGroup 6 0x2884375831f142500861a8802d07ee0f2c538401d87a62dbc1e9844508c60cfc2a0850f0a921484159832d0676164c1a88a79149627bc1e5861514e50066084806301c5004e0cf83cb07da33cc13480d701d500461e980110d8a0fa4008c0010022004c43788cd0f4a070419f86ec802700445b484630a8613c41ac828280230f2c008400d8aca150467080130172052c00687a916ce1e6a006c353067e0032009c5650a9212741a8805106b21ef407887c080230cec1c8832d001f014400780b9026e2cd40a5400f86b20d4401687bb07e61ef2006c8c310ca0704371400b9026265c52080a51489001e4c48aef130d000e3fb83590e4500060018011000e00040da800d08b208040a181f50bee02bc09e80ad01320e82003c00d0002000c22c8011036a08040a181f50bee02bc09e83170c15000e00083cf002600040068003002206d422d81430bee0664054813d0482044402d81930055000e00180130196013c001c33f00220034000845b036a004c0a181f50bee03dc09e83cb04ae2f6400783950006011a000c0130002071c00340018002002c19680448003004c003801908ae00040da808901222f640a48013000e006422b8001012206d40448bd9028202641ec860908ee0f740218153061e0cf417981688033002c00e800d0016008409680010122004c00382470132047c0428089013604540da80370f9a008c246830f003205245ec401988520062011c0270092147c29a83c5005d008601183db000202441a5800d0016004c00382470002008c1e980370052149c0188020806f009c028827b011500c60738bec8043000418680910132004c003860908fa008401d847b011206d41238bd9085200e400c831480530c3c0004023802600040058023006e28c2011c0070c1211f404c8089020e012a000c013000e06d468b860b08ee047c096812b0002115c01440018026001c3058d170046002c096812b023e11dc0da8001005209e421e83db0412014408a80490a3a144c01f8157007a0ec409d8a3e804f015c0184023801a002c00980070c1604b43a383c501ae0f7c19d8343004e0da438180231919015e2438a9a80ab0bbc1d6404f80161f32025c30f075101261cf8b1507122a72023c33b06e100fe50b8351149900f654e8a5d0762369a005c00b048e004200dc03f028d002e005812d0022080412a847d003604841d4860b071e0c5200dc00b025a0044100830f0c15002e00583cd003500e60ce8112804306a4010401b8022004c00d832d0666137c006832f0e821d7c321877d066e10fc32c827b0ca2031c20d8130803700340098011047600e400d84630a9214842a1851f09be002c1ed820901be024c1068047007a2642023c35909321f5a01eca4514261e8c20889388037137c3a0864300360fe456d40398022004c048860b022a137c19f875f163e190a00dc23b08c2118c2a08ce10ca2268c3a382310909002e00580110026137c0068461007216443a38105032e0cb400d403988c208ec23185490b221d1c0828521093a065c66c801b0676014406f82eb017100de19d83de805307e40008603072e00a2017c1050b222ce43a3402b87a2070a009c201002300441e980128047040c07e87ca802700340098007042600cc4d04013806e003400880ed0022001c006823d006e004c0118011045200dc19d832d012e02f407785c51a9a00ba011c1e909ad004e0038213009200ac01c8023000e084c02480130b5203f427740398092001c10882130b1d008e006800704260124454891b139e08443678037004613cc27484b5065a267a01bc00d000e084c0198661001a001c109803306aa0d3c5124031952a2a4432e8a9a804335ec0e24011800e084c0068011006600844e58907155625b41e583c50a22030c2ac402180220f5c0088069001a001c1098033014e06fc0088399001a08f40968007042600cc4d0804b01ae0f146478211004205bc08d84c51a7600c401c84310ab213c429581511932359409c8cd712d100c601988a91306112c01b4021806626840108047007a10c42af85010496065c018404b87960042023c033138e22a401183f508960f2201ec03311fe01d440e823314d900e601980751b0a1c5447f80b30fb100c640e872f07ee00c201bc3b705d62652008c037001a00cc0038213078a08f44d080d70422004401e8127191e05bc15081bf02c62e9407f8038807b00cc01e4031808e1adc01887f0808f08cc602826d0aba03f424e8b390d2d00c607e8030807b0a840df803d0e3a272c483896d06762a2c197805f14c100f633e89a1009600f40278047088e0fdc21883770ab215741db851f093a369c59c82cf04fa04642668504808f23fc40e81b3032e356c02384fa809f258c3ff83f7086233ec59c403d8156256c01e881a80972704454891b086206cc2ac804789e2086201ec40d0abd00de1e88010804700cc4548abf12350086019882312e22aac4e784f91215007619d87cc80271dc41ac893c8023001c10983df000e058c00e80110026049c114802103ba10b4003843702a203bc01e8297078e015c58180e88043025c0094011803a004c114800702b2025c00881dc803b02f4009c013000e0844109800d02b20544023823d00922684258801d0616008415b805715f62af45608bde8043007419689a103ca) (ReplayFast.packedGroup 6 0x3c15883cb0b45005e278800105ea170a009c0170a8613c40008012802f11a400740138b762b442f4401185822f6c0088d3902da053c02d82c880230b045728ad3161e027416d8b12801f003c19e865506a218e2007c2fb0c960d44318400d96c621ea005c001094100260948006800b042c00081348007000400189a3001200141aa834f1186128c4984009800a0d54415883900120e0a002c00500060034007800b1a26150c27888ed12a208d42a9400f960228ba006c0030b81002e2e68d1280130d841aa886480070cec004819f000a000c03581bd001603ec28d40098676000c24880050012069400f800d01ea01da006c01f004e0372004c003000a01ac00580fb048a0134004400b837a1244147807703f50016001848f034e00141f585030ade003c0a74005801a0044002844503d6002c5a8862710010016002883280230f6c1cc800d0b2a004c22e8d130a8613840108011164d004e68985430a3e036451687fd16e61fda008c39900421fb41aa8a2d0fd1003600181a7091e01ac0068503001f05dc0de83cd08090036006833b065a156c008400d8006069c035822d091e08fc2aa83f106ba05dc147841319d5002e5a88820800b2d443f94003800201e40518001000a001c5378005000e002c001898d10d2344c26780c8801700140038a6f0016001c002800d06b21ebc22184650a8233843d7876906de1ee2006c005000e0332005c003000e0c4c002c001000600143a08d130a8619c43be84bd0ca10016002800b10e21ea449f81b1001a110c1968a18801b347403f894c801700140018d130a8613c42a0843f001e0d4c006800b0c5e24c2005c33f0015003e3d187390ace1d8a006c84b121e132c03f833f0d91002e41c841b0d3d0016000807900160d640408005001a1964221843f0e820cb43da400d89a21f7a005c00306b202ec3c1843f0cb2001613d841906760142001c12f067e000c00382088007000c005800708c2003419d8004801b00340078b5110260d64398400f80160afc007400d80160afc03c4005840a1244111819f0ce60104002864902c900160cf829f007606040028d388007001c104801300160afc19683cd001a0cec11d800300322b7a001ca2d03da005c40883b30005005e68985430a3e28b41ac84990e59004e00582bf065a003419d800f10ea110c008c463079a00642a1400d840a0df2005c33f000e0824005800700220cb419d8001001900460098b6908c6150c28f84e1002e35ac00d833b0021006e37688cd15fa1e9200bc7170fb62bf44814013800215fa008c27b0b29003e6898543020a045c03c400b879a001c008822307b6014c01a801307e20e440298463001608b40d1400b8a8613c4270851f0a92000411f800b001e07f42a9896a8027088c1f581a7092209840bb82508023001c00983db002e000400840198a3e006a00bc75f0722118c2a1851f0032005a009c00706760004104839108c6150c28f80130037006c08b8016803721c4440849910c100661c884630a86000400c4017903e005c4054019822e19c200bc4991025003e000800f1101004e0828209145a01e2008c75f020a28b4338400f800221c424c85c680171c443ea887f15fa23e2004c029003d001e1e58011000e24cc00d898b0462268a003c33b001e0f4c008800b003209e4196823b08ca150c2a485410a56142c2908ce10a1e004c00380170062002200bca5f140a2a7c3828a44800f004411d84650a9214842a08ce10a1e004c11d84650a8233842a4849d0022005c57c83f50562093469e8007003a284200bc4650a82143c2a4849d002d004e11d802d16da00ac009835113de29cc30a8a4a8027296c53c836f1389002e1e9801100020cb411d84650a8615242958521093a00bc005823b08ca15042878549093a005c25482b1002603c4126400b8046002c018cd65096d005e4f680171a7a0d440ae402f96de00b41a889ef149629cc30a8a78805b28545238a4313ae185451e402b928a25844948a751295003e1eb800e80132864520800913b5007649b836f143d005e51d8a2114ea284a009c93710d613444c7401187ae00441e584690a8614ac4d187c707c22b6a008c01d07a6005c0088013040a06940c5801f047200a669b802788e2009a00fc225003d00761e5800e802f0f2c008800f044a00741f68183030e34341028165002e081c04683271a7e03a200ec00f08c20044014802b08f211cc00e83a9086a0e3c18889a9012a021c08e401d803a11cc142828101420e8c6b7834a803b089404680ef03120072015c02b001e0044014822504ba08b400dc7c7134612e456d400f805a000400783d308d2152424e86710d8a190c19b87410ca20fd421f840b00362fe402a400f865a08ec1e9800f0b2100b61e9833f066608ec23185490a82148424e8ce10d8a190c19b874108320fd407c8a11089228aa015c205002100a610280c4804f01bc155401d840a05940f880d28023007406a801d00220f4c0198491044a05ec0148351004d00a646582e111a1009e47082e111cd00864158355105d007600e8001088a219c2328543126613c4568401d8042111400e84630a8614ac01180271aca0f2c52040278a8614ac1a88d65079629da011c32b14890086008801d0066089424882e1067e111423185410a1e0cb419d89ed0042)) (q (ReplayFast.packedGroup 3 0x3c0018665001e0024003400b8446003c001852b07ca19a400584911345002e0088d98800f001c2d6854309e216cc55f85ae800f001c000800a800f150c26c8173022a13c4568800f0006001c2fa400b801e000c2a184d90b8601f4003800e800b003c2a1852b002e14240028b51001500162a18013002e13c400285430a3e005c00a80198a561424278801b09410056008802503fe06d415f805d02460454567839d0b460e1c22d843b002a31ac5f880e103ed005622d807104ea0052002c3990b5e2b442d5802503fe0afc02e800517d631946bb80e109a5005e0008543002e0064250854309e2006e56885fa8033) (q (ReplayFast.packedGroup 1 0x2b442f783510be5000e0078469000600142a18001003219341a88632800b00141e985fc800b00042a184f115a20f4c0064003802600142a180070016) (ReplayFast.packedGroup 0 0xf0002150c2344001800a13c400180010b7208742e7400589e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19184 : (runProg 6 (evenMask 217) (s19184,get4 s19184 0) p19184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h5 h23 h28 h30 h46 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u5 Z302 5) 7)
  have u3 := (R u7 (R u5 Z307 5) 7)
  have u15 := (R u7 (R u5 Z308 5) 7)
  have u39 := (R u7 (R u5 Z310 5) 7)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s19184 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5234 u93 93) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1422 84),(R Z5701 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7050,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4422⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u42 42),(R Z5411 u127 127),(R (R (R Z462 u2 2) u9 9) u42 42),(R (R (R Z462 u2 2) u9 9) u42 42)⟩,⟨(R u106 Z1746 106),(R (R Z5837 u109 109) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z3231,(R (R Z7452 u28 28) u80 80),Z3231,Z3231⟩,Z4739⟩,⟨⟨Z774,(R Z5502 u127 127),Z774,Z774⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6424,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3619,(R Z4880 u109 109)⟩,⟨⟨Z1123,Z5595,Z1123,Z1123⟩,⟨(R u108 Z2485 108),(R Z6808 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,(R Z4006 u102 102),Z4986⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5309 u117 117) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 Z1539 126),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2946 57),Z7145,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4494⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u15 15),Z5437,(R (R (R Z514 u3 3) u9 9) u15 15),(R (R (R Z514 u3 3) u9 9) u15 15)⟩,⟨Z1818,Z5866,Z1818,Z1818⟩,⟨Z3339,(R (R Z7651 u21 21) u28 28),Z3339,Z3339⟩,Z4793⟩,⟨⟨(R u84 Z894 84),(R (R Z5524 u93 93) u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z2213 u44 44),Z6576,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3780,(R Z4903 u127 127)⟩,⟨⟨(R u84 Z1221 84),(R Z5624 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6851,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4102,(R Z5007 u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z5334 u93 93),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5746 u102 102) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z3020 57),(R Z7217 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u5 Z4595 5)⟩,⟨⟨Z551,(R Z5455 u102 102),Z551,Z551⟩,⟨Z1857,Z6020,Z1857,Z1857⟩,⟨Z3471,(R Z7767 u28 28),Z3471,Z3471⟩,(R Z4820 u93 93)⟩,⟨⟨(R u84 Z945 84),(R Z5553 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6733 u80 80),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3858,Z4946⟩,⟨⟨Z1296,Z5645,Z1296,Z1296⟩,⟨(R u116 Z2649 116),(R (R Z6889 u6 6) u21 21),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R u5 Z4287 5),(R (R Z5035 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5362 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1656 u80 80),Z5814,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z3071,Z7273,Z3071,Z3071⟩,(R u5 Z4667 5)⟩,⟨⟨Z683,(R (R Z5484 u109 109) u117 117),Z683,Z683⟩,⟨(R u71 Z2022 71),(R Z6244 u13 13),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3564,(R Z4848 u127 127)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5578 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2404,Z6756,Z2404,Z2404⟩,(R u5 Z3895 5),(R Z4967 u93 93)⟩,⟨⟨Z1341,Z5675,Z1341,Z1341⟩,⟨(R (R (R Z2740 u37 37) u54 54) u61 61),(R (R Z6925 u6 6) u13 13),(R (R (R Z2740 u37 37) u54 54) u61 61),(R (R (R Z2740 u37 37) u54 54) u61 61)⟩,Z4358,(R Z5055 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5256,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1428 84),(R Z5706 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2888,(R Z7077 u80 80),Z2888,Z2888⟩,Z4450⟩,⟨⟨(R u106 Z476 106),(R (R Z5423 u93 93) u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1765,(R Z5846 u127 127),Z1765,Z1765⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7469 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4745⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z5507 u127 127),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R u121 Z2125 121),(R (R Z6456 u21 21) u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3649,(R Z4888 u127 127)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5600 u102 102) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2509 57),(R Z6821 u21 21),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4030,(R Z4991 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5315,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1545 126),(R Z5732 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2955 121),Z7153,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4510 u127 127)⟩,⟨⟨Z525,Z5441,Z525,Z525⟩,⟨Z1831,(R (R Z5871 u117 117) u127 127),Z1831,Z1831⟩,⟨Z3353,Z7705,Z3353,Z3353⟩,Z4800⟩,⟨⟨(R u84 Z903 84),(R Z5529 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z2224 108),Z6680,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3789,Z4928⟩,⟨⟨(R u84 Z1227 84),(R Z5630 u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2611 u122 122),Z6862,(R Z2611 u122 122),(R Z2611 u122 122)⟩,(R u5 Z4115 5),(R (R Z5011 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5340,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1614,(R (R Z5752 u102 102) u127 127),Z1614,Z1614⟩,⟨(R u57 Z3030 57),(R Z7248 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4618 u127 127)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5459 u102 102),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R Z6100 u6 6),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117)⟩,⟨Z3491,Z7777,Z3491,Z3491⟩,(R Z4827 u102 102)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5559 u93 93) u109 109),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u108 Z2288 108),Z6740,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3862,Z4954⟩,⟨⟨Z1317,(R (R Z5649 u117 117) u127 127),Z1317,Z1317⟩,⟨(R u116 Z2693 116),(R Z6894 u6 6),(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R Z4298 u117 117),Z5039⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5367 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1692 65),(R Z5820 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7355 u13 13) u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R (R u5 Z4691 5) u127 127)⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5488,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z2041,(R Z6260 u13 13),Z2041,Z2041⟩,Z3575,(R Z4854 u102 102)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z5582 u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6771 u13 13),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,(R u5 Z3939 5),(R Z4973 u93 93)⟩,⟨⟨Z1372,(R Z5679 u127 127),Z1372,Z1372⟩,⟨(R u126 Z2809 126),(R Z6964 u6 6),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R u5 Z4371 5) u93 93),(R Z5211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5263 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1434 84),(R Z5720 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2910 116),Z7102,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4462⟩,⟨⟨(R u106 Z482 106),(R (R Z5427 u93 93) u117 117),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z5855,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩,⟨(R u126 Z3306 126),(R (R Z7572 u21 21) u37 37),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4769⟩,⟨⟨(R u65 Z856 65),(R Z5512 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6476 u21 21),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3722,(R Z4893 u127 127)⟩,⟨⟨(R u71 Z1172 71),(R (R Z5604 u102 102) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2542 121),(R Z6839 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4046 u127 127),Z4997⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1557,(R Z5736 u102 102),Z1557,Z1557⟩,⟨(R u121 Z2959 121),(R Z7183 u13 13),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R u5 Z4527 5) u102 102)⟩,⟨⟨Z540,(R Z5446 u109 109),Z540,Z540⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5968 u13 13),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3417,(R Z7741 u28 28),Z3417,Z3417⟩,Z4808⟩,⟨⟨Z908,(R (R (R Z5534 u93 93) u102 102) u109 109),Z908,Z908⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z6715 u6 6) u13 13),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3823,(R Z4936 u127 127)⟩,⟨⟨(R u57 Z1242 57),Z5635,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2634 u52 52),(R Z6869 u37 37),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4218,(R Z5025 u117 117)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5346,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1633,Z5799,Z1633,Z1633⟩,⟨(R u57 Z3034 57),(R Z7254 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4634 u109 109) u117 117)⟩,⟨⟨(R u108 Z588 108),(R (R Z5463 u102 102) u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u71 Z2007 71),(R Z6176 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3500,Z7824,Z3500,Z3500⟩,(R Z4837 u127 127)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5568 u93 93) u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6745,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3868,Z4959⟩,⟨⟨Z1326,(R (R Z5655 u102 102) u109 109),Z1326,Z1326⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6900 u6 6),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,(R u5 Z4319 5),(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z5372 u102 102) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1700 65),(R (R Z5828 u109 109) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7416 u80 80),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R u5 Z4703 5)⟩,⟨⟨(R u71 Z742 71),(R Z5493 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2076,(R Z6284 u13 13),Z2076,Z2076⟩,Z3591,(R (R Z4858 u102 102) u127 127)⟩,⟨⟨(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),(R (R Z5586 u93 93) u127 127),(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54)⟩,⟨(R Z2452 u127 127),(R Z6780 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,(R u5 Z3967 5),(R Z4977 u93 93)⟩,⟨⟨Z1384,(R Z5685 u109 109),Z1384,Z1384⟩,⟨Z2825,(R (R (R Z6995 u6 6) u28 28) u37 37),Z2825,Z2825⟩,(R Z4386 u93 93),Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5284 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R Z5724 u102 102) u127 127),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2928,(R Z7130 u28 28),Z2928,Z2928⟩,Z4478⟩,⟨⟨(R u106 Z486 106),(R Z5432 u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1814,(R Z5861 u127 127),Z1814,Z1814⟩,⟨Z3326,Z7604,Z3326,Z3326⟩,(R Z4783 u127 127)⟩,⟨⟨(R (R (R Z885 u2 2) u17 17) u20 20),(R (R Z5517 u93 93) u117 117),(R (R (R Z885 u2 2) u17 17) u20 20),(R (R (R Z885 u2 2) u17 17) u20 20)⟩,⟨Z2207,(R Z6512 u37 37),Z2207,Z2207⟩,Z3760,(R Z4899 u117 117)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5619,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2560,(R Z6845 u28 28),Z2560,Z2560⟩,(R Z4078 u102 102),(R Z5003 u102 102)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R Z5329 u93 93) u102 102),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1585,(R (R Z5742 u102 102) u127 127),Z1585,Z1585⟩,⟨(R u121 Z2963 121),(R Z7195 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R u5 Z4547 5) u102 102)⟩,⟨⟨Z545,(R Z5450 u117 117),Z545,Z545⟩,⟨(R u108 Z1849 108),Z5996,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z3425,(R Z7751 u28 28),Z3425,Z3425⟩,(R Z4812 u127 127)⟩,⟨⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23)⟩,⟨(R u108 Z2277 108),(R Z6724 u6 6),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3829,(R Z4941 u102 102)⟩,⟨⟨(R u121 Z1271 121),Z5640,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u116 Z2642 116),(R Z6884 u6 6),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R u5 Z4259 5) u93 93),(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5351 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1650,(R Z5810 u127 127),Z1650,Z1650⟩,⟨(R u121 Z3058 121),Z7262,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4654⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z5478,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u71 Z2016 71),Z6204,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3528,Z4843⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5574 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6752 u21 21),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3882,Z4963⟩,⟨⟨(R Z1337 u122 122),(R Z5661 u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6909 u6 6),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R u5 Z4347 5),Z5049⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z5393 u109 109) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1712,(R (R Z5832 u109 109) u117 117),Z1712,Z1712⟩,⟨(R u126 Z3201 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4722⟩,⟨⟨(R u71 Z749 71),(R Z5498 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2081,(R Z6324 u80 80),Z2081,Z2081⟩,Z3614,Z4874⟩,⟨⟨Z1110,Z5591,Z1110,Z1110⟩,⟨(R u46 Z2458 46),(R Z6786 u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3990,Z4982⟩,⟨⟨Z1391,Z5696,Z1391,Z1391⟩,⟨Z2836,(R Z7028 u6 6),Z2836,Z2836⟩,(R (R u5 Z4403 5) u93 93),(R Z5226 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5243 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1423,(R Z5702 u117 117),Z1423,Z1423⟩,⟨(R Z2876 u127 127),(R Z7069 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4434⟩,⟨⟨(R (R (R Z465 u2 2) u9 9) u42 42),(R Z5419 u93 93),(R (R (R Z465 u2 2) u9 9) u42 42),(R (R (R Z465 u2 2) u9 9) u42 42)⟩,⟨(R u106 Z1753 106),(R Z5842 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7461 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4740 u102 102)⟩,⟨⟨Z777,(R Z5503 u117 117),Z777,Z777⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6428 u37 37),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3620,(R Z4881 u109 109)⟩,⟨⟨Z1124,Z5596,Z1124,Z1124⟩,⟨(R u108 Z2497 108),Z6810,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z4014,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5312 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 Z1541 126),(R (R Z5729 u102 102) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2947 57),Z7147,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4498 u117 117)⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u15 15),Z5438,(R (R (R Z515 u3 3) u9 9) u15 15),(R (R (R Z515 u3 3) u9 9) u15 15)⟩,⟨Z1819,(R Z5868 u127 127),Z1819,Z1819⟩,⟨Z3341,(R Z7652 u21 21),Z3341,Z3341⟩,Z4794⟩,⟨⟨Z895,(R Z5525 u93 93),Z895,Z895⟩,⟨(R Z2214 u44 44),(R Z6580 u37 37),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3782,(R Z4923 u93 93)⟩,⟨⟨Z1223,(R Z5625 u109 109),Z1223,Z1223⟩,⟨(R u116 Z2589 116),Z6853,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R u5 Z4103 5),(R (R Z5008 u102 102) u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z5335 u93 93),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1604 u127 127),(R (R Z5747 u102 102) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z3021 57),Z7224,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4602⟩,⟨⟨Z557,(R (R Z5456 u102 102) u109 109),Z557,Z557⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6032 u6 6),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z3472,Z7769,Z3472,Z3472⟩,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u84 Z952 84),(R (R Z5555 u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6735,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3859,Z4949⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5646 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2655,(R (R Z6891 u6 6) u28 28),Z2655,Z2655⟩,(R u5 Z4291 5),Z5036⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5364 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1657 u80 80),(R Z5815 u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7275,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4670 u127 127)⟩,⟨⟨Z684,(R Z5485 u109 109),Z684,Z684⟩,⟨(R u71 Z2023 71),(R (R Z6248 u13 13) u21 21),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3570,(R (R Z4851 u102 102) u109 109)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5579 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2407,Z6759,Z2407,Z2407⟩,(R u5 Z3899 5),(R (R Z4968 u93 93) u102 102)⟩,⟨⟨Z1358,(R Z5676 u117 117),Z1358,Z1358⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R Z6939 u6 6) u80 80),(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,(R u5 Z4359 5),(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5257 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1431 84),(R Z5707 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7079 u80 80),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R u5 Z4451 5)⟩,⟨⟨Z478,(R Z5424 u93 93),Z478,Z478⟩,⟨Z1773,Z5850,Z1773,Z1773⟩,⟨(R u126 Z3303 126),(R Z7471 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4747 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5508 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6460 u21 21),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3656,(R Z4890 u117 117)⟩,⟨⟨(R u71 Z1167 71),(R Z5601 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2512 57),Z6831,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4038,Z4993⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5316 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u126 Z1546 126),(R Z5733 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2956 121),Z7155,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4518 u102 102)⟩,⟨⟨Z526,(R Z5442 u127 127),Z526,Z526⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5872 u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3355,(R Z7736 u28 28),Z3355,Z3355⟩,Z4801⟩,⟨⟨(R u84 Z904 84),(R Z5530 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2241,Z6688,Z2241,Z2241⟩,Z3803,(R Z4929 u109 109)⟩,⟨⟨Z1232,(R (R Z5631 u109 109) u127 127),Z1232,Z1232⟩,⟨Z2613,(R Z6863 u37 37),Z2613,Z2613⟩,(R u5 Z4191 5),(R Z5021 u109 109)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5341 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5793 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3031 57),(R Z7249 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R u5 Z4623 5) u109 109)⟩,⟨⟨Z574,(R (R Z5460 u102 102) u117 117),Z574,Z574⟩,⟨(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R Z6112 u80 80),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117)⟩,⟨Z3493,Z7779,Z3493,Z3493⟩,Z4832⟩,⟨⟨(R u84 Z1001 84),(R (R Z5563 u93 93) u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z2293 108),Z6741,(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3863,(R Z4955 u102 102)⟩,⟨⟨Z1319,Z5650,Z1319,Z1319⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6895 u6 6) u37 37),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4306,Z5040⟩⟩,⟨⟨⟨(R Z386 u80 80),(R Z5368 u102 102),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u65 Z1694 65),(R Z5821 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z3103 108),(R (R (R Z7356 u13 13) u28 28) u37 37),(R u108 Z3103 108),(R u108 Z3103 108)⟩,(R (R u5 Z4695 5) u117 117)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5489,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z2042,(R Z6264 u13 13),Z2042,Z2042⟩,Z3578,(R (R Z4855 u102 102) u117 117)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R Z2449 u109 109),(R Z6774 u13 13),(R Z2449 u109 109),(R Z2449 u109 109)⟩,(R u5 Z3947 5),(R Z4974 u93 93)⟩,⟨⟨Z1373,(R Z5682 u109 109),Z1373,Z1373⟩,⟨(R u126 Z2813 126),(R (R (R Z6972 u6 6) u21 21) u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4374 u93 93),Z5213⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5267 u102 102) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1435 84),(R (R Z5721 u102 102) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2916 116),Z7104,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4466 u127 127)⟩,⟨⟨Z483,(R Z5428 u93 93),Z483,Z483⟩,⟨Z1799,(R Z5857 u117 117),Z1799,Z1799⟩,⟨(R Z3315 u127 127),(R Z7590 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4778⟩,⟨⟨Z859,(R (R Z5513 u93 93) u109 109),Z859,Z859⟩,⟨Z2189,(R Z6484 u21 21),Z2189,Z2189⟩,Z3742,(R Z4894 u117 117)⟩,⟨⟨(R u71 Z1175 71),(R Z5605 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2547 121),(R Z6840 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4062,(R Z4998 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5326 u127 127),Z141,Z141⟩,⟨Z1560,(R (R Z5737 u102 102) u127 127),Z1560,Z1560⟩,⟨(R u121 Z2960 121),(R Z7189 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R u5 Z4531 5) u102 102)⟩,⟨⟨Z541,Z5447,Z541,Z541⟩,⟨Z1845,(R Z5972 u80 80),Z1845,Z1845⟩,⟨Z3418,(R Z7743 u28 28),Z3418,Z3418⟩,(R Z4809 u117 117)⟩,⟨⟨Z910,(R (R Z5535 u93 93) u102 102),Z910,Z910⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6716 u6 6) u80 80),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3826,Z4937⟩,⟨⟨(R u57 Z1248 57),(R Z5637 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2635 u52 52),Z6875,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R u5 Z4251 5) u127 127),Z5026⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5347,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1637,Z5800,Z1637,Z1637⟩,⟨(R u121 Z3046 121),(R Z7256 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4642 u109 109)⟩,⟨⟨(R Z593 u80 80),Z5475,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u71 Z2010 71),(R Z6188 u21 21),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3501,(R Z4838 u102 102)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5569 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6747,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3875,Z4960⟩,⟨⟨Z1328,(R Z5656 u102 102),Z1328,Z1328⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6902 u6 6) u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4322,Z5044⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5384,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1701 65),(R Z5829 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z3195 126),(R Z7418 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4706 u127 127)⟩,⟨⟨(R u71 Z745 71),Z5494,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2077 u102 102),(R Z6292 u13 13),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3593,(R Z4868 u109 109)⟩,⟨⟨(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R Z5587 u102 102),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6782 u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,(R (R u5 Z3971 5) u127 127),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z1388,Z5690,Z1388,Z1388⟩,⟨Z2826,(R (R Z6998 u6 6) u28 28),Z2826,Z2826⟩,(R (R (R u5 Z4391 5) u93 93) u109 109),(R Z5221 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5301,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R Z5725 u102 102) u109 109),(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨(R u57 Z2939 57),(R Z7132 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4482 u109 109)⟩,⟨⟨Z487,Z5434,Z487,Z487⟩,⟨Z1815,(R Z5862 u127 127),Z1815,Z1815⟩,⟨Z3333,Z7613,Z3333,Z3333⟩,(R Z4785 u93 93)⟩,⟨⟨(R (R Z886 u17 17) u20 20),(R Z5519 u93 93),(R (R Z886 u17 17) u20 20),(R (R Z886 u17 17) u20 20)⟩,⟨Z2209,Z6532,Z2209,Z2209⟩,Z3763,(R (R Z4900 u117 117) u127 127)⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5621 u117 117),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6847 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4086,(R (R Z5004 u102 102) u109 109)⟩⟩,⟨⟨⟨Z189,(R Z5331 u93 93),Z189,Z189⟩,⟨(R Z1600 u93 93),(R (R Z5743 u102 102) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7197 u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4550 u102 102) u127 127)⟩,⟨⟨Z546,Z5451,Z546,Z546⟩,⟨(R u116 Z1850 116),Z6004,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z3427,(R Z7753 u28 28),Z3427,Z3427⟩,(R Z4813 u93 93)⟩,⟨⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R Z5539 u93 93) u102 102),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z6726 u6 6),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3830,Z4943⟩,⟨⟨(R u121 Z1276 121),Z5641,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u116 Z2644 116),(R (R Z6885 u6 6) u13 13),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R u5 Z4263 5),(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5354,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1653 u80 80),(R Z5811 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z3059 121),Z7265,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u5 Z4655 5)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z5479,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u71 Z2018 71),Z6208,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3545,(R Z4845 u117 117)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5575 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6753,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3883,Z4964⟩,⟨⟨(R Z1338 u122 122),(R (R Z5662 u102 102) u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6910 u6 6),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z4350,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5394 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1724,(R (R Z5833 u109 109) u117 117),Z1724,Z1724⟩,⟨(R u126 Z3203 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4730 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5499 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2082 u102 102),(R (R Z6328 u37 37) u80 80),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3615,(R Z4875 u127 127)⟩,⟨⟨Z1114,Z5592,Z1114,Z1114⟩,⟨Z2463,(R (R Z6787 u37 37) u80 80),Z2463,Z2463⟩,(R Z3994 u93 93),(R Z4983 u109 109)⟩,⟨⟨Z1392,(R Z5697 u127 127),Z1392,Z1392⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7043 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R (R u5 Z4407 5) u93 93) u117 117),(R Z5228 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5246 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1425 84),(R (R Z5704 u117 117) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7072 u28 28) u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4438 u109 109)⟩,⟨⟨Z472,(R (R Z5420 u93 93) u102 102),Z472,Z472⟩,⟨(R u106 Z1758 106),Z5844,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7463 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4743 u109 109)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R (R Z5505 u117 117) u127 127),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6432,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3639,(R (R Z4882 u109 109) u127 127)⟩,⟨⟨Z1125,(R Z5597 u127 127),Z1125,Z1125⟩,⟨(R (R Z2504 u80 80) u110 110),Z6813,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,(R Z4018 u109 109),Z4988⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5313 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u126 Z1542 126),(R (R Z5730 u102 102) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7149,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4502⟩,⟨⟨(R (R (R Z519 u3 3) u9 9) u15 15),(R Z5439 u117 117),(R (R (R Z519 u3 3) u9 9) u15 15),(R (R (R Z519 u3 3) u9 9) u15 15)⟩,⟨Z1822,(R Z5869 u117 117),Z1822,Z1822⟩,⟨Z3351,(R (R Z7654 u21 21) u37 37),Z3351,Z3351⟩,Z4796⟩,⟨⟨Z899,(R Z5526 u93 93),Z899,Z899⟩,⟨(R u108 Z2220 108),Z6592,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3784,Z4925⟩,⟨⟨(R u84 Z1225 84),(R Z5626 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u116 Z2598 116),Z6855,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4110,(R Z5009 u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z5337 u93 93),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z3022 57),(R (R Z7228 u21 21) u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4610⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5457 u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6036 u6 6),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z3488,Z7771,Z3488,Z3488⟩,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨Z969,(R Z5556 u93 93),Z969,Z969⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6737,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3860,(R Z4952 u93 93)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5647 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2659,(R Z6892 u6 6),Z2659,Z2659⟩,Z4294,Z5037⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z5365 u102 102) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1658 u80 80),(R Z5816 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7333 u13 13) u21 21) u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R u5 Z4679 5) u117 117)⟩,⟨⟨Z686,(R Z5486 u109 109),Z686,Z686⟩,⟨Z2024,(R Z6252 u13 13),Z2024,Z2024⟩,Z3572,(R Z4852 u102 102)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2413,Z6761,Z2413,Z2413⟩,(R u5 Z3923 5),(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R Z1364 u28 28),Z5677,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61),(R (R Z6941 u6 6) u80 80),(R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61),(R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61)⟩,Z4362,(R Z5208 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5259 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1432,(R (R Z5717 u102 102) u109 109),Z1432,Z1432⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7090,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R u5 Z4455 5) u117 117)⟩,⟨⟨(R u106 Z479 106),(R Z5425 u93 93),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z5851 u127 127),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩,⟨(R u126 Z3304 126),(R Z7487 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4748⟩,⟨⟨(R u65 Z849 65),(R Z5509 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6468 u21 21),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3658,Z4891⟩,⟨⟨(R u71 Z1169 71),(R Z5602 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2518 57),Z6832,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4042,(R Z4994 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5318,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1553,(R (R Z5734 u102 102) u117 117),Z1553,Z1553⟩,⟨(R u121 Z2957 121),Z7164,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R u5 Z4523 5) u102 102) u109 109)⟩,⟨⟨Z535,(R Z5443 u102 102),Z535,Z535⟩,⟨(R (R Z1842 u44 44) u52 52),Z5960,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3357,(R Z7738 u28 28),Z3357,Z3357⟩,(R Z4802 u102 102)⟩,⟨⟨(R u84 Z905 84),(R (R Z5531 u93 93) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6713 u6 6),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3805,Z4932⟩,⟨⟨Z1235,Z5632,Z1235,Z1235⟩,⟨Z2625,Z6864,Z2625,Z2625⟩,(R u5 Z4195 5),Z5022⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5343,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5794 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3032 57),(R Z7250 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R u5 Z4627 5) u109 109)⟩,⟨⟨(R u108 Z582 108),(R Z5461 u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6144,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨Z3495,Z7790,Z3495,Z3495⟩,(R Z4834 u117 117)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u46 Z2296 46),(R Z6742 u37 37),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3864,Z4957⟩,⟨⟨Z1320,(R Z5651 u127 127),Z1320,Z1320⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6896 u6 6),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4310 u127 127),(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5369 u102 102) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1695 65),(R (R Z5822 u109 109) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z7406 u80 80),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,Z4698⟩,⟨⟨(R Z703 u110 110),(R Z5490 u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z2044,(R Z6268 u13 13),Z2044,Z2044⟩,Z3579,(R Z4856 u102 102)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5584 u93 93),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6776 u13 13),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,(R u5 Z3955 5),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z1374,(R (R Z5683 u109 109) u117 117),Z1374,Z1374⟩,⟨(R u126 Z2816 126),(R (R Z6974 u6 6) u21 21),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R u5 Z4375 5) u93 93),Z5215⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5279,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1437 84),(R Z5722 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2917 116),Z7123,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R u5 Z4467 5) u127 127)⟩,⟨⟨(R u106 Z484 106),(R Z5429 u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1805,(R Z5858 u117 117),Z1805,Z1805⟩,⟨Z3318,(R Z7594 u28 28),Z3318,Z3318⟩,(R Z4780 u117 117)⟩,⟨⟨Z864,(R Z5515 u93 93),Z864,Z864⟩,⟨Z2202,(R Z6492 u21 21),Z2202,Z2202⟩,Z3750,Z4896⟩,⟨⟨Z1182,(R Z5606 u102 102),Z1182,Z1182⟩,⟨(R u121 Z2548 121),(R Z6841 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4066 u93 93),Z5000⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R Z5327 u93 93),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨Z1566,(R (R Z5739 u102 102) u117 117),Z1566,Z1566⟩,⟨(R u121 Z2961 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R u5 Z4535 5) u102 102)⟩,⟨⟨Z543,Z5448,Z543,Z543⟩,⟨(R u108 Z1846 108),(R Z5984 u21 21),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z3422,(R Z7747 u28 28),Z3422,Z3422⟩,Z4810⟩,⟨⟨Z915,(R (R Z5536 u93 93) u102 102),Z915,Z915⟩,⟨(R u108 Z2275 108),(R (R Z6719 u6 6) u21 21),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3827,(R Z4938 u93 93)⟩,⟨⟨(R u121 Z1265 121),Z5638,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2637 u52 52),Z6877,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4254,(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5348 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1639,(R Z5803 u117 117),Z1639,Z1639⟩,⟨(R u121 Z3047 121),Z7257,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R u5 Z4643 5) u109 109)⟩,⟨⟨Z626,Z5476,Z626,Z626⟩,⟨(R u71 Z2012 71),Z6192,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3503,Z4840⟩,⟨⟨(R u84 Z1008 84),(R (R Z5571 u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6748 u13 13),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3880,Z4961⟩,⟨⟨Z1331,(R (R Z5659 u102 102) u117 117),Z1331,Z1331⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6905 u6 6) u21 21),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4326 u102 102),(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5389 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1703 65),(R Z5830 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z3197 126),(R Z7420 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R u5 Z4707 5) u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z5495 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2078 u102 102),(R (R Z6304 u21 21) u80 80),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3594,Z4869⟩,⟨⟨Z1105,Z5589,Z1105,Z1105⟩,⟨Z2454,(R (R Z6783 u28 28) u80 80),Z2454,Z2454⟩,Z3974,Z4979⟩,⟨⟨Z1389,Z5691,Z1389,Z1389⟩,⟨Z2827,(R Z7002 u6 6),Z2827,Z2827⟩,(R (R u5 Z4399 5) u93 93),(R Z5223 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5305,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61),(R (R Z5726 u102 102) u109 109),(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61),(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61)⟩,⟨(R u57 Z2941 57),Z7138,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4486⟩,⟨⟨Z493,(R Z5435 u109 109),Z493,Z493⟩,⟨Z1816,(R Z5864 u117 117),Z1816,Z1816⟩,⟨Z3335,Z7615,Z3335,Z3335⟩,Z4787⟩,⟨⟨(R (R (R Z887 u2 2) u17 17) u20 20),(R (R Z5521 u93 93) u102 102),(R (R (R Z887 u2 2) u17 17) u20 20),(R (R (R Z887 u2 2) u17 17) u20 20)⟩,⟨(R Z2210 u44 44),(R Z6544 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3775,Z4901⟩,⟨⟨(R u84 Z1215 84),Z5622,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6848,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R u5 Z4095 5),(R Z5005 u102 102)⟩⟩,⟨⟨⟨Z290,(R (R Z5332 u93 93) u109 109),Z290,Z290⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5744 u102 102),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z3018,(R Z7199 u80 80),Z3018,Z3018⟩,(R Z4590 u109 109)⟩,⟨⟨Z547,Z5452,Z547,Z547⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6008 u37 37),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z3434,(R (R Z7754 u28 28) u37 37),Z3434,Z3434⟩,(R Z4814 u93 93)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5540 u93 93) u102 102),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6728 u6 6),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3833,(R Z4944 u109 109)⟩,⟨⟨(R u121 Z1277 121),(R Z5642 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u116 Z2645 116),(R (R Z6886 u6 6) u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4266,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z5357,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1654,(R Z5812 u117 117),Z1654,Z1654⟩,⟨(R u121 Z3060 121),Z7267,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4662⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z5480 u127 127),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u71 Z2019 71),(R Z6212 u37 37),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3547,Z4846⟩,⟨⟨(R u84 Z1013 84),(R (R Z5576 u93 93) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2401,(R Z6754 u28 28),Z2401,Z2401⟩,Z3884,(R Z4965 u127 127)⟩,⟨⟨(R Z1339 u122 122),Z5673,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6912 u6 6),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,(R u5 Z4351 5),(R Z5052 u117 117)⟩⟩,⟨⟨⟨Z440,(R Z5402 u127 127),Z440,Z440⟩,⟨(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R (R Z1734 u2 2) u33 33) u42 42)⟩,⟨(R u126 Z3208 126),(R (R Z7448 u28 28) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R u5 Z4731 5) u127 127)⟩,⟨⟨Z770,Z5500,Z770,Z770⟩,⟨Z2083,(R Z6332 u80 80),Z2083,Z2083⟩,Z3616,(R Z4876 u109 109)⟩,⟨⟨Z1118,Z5593,Z1118,Z1118⟩,⟨(R u46 Z2469 46),(R Z6788 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3998,Z4984⟩,⟨⟨Z1393,(R Z5698 u117 117),Z1393,Z1393⟩,⟨(R (R Z2873 u117 117) u127 127),Z7046,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R (R u5 Z4411 5) u93 93),(R (R Z5231 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5247 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1426,Z5705,Z1426,Z1426⟩,⟨Z2878,(R Z7075 u80 80),Z2878,Z2878⟩,(R u5 Z4447 5)⟩,⟨⟨(R u106 Z473 106),(R Z5422 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1761 u102 102),Z5845,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7465 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4744⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5506,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u121 Z2123 121),(R Z6452 u21 21),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3642,Z4886⟩,⟨⟨Z1128,(R Z5599 u102 102),Z1128,Z1128⟩,⟨Z2507,Z6815,Z2507,Z2507⟩,Z4022,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5314,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1544 126),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2954 121),(R Z7152 u37 37),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4506⟩,⟨⟨Z522,Z5440,Z522,Z522⟩,⟨Z1825,(R (R Z5870 u117 117) u127 127),Z1825,Z1825⟩,⟨Z3352,(R Z7688 u28 28),Z3352,Z3352⟩,(R Z4799 u93 93)⟩,⟨⟨(R u84 Z901 84),(R (R Z5528 u93 93) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z2221 108),(R Z6632 u37 37),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3787,(R Z4926 u102 102)⟩,⟨⟨(R u84 Z1226 84),(R Z5629 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u116 Z2602 116),Z6860,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4114,(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5339 u93 93) u127 127),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1606,(R (R Z5751 u102 102) u127 127),Z1606,Z1606⟩,⟨(R u57 Z3029 57),(R (R Z7232 u21 21) u37 37),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4614⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5458 u102 102),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u109 109),(R (R Z6044 u6 6) u80 80),(R (R (R Z1919 u69 69) u102 102) u109 109),(R (R (R Z1919 u69 69) u102 102) u109 109)⟩,⟨Z3489,Z7773,Z3489,Z3489⟩,Z4826⟩,⟨⟨(R u84 Z997 84),(R (R Z5558 u93 93) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z2285 108),(R Z6738 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3861,Z4953⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5648 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2665,(R Z6893 u6 6),Z2665,Z2665⟩,(R u5 Z4295 5),(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z5366 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1689 65),(R (R Z5819 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7337 u13 13) u21 21) u37 37),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R u5 Z4683 5)⟩,⟨⟨Z695,(R (R Z5487 u109 109) u127 127),Z695,Z695⟩,⟨Z2030,(R (R Z6256 u13 13) u28 28),Z2030,Z2030⟩,Z3574,(R Z4853 u102 102)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R (R Z5581 u93 93) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z2425 u15 15) u39 39),(R (R Z6764 u13 13) u80 80),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,(R u5 Z3927 5),(R Z4972 u93 93)⟩,⟨⟨(R Z1365 u28 28),Z5678,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),(R (R Z6961 u6 6) u28 28),(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61)⟩,(R Z4366 u127 127),Z5210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5260 u102 102) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1433,(R Z5718 u102 102),Z1433,Z1433⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7100,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R u5 Z4459 5)⟩,⟨⟨Z480,(R Z5426 u93 93),Z480,Z480⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z5852 u127 127),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩,⟨(R u126 Z3305 126),Z7538,(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4749⟩,⟨⟨(R u65 Z854 65),(R (R Z5510 u93 93) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6472 u21 21) u37 37),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3716,Z4892⟩,⟨⟨(R u71 Z1171 71),(R Z5603 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2541 121),Z6834,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R u5 Z4043 5),Z4995⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1554,(R Z5735 u102 102),Z1554,Z1554⟩,⟨(R u121 Z2958 121),Z7166,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4526 u102 102)⟩,⟨⟨Z538,Z5445,Z538,Z538⟩,⟨(R (R Z1843 u44 44) u52 52),Z5964,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3413,(R Z7740 u28 28),Z3413,Z3413⟩,Z4807⟩,⟨⟨Z907,(R (R Z5533 u93 93) u102 102),Z907,Z907⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6714 u6 6),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3806,Z4935⟩,⟨⟨(R u57 Z1239 57),(R Z5634 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2632,Z6866,Z2632,Z2632⟩,(R (R u5 Z4199 5) u93 93),Z5023⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5345,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5795 u109 109) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3033 57),(R Z7252 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4630 u109 109)⟩,⟨⟨(R u108 Z587 108),(R Z5462 u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u46 Z1935 46),(R Z6148 u37 37),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3498,Z7798,Z3498,Z3498⟩,Z4836⟩,⟨⟨(R u84 Z1004 84),(R Z5566 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6743,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3866,(R Z4958 u109 109)⟩,⟨⟨Z1322,(R Z5652 u127 127),Z1322,Z1322⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6898 u6 6),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R (R u5 Z4311 5) u127 127),Z5042⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5370 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),(R (R Z5827 u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z3107 108),(R (R Z7413 u28 28) u80 80),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4702⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5491,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z2047,(R (R Z6272 u13 13) u37 37),Z2047,Z2047⟩,Z3589,(R Z4857 u102 102)⟩,⟨⟨Z1076,(R (R Z5585 u93 93) u127 127),Z1076,Z1076⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6779 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,(R u5 Z3963 5),(R Z4976 u93 93)⟩,⟨⟨Z1375,(R Z5684 u109 109),Z1375,Z1375⟩,⟨(R (R Z2821 u102 102) u117 117),(R (R Z6992 u6 6) u28 28),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R (R (R u5 Z4379 5) u93 93) u102 102),(R Z5218 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5281 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1443,(R Z5723 u102 102),Z1443,Z1443⟩,⟨(R u116 Z2921 116),(R Z7128 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4470 u102 102)⟩,⟨⟨(R u106 Z485 106),Z5431,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1813,Z5860,Z1813,Z1813⟩,⟨Z3322,Z7602,Z3322,Z3322⟩,Z4782⟩,⟨⟨Z882,(R Z5516 u93 93),Z882,Z882⟩,⟨Z2204,Z6500,Z2204,Z2204⟩,Z3756,(R Z4898 u117 117)⟩,⟨⟨Z1197,(R (R Z5607 u102 102) u127 127),Z1197,Z1197⟩,⟨(R Z2556 u117 117),(R Z6843 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4074,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z5328 u93 93),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z5740 u102 102),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u121 Z2962 121),(R Z7194 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4546 u102 102)⟩,⟨⟨Z544,Z5449,Z544,Z544⟩,⟨(R u116 Z1847 116),(R Z5992 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3424,(R Z7749 u28 28),Z3424,Z3424⟩,Z4811⟩,⟨⟨Z917,(R (R Z5537 u93 93) u102 102),Z917,Z917⟩,⟨(R u108 Z2276 108),(R (R Z6721 u6 6) u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3828,Z4939⟩,⟨⟨(R u121 Z1270 121),(R Z5639 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u116 Z2640 116),Z6882,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R u5 Z4255 5),(R Z5029 u109 109)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5349,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1643,(R Z5807 u117 117),Z1643,Z1643⟩,⟨(R u121 Z3048 121),Z7258,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5477 u117 117),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u71 Z2013 71),Z6200,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3505,Z4842⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5573 u93 93) u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6749 u80 80),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3881,(R Z4962 u117 117)⟩,⟨⟨(R Z1336 u122 122),(R Z5660 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6907 u6 6) u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z4334,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5390 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1706,(R (R Z5831 u109 109) u127 127),Z1706,Z1706⟩,⟨(R u126 Z3199 126),(R (R Z7444 u28 28) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4714 u117 117)⟩,⟨⟨(R u71 Z748 71),Z5496,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2079 u102 102),(R Z6316 u80 80),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3610,(R Z4872 u117 117)⟩,⟨⟨Z1108,(R Z5590 u109 109),Z1108,Z1108⟩,⟨(R u46 Z2456 46),(R Z6785 u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3986,(R Z4980 u102 102)⟩,⟨⟨Z1390,(R Z5692 u127 127),Z1390,Z1390⟩,⟨Z2830,(R Z7019 u6 6),Z2830,Z2830⟩,(R Z4402 u93 93),(R (R Z5224 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5306 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),(R (R Z5727 u102 102) u109 109),(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61)⟩,⟨(R u57 Z2945 57),Z7140,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4490⟩,⟨⟨Z503,Z5436,Z503,Z503⟩,⟨Z1817,(R (R Z5865 u117 117) u127 127),Z1817,Z1817⟩,⟨Z3337,(R (R Z7645 u21 21) u28 28),Z3337,Z3337⟩,(R Z4788 u102 102)⟩,⟨⟨(R u84 Z892 84),(R Z5523 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z2212 u44 44),(R (R Z6548 u28 28) u37 37),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3776,(R Z4902 u127 127)⟩,⟨⟨(R u84 Z1219 84),Z5623,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6849,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4098,(R Z5006 u102 102)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5333 u93 93),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5745 u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z3019 57),Z7210,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4594⟩,⟨⟨Z548,(R Z5453 u127 127),Z548,Z548⟩,⟨(R u108 Z1855 108),Z6012,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z3437,(R Z7760 u28 28),Z3437,Z3437⟩,(R Z4819 u93 93)⟩,⟨⟨(R (R (R Z943 u3 3) u17 17) u23 23),(R (R (R Z5541 u93 93) u102 102) u127 127),(R (R (R Z943 u3 3) u17 17) u23 23),(R (R (R Z943 u3 3) u17 17) u23 23)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6731,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3854,Z4945⟩,⟨⟨Z1288,(R Z5643 u117 117),Z1288,Z1288⟩,⟨(R u116 Z2647 116),(R Z6888 u6 6),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4278,(R Z5033 u109 109)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5361,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1655 u80 80),(R (R Z5813 u117 117) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z3069 u127 127),Z7269,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4666⟩,⟨⟨Z652,(R Z5481 u109 109),Z652,Z652⟩,⟨(R u71 Z2021 71),Z6216,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3563,Z4847⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5577 u93 93) u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2402,Z6755,Z2402,Z2402⟩,Z3886,(R Z4966 u93 93)⟩,⟨⟨(R Z1340 u122 122),Z5674,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u116 Z2713 116),(R (R Z6923 u6 6) u13 13),(R u116 Z2713 116),(R u116 Z2713 116)⟩,(R (R u5 Z4355 5) u117 117),(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨Z452,(R Z5407 u127 127),Z452,Z452⟩,⟨(R u106 Z1740 106),(R (R Z5836 u109 109) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7450 u28 28) u80 80),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,Z4735⟩,⟨⟨Z771,Z5501,Z771,Z771⟩,⟨(R u57 Z2095 57),(R Z6404 u21 21),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3617,(R (R Z4879 u109 109) u117 117)⟩,⟨⟨Z1121,(R Z5594 u117 117),Z1121,Z1121⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6790 u80 80),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z4002,Z4985⟩,⟨⟨Z1421,Z5699,Z1421,Z1421⟩,⟨(R Z2874 u117 117),Z7048,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4414 u93 93),(R Z5233 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19184 ok19184)
