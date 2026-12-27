import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s25822 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150395792063801491480) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 1080989262411497530) (lf 15369412773) (lf 15369412773)) (node (lf 119311307415701) (lf 16443621486) (lf 119311307415701) (lf 119311307415701)) (lf 69826438225983)) (node (node (lf 106507) (lf 819749695013699628) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1026940568519524424) (lf 16040452263) (lf 16040452263)) (node (lf 1810637) (lf 118756651761676) (lf 1810637) (lf 1810637)) (lf 3277119)) (node (node (lf 1237015) (lf 1035926877187293236) (lf 1237015) (lf 1237015)) (node (lf 105565935550622) (lf 1080989263351119972) (lf 105565935550622) (lf 105565935550622)) (node (lf 131407143526599) (lf 108864402407486) (lf 131407143526599) (lf 131407143526599)) (lf 3375481)) (node (node (lf 120956615032972) (lf 864791191127326774) (lf 120956615032972) (lf 120956615032972)) (node (lf 58829979623499) (lf 1130525562327777302) (lf 58829979623499) (lf 58829979623499)) (lf 202317723713640) (lf 126453166161978))) (node (node (node (lf 1335431) (lf 1116976278525132824) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 1035933474257174592) (lf 15503646887) (lf 15503646887)) (node (lf 1108007568621060294) (lf 1130514570432561222) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3227913)) (node (node (lf 918828891447050372) (lf 7527136367765052981292) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 1117019159478976584) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401457315872) (lf 7969885233938512265236) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244363)) (node (node (lf 13745439023113) (lf 954862082686779444) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 1130493675550572552) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243913) (lf 130856380121176) (lf 62129454243913) (lf 62129454243913)) (lf 83571943997464)) (node (node (lf 14966595743) (lf 981884782781349942) (lf 14966595743) (lf 14966595743)) (node (lf 14832738507) (lf 16442982432) (lf 14832738507) (lf 14832738507)) (lf 2007267) (lf 119855827861576))) (node (node (node (lf 4630618117) (lf 7822338305145354944536) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 9150539929242110165056) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526426767385) (lf 81372987424776) (lf 66526426767385) (lf 66526426767385)) (lf 3178773)) (node (node (lf 2214731785) (lf 1116987273641525292) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 112158642618444) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 91269800181786) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 88520954912905) (lf 954862085505450036) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377247941) (lf 1130491476795719692) (lf 125908377247941) (lf 125908377247941)) (lf 16712081641) (lf 1008900883859898412)) (node (node (lf 12953329823) (lf 1008911876090232890) (lf 12953329823) (lf 12953329823)) (node (lf 6375989319) (lf 1130534359360454692) (lf 6375989319) (lf 6375989319)) (lf 2007253) (lf 123154362876000))) (node (node (node (lf 188423) (lf 6715425585324827770924) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 1035933475868033088) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610245066955) (lf 130851011411976) (lf 122610245066955) (lf 122610245066955)) (lf 3178785)) (node (node (lf 46732801155093) (lf 1116987274044571692) (lf 46732801155093) (lf 46732801155093)) (node (lf 532533) (lf 1117009264277127252) (lf 532533) (lf 532533)) (node (lf 9003074085041039229092) (lf 111061815083046) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408231)) (node (node (lf 85232590957989897410068490) (lf 864791188308705334) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027736546106338197510) (lf 1103489670777962516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856929839) (lf 100059450884103)) (node (node (lf 15235063971) (lf 8456306746) (lf 15235063971) (lf 15235063971)) (node (lf 14295916691) (lf 1130514568553513002) (lf 14295916691) (lf 14295916691)) (lf 1693419988264484952) (lf 8043555118842196099096)))) (node (node (node (node (lf 286731) (lf 819738699897421848) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1080990361923141690) (lf 125905692565637) (lf 125905692565637)) (node (lf 9002984002601856041108) (lf 1130514569895690302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3187075)) (node (node (lf 1155211) (lf 94562832302124) (lf 1155211) (lf 1155211)) (node (lf 16174669997) (lf 119855223881800) (lf 16174669997) (lf 16174669997)) (node (lf 69825364451407) (lf 87970862596116) (lf 69825364451407) (lf 69825364451407)) (lf 3227973)) (node (node (lf 10256632912558071889926) (lf 98964502691892) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362592289) (lf 1117019159881777254) (lf 4362592289) (lf 4362592289)) (node (lf 135805189808295) (lf 118760409858116) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 2214846487) (lf 918834384642572342) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 1130494776270176282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194345) (lf 136348770959418))) (node (node (node (lf 1597579) (lf 7822284261949826400280) (lf 1597579) (lf 1597579)) (node (lf 15637733541) (lf 105561572573248) (lf 15637733541) (lf 15637733541)) (node (lf 1108007568620961942) (lf 1103509465343000646) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3178765)) (node (node (lf 385035) (lf 8486367059599694495788) (lf 385035) (lf 385035)) (node (lf 3557187621) (lf 8456585288) (lf 3557187621) (lf 3557187621)) (node (lf 123710025179297) (lf 8560262109091584475156) (lf 123710025179297) (lf 123710025179297)) (lf 3457357)) (node (node (lf 48929945346057) (lf 98963160629300) (lf 48929945346057) (lf 48929945346057)) (node (lf 8338874188302428700867) (lf 16845438984) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738633) (lf 8560199081786545356862) (lf 66527500738633) (lf 66527500738633)) (lf 1026904286984699928)) (node (node (lf 12819095703) (lf 1026920779055136822) (lf 12819095703) (lf 12819095703)) (node (lf 121509793849485) (lf 1130512368859136032) (lf 121509793849485) (lf 121509793849485)) (lf 2023651) (lf 112159515033676))) (node (node (node (lf 9463472261) (lf 8486457120597125791768) (lf 9463472261) (lf 9463472261)) (node (lf 95669055742090) (lf 981890278997311552) (lf 95669055742090) (lf 95669055742090)) (node (lf 16711885013) (lf 7969669054559328321544) (lf 16711885013) (lf 16711885013)) (lf 3162391)) (node (node (lf 1812127763) (lf 8486484153190006341676) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161174) (lf 8855464092651374805076) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876069) (lf 91270202834976) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 720660063086346376) (lf 1026919678201331764) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1026937276964839618) (lf 1130507969470382092) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1630363545429098538) (lf 1116987274916986924)) (node (node (lf 12953329817) (lf 1080969471201902650) (lf 12953329817) (lf 12953329817)) (node (lf 16107962572) (lf 1130507971215212582) (lf 16107962572) (lf 16107962572)) (lf 8121147495) (lf 1117018061242564708))) (node (node (node (lf 1237127) (lf 7527082324569524437036) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 1116998269160849472) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956933029675162) (lf 8191246156226359771144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227941)) (node (node (lf 99516071190675) (lf 7527091336166825705524) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738356244535) (lf 1080983764853407834) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 130853024677926) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 981871590588432522) (lf 1008906378532044854) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57729259987013) (lf 1130488178931875862) (lf 57729259987013) (lf 57729259987013)) (lf 61030076833839) (lf 954863185889493046)) (node (node (lf 15235113123) (lf 112158642372666) (lf 15235113123) (lf 15235113123)) (node (lf 14698569923) (lf 16443228222) (lf 14698569923) (lf 14698569923)) (lf 1121531563521933528) (lf 6715425574329711493144)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83567716024344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 8456585274) (lf 30239724199971) (lf 30239724199971)) (node (lf 14967054487) (lf 1130534361105285182) (lf 14967054487) (lf 14967054487)) (lf 3260675)) (node (node (lf 1155085) (lf 1008900880973905964) (lf 1155085) (lf 1155085)) (node (lf 1974445) (lf 123153758814280) (lf 1974445) (lf 1974445)) (node (lf 12913288357382577569822) (lf 107762072190996) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227975)) (node (node (lf 10671562903) (lf 8043645206227906461748) (lf 10671562903) (lf 10671562903)) (node (lf 4765294659) (lf 1117024657439916144) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 118760544075846) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3416479)) (node (node (lf 4228112411) (lf 1026920777310076982) (lf 4228112411) (lf 4228112411)) (node (lf 112163810721930) (lf 1130511268944838682) (lf 112163810721930) (lf 112163810721930)) (lf 1974505) (lf 954868683447631936))) (node (node (node (lf 7158066364012550996100) (lf 9150449835259330035736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1908901) (lf 918839884214009920) (lf 1908901) (lf 1908901)) (node (lf 66526963769429) (lf 1130531063375659082) (lf 66526963769429) (lf 66526963769429)) (lf 3293453)) (node (node (lf 1302667) (lf 864785694911365164) (lf 1302667) (lf 1302667)) (node (lf 134152566751380) (lf 8265096220299510841420) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101272225) (lf 91269531746326) (lf 15101272225) (lf 15101272225)) (lf 3490133)) (node (node (lf 48930482233353) (lf 7822338320538517733428) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042054213) (lf 1130514566271811592) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835916005) (lf 8191327255104513048646) (lf 136904835916005) (lf 136904835916005)) (lf 83571944439832)) (node (node (lf 1318945) (lf 1080963973644107830) (lf 1318945) (lf 1318945)) (node (lf 13758931085) (lf 1130534359092019232) (lf 13758931085) (lf 13758931085)) (lf 2056403) (lf 1117009265149542484))) (node (node (node (lf 10000375941) (lf 954846692342661144) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 1008911876761583680) (lf 3020251173) (lf 3020251173)) (node (lf 16711884953) (lf 7969741112153366380552) (lf 16711884953) (lf 16711884953)) (lf 3293463)) (node (node (lf 10403094675) (lf 8855464070661142249516) (lf 10403094675) (lf 10403094675)) (node (lf 4228341803) (lf 8855473099850629562452) (lf 4228341803) (lf 4228341803)) (node (lf 1603338648727339044) (lf 122056528871456) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440993)) (node (node (lf 972865490711134344) (lf 1035926877456089140) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8412670172895966150788) (lf 1130525561656688652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175177901) (lf 918833289358835764)) (node (node (lf 1008911880453079192) (lf 116553870278714) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1966304) (lf 1130522264866586662) (lf 1966304) (lf 1966304)) (lf 7986798647) (lf 136348770959466))) (node (node (node (lf 40133852274697) (lf 8412526040109193527340) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433771) (lf 112158642372680) (lf 1433771) (lf 1433771)) (node (lf 14832853205) (lf 8781623031379431981064) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 12147957909) (lf 819754096684089396) (lf 12147957909) (lf 12147957909)) (node (lf 69823350956087) (lf 9150666047623862812768) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 108863060230186) (lf 61029808136231) (lf 61029808136231)) (lf 3375473)) (node (node (lf 14832328853) (lf 1080963973643714614) (lf 14832328853) (lf 14832328853)) (node (lf 57729259986953) (lf 16442900502) (lf 57729259986953) (lf 57729259986953)) (lf 132507192058031) (lf 9060286522)) (node (node (lf 11611185315) (lf 1080980466318344250) (lf 11611185315) (lf 11611185315)) (node (lf 48933972254741) (lf 16845946950) (lf 48933972254741) (lf 48933972254741)) (lf 136905574121688) (lf 7527082313574408159256)))) (node (node (node (node (lf 1335429) (lf 1026904284635545624) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 954868679756546112) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161600663) (lf 1130522266879852612) (lf 14161600663) (lf 14161600663)) (lf 3514795)) (node (node (lf 9887797121270128132100) (lf 1080958476085575724) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 1117018059967332424) (lf 3691421747) (lf 3691421747)) (node (lf 123160269373598) (lf 7305793440084505690132) (lf 123160269373598) (lf 123160269373598)) (lf 3408201)) (node (node (lf 12282224791) (lf 864790091615698996) (lf 12282224791) (lf 12282224791)) (node (lf 13624713411) (lf 1130485978969063432) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 118760812511306) (lf 62129454243941) (lf 62129454243941)) (lf 3441023)) (node (node (lf 6375858207) (lf 100064014434358) (lf 6375858207) (lf 6375858207)) (node (lf 42336231399437) (lf 1130531060154433562) (lf 42336231399437) (lf 42336231399437)) (lf 811059) (lf 105562445267008))) (node (node (node (lf 2483101701) (lf 83569997840408) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 8412670166292385923136) (lf 1400875) (lf 1400875)) (node (lf 66526426865689) (lf 1130531064717836382) (lf 66526426865689) (lf 66526426865689)) (lf 3244303)) (node (node (lf 1433759) (lf 1026915279751938092) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 9150611993433217990732) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 118757322850326) (lf 7181475939) (lf 7181475939)) (lf 3342681)) (node (node (lf 119307280507029) (lf 8412670159695316156468) (lf 119307280507029) (lf 119307280507029)) (node (lf 97926681115941660810297348) (lf 1130531058946473992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16712016103) (lf 864785695783780396)) (node (node (lf 10625756967207516225560) (lf 105557948629050) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8707854107422429315212) (lf 1130507971080994852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1728691) (lf 119855828156506))) (node (node (node (lf 13221666949) (lf 1035911485635477528) (lf 13221666949) (lf 13221666949)) (node (lf 11611185293) (lf 8855464081656258527296) (lf 11611185293) (lf 11611185293)) (node (lf 52232909840411) (lf 111059801817096) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 12013723795) (lf 9150620983040286703660) (lf 12013723795) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 1117009263874359380) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 125909316706469) (lf 93469628776486) (lf 125909316706469) (lf 125909316706469)) (lf 3391845)) (node (node (lf 50031738707987) (lf 1080962874132480052) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027628456416746422278) (lf 1130494775867523092) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1957999) (lf 1026919680415924276)) (node (node (lf 2886000675) (lf 126450682888250) (lf 2886000675) (lf 2886000675)) (node (lf 5704933395) (lf 16845717546) (lf 5704933395) (lf 5704933395)) (lf 2023655) (lf 774702702684110872))) (node (node (node (lf 9740205143286557491204) (lf 9150395803058917769260) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 116555346772040) (lf 11745452199) (lf 11745452199)) (node (lf 15101305037) (lf 91268860657676) (lf 15101305037) (lf 15101305037)) (lf 3359031)) (node (node (lf 14295408773) (lf 954862082686664756) (lf 14295408773) (lf 14295408773)) (node (lf 106115691372719) (lf 1035953267077333092) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108608643239) (lf 8560145027595900534826) (lf 128108608643239) (lf 128108608643239)) (lf 3482023)) (node (node (lf 14832279693) (lf 7822284278442500816950) (lf 14832279693) (lf 14832279693)) (node (lf 57730333745161) (lf 1103490770423824406) (lf 57730333745161) (lf 57730333745161)) (lf 131957436235950) (lf 119855827861562)) (node (node (lf 125906229436579) (lf 119853881704506) (lf 125906229436579) (lf 125906229436579)) (node (lf 1531270608053633044) (lf 16846094424) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007277) (lf 8412526029114077249560))))) (node (node (node (node (node (lf 286725) (lf 810731504266543128) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 1117018059967332410) (lf 15369281669) (lf 15369281669)) (node (lf 121510330671253) (lf 16846274670) (lf 121510330671253) (lf 121510330671253)) (lf 1720444884563640414)) (node (node (lf 221195) (lf 819749697295401004) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 119853881704520) (lf 16040583343) (lf 16040583343)) (node (lf 1826911) (lf 127552744914956) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 30238650343447) (lf 98963160514612) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565935485086) (lf 1117019159479009382) (lf 105565935485086) (lf 105565935485086)) (node (lf 127008828350631) (lf 118760007204926) (lf 127008828350631) (lf 127008828350631)) (lf 3408249)) (node (node (lf 120957017686156) (lf 8855301946572114755638) (lf 120957017686156) (lf 120957017686156)) (node (lf 58829979639883) (lf 1130534358420930582) (lf 58829979639883) (lf 58829979639883)) (lf 24696987752) (lf 9060565050))) (node (node (node (lf 1597575) (lf 83571339903000) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 105560230395968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999917878626533526) (lf 1130522267014070342) (lf 999917878626533526) (lf 999917878626533526)) (lf 3260681)) (node (node (lf 253969) (lf 7822284272944942678060) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 126452293746760) (lf 12282388643) (lf 12282388643)) (node (lf 193520556769312) (lf 8191246162823429537812) (lf 193520556769312) (lf 193520556769312)) (lf 3293515)) (node (node (lf 48929945346069) (lf 1008905279020531764) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235342531) (lf 1130494775062216712) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755017) (lf 130857453863016) (lf 66527500755017) (lf 66527500755017)) (lf 954846692946640920)) (node (node (lf 10671579287) (lf 9150593966940080570422) (lf 10671579287) (lf 10671579287)) (node (lf 15906480331) (lf 16845635616) (lf 15906480331) (lf 15906480331)) (lf 2007251) (lf 125353654517832))) (node (node (node (lf 2483200005) (lf 9150503878454858579992) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 954868682575216704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12691792317210304249880) (lf 7305577260705321746440) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195157)) (node (node (lf 1204243) (lf 94566456295468) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 8412724220483030745172) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007363) (lf 104463939911706) (lf 15504007363) (lf 15504007363)) (lf 3211615)) (node (node (lf 119307817394325) (lf 981883681927544884) (lf 119307817394325) (lf 119307817394325)) (node (lf 117111747289221) (lf 1130494775330652172) (lf 117111747289221) (lf 117111747289221)) (lf 1117024664621465828) (lf 1026915282369413164)) (node (node (lf 15100813471) (lf 1026926274868150330) (lf 15100813471) (lf 15100813471)) (node (lf 7449731143) (lf 1130496976098770982) (lf 7449731143) (lf 7449731143)) (lf 2007221) (lf 1117015861950873696))) (node (node (node (lf 319495) (lf 810742494819418156) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1080969471202246720) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 7969876220142187741192) (lf 122610245066907) (lf 122610245066907)) (lf 3211553)) (node (node (lf 10182836929063844724740) (lf 819754092120686644) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 532525) (lf 1035947768177016922) (lf 532525) (lf 532525)) (node (lf 9003056068993060733092) (lf 118758396592166) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457383)) (node (node (lf 10671579283) (lf 100060390441014) (lf 10671579283) (lf 10671579283)) (node (lf 15503777987) (lf 1103490770289606676) (lf 15503777987) (lf 15503777987)) (lf 69826572574823) (lf 100064886734902)) (node (node (lf 11476983971) (lf 954875276826345530) (lf 11476983971) (lf 11476983971)) (node (lf 1794259) (lf 1130522265135022122) (lf 1794259) (lf 1794259)) (lf 206716307161192) (lf 8264916047727113371672)))) (node (node (node (node (lf 286739) (lf 7822239225953552613400) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 1117019159478976570) (lf 125906229436549) (lf 125906229436549)) (node (lf 9003002017000365523092) (lf 1130522266477199422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195139)) (node (node (lf 1269899) (lf 918828887084318764) (lf 1269899) (lf 1269899)) (node (lf 1581231) (lf 1026943867054456904) (lf 1581231) (lf 1581231)) (node (lf 12913153249393756454942) (lf 7969714097152671875092) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342661)) (node (node (lf 10256632915856673923078) (lf 864790089333997620) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953575585) (lf 1117024657037197418) (lf 12953575585) (lf 12953575585)) (node (lf 9076870068535266394310) (lf 122058944790596) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506553)) (node (node (lf 4228128799) (lf 954863182198407222) (lf 4228128799) (lf 4228128799)) (node (lf 99740291233317385788735498) (lf 1130496975293464602) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1974511) (lf 9329164346))) (node (node (node (lf 1335443) (lf 8043645190834743672856) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 7822338327135587500096) (lf 1368201) (lf 1368201)) (node (lf 1108007568218308758) (lf 1130534361642156102) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3195149)) (node (node (lf 385031) (lf 864785693569187884) (lf 385031) (lf 385031)) (node (lf 3557072917) (lf 1117024657037197384) (lf 3557072917) (lf 3557072917)) (node (lf 15101321377) (lf 8560289130689348747284) (lf 15101321377) (lf 15101321377)) (lf 3490125)) (node (node (lf 18143619751945) (lf 1080962874132201524) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 1130507969201946632) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 8781695118660283990078) (lf 66528037642313) (lf 66528037642313)) (lf 1035911486239457304)) (node (node (lf 14966579351) (lf 1035927976967716918) (lf 14966579351) (lf 14966579351)) (node (lf 130305886871693) (lf 1130514567882424352) (lf 130305886871693) (lf 130305886871693)) (lf 2023635) (lf 1008922873824018516))) (node (node (node (lf 10000343173) (lf 954846691000483864) (lf 10000343173) (lf 10000343173)) (node (lf 94569476931722) (lf 8855419045659984740416) (lf 94569476931722) (lf 94569476931722)) (node (lf 14564368537) (lf 87970057289736) (lf 14564368537) (lf 14564368537)) (lf 3211543)) (node (node (lf 3422740499) (lf 9150593961442522431532) (lf 3422740499) (lf 3422740499)) (node (lf 1107986125593821334) (lf 9150611997831264501844) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 55531981545509) (lf 107762877497376) (lf 55531981545509) (lf 55531981545509)) (lf 3342687)) (node (node (lf 7969714099905612644488) (lf 8855464075059188760628) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 954875284410613892) (lf 1130511268005314572) (lf 954875284410613892) (lf 954875284410613892)) (lf 1630361895557480490) (lf 98965375107124)) (node (node (lf 15100813465) (lf 1116998268757737530) (lf 15100813465) (lf 15100813465)) (node (lf 1835212) (lf 1130511269750145062) (lf 1835212) (lf 1835212)) (lf 8121147447) (lf 1117019160485757030))) (node (node (node (lf 1368199) (lf 7822230229749414133804) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 112157300195400) (lf 4228243495) (lf 4228243495)) (node (lf 9224371956933029609626) (lf 7969903241739952013320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162407)) (node (node (lf 12147925139) (lf 8412535051706494795828) (lf 12147925139) (lf 12147925139)) (node (lf 35738356244527) (lf 119855224012890) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616135) (lf 8560262118987189125158) (lf 61029942616135) (lf 61029942616135)) (lf 3457387)) (node (node (lf 10805797013) (lf 1026920777309962294) (lf 10805797013) (lf 10805797013)) (node (lf 40136939708425) (lf 1130491477466808342) (lf 40136939708425) (lf 40136939708425)) (lf 69826438324303) (lf 1008906381418037302)) (node (node (lf 1351717) (lf 1008922871206674490) (lf 1351717) (lf 1351717)) (node (lf 14698569875) (lf 16845881406) (lf 14698569875) (lf 14698569875)) (lf 136905708437736) (lf 810731499703140376)))) (node (node (node (node (lf 1106053) (lf 918817891968040984) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 131949851967546) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16577667271) (lf 1103490773510832196) (lf 16577667271) (lf 16577667271)) (lf 3318163)) (node (node (lf 9887652990688889487364) (lf 1026915279751823404) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174817453) (lf 1035953265466703944) (lf 16174817453) (lf 16174817453)) (node (lf 15101321435) (lf 108861583835156) (lf 15101321435) (lf 15101321435)) (lf 3260743)) (node (node (lf 12282175639) (lf 8265006135112823734324) (lf 12282175639) (lf 12282175639)) (node (lf 5033730115) (lf 1103458883646619656) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 122059079008326) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359103)) (node (node (lf 6375596059) (lf 1035927976699035702) (lf 6375596059) (lf 6375596059)) (node (lf 119860459298954) (lf 1130512368456482842) (lf 119860459298954) (lf 119860459298954)) (lf 974947) (lf 1008911878976176192))) (node (node (node (lf 1089541) (lf 954846689523990552) (lf 1089541) (lf 1089541)) (node (lf 15637717129) (lf 8855355995265201438784) (lf 15637717129) (lf 15637717129)) (node (lf 53332287332377) (lf 1130534361910591562) (lf 53332287332377) (lf 53332287332377)) (lf 3326221)) (node (node (lf 1433739) (lf 954857684640268332) (lf 1433739) (lf 1433739)) (node (lf 1098977826827436180) (lf 9150539935839179931724) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1013431976714764448) (lf 104463671476246) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178841)) (node (node (lf 10330573015638421454868) (lf 8265060178308352278580) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55531042086981) (lf 1130522262853320712) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257893) (lf 8560289158177139441734) (lf 15638257893) (lf 15638257893)) (lf 810742500255236140)) (node (node (lf 53330676293657) (lf 100064014712886) (lf 53330676293657) (lf 53330676293657)) (node (lf 14832738445) (lf 1130496975964553252) (lf 14832738445) (lf 14832738445)) (lf 2056371) (lf 1035947770123173978))) (node (node (node (lf 11074117765) (lf 9150593950447406153752) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 9150593972437638709312) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709622493337) (lf 104462731952136) (lf 123709622493337) (lf 123709622493337)) (lf 3326231)) (node (node (lf 12013707411) (lf 9150611975841031946284) (lf 12013707411) (lf 12013707411)) (node (lf 4228341787) (lf 9150621005030519259220) (lf 4228341787) (lf 4228341787)) (node (lf 1603336999258325028) (lf 127554087092256) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490145)) (node (node (lf 972865490711117960) (lf 8855473082258443518004) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1026937276964839556) (lf 1130534357749841932) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15906676941) (lf 954862086377865268)) (node (node (lf 1335331) (lf 119852807815226) (lf 1335331) (lf 1335331)) (node (lf 1728595) (lf 1130525563401519142) (lf 1728595) (lf 1728595)) (lf 16712130791) (lf 1117024658312331376))) (node (node (node (lf 9739988966106397196292) (lf 8486313016404165951532) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433767) (lf 1008922871206674504) (lf 1433767) (lf 1433767)) (node (lf 14832853197) (lf 8560289124092278980616) (lf 14832853197) (lf 14832853197)) (lf 3195179)) (node (node (lf 14295441557) (lf 864790088797077556) (lf 14295441557) (lf 14295441557)) (node (lf 69823216705591) (lf 1117015861346893920) (lf 69823216705591) (lf 69823216705591)) (node (lf 65427854647335) (lf 118758665027626) (lf 65427854647335) (lf 65427854647335)) (lf 3408241)) (node (node (lf 10805747853) (lf 1116992771199549494) (lf 10805747853) (lf 10805747853)) (node (lf 57730333745221) (lf 16845553686) (lf 57730333745221) (lf 57730333745221)) (lf 16108085478) (lf 9328721978)) (node (node (lf 12148056227) (lf 1117009263874179130) (lf 12148056227) (lf 12148056227)) (node (lf 1531272257522516036) (lf 16443326538) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2056411) (lf 7822230218754297856024)))) (node (node (node (node (lf 1597573) (lf 1035911484024504344) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 981890277923422272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966907031) (lf 1130525565414785092) (lf 14966907031) (lf 14966907031)) (lf 3383707)) (node (node (lf 11610988677) (lf 1116987273641410604) (lf 11610988677) (lf 11610988677)) (node (lf 3959873587) (lf 125352782102600) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 7969876226739257507860) (lf 1843297) (lf 1843297)) (lf 3457353)) (node (node (lf 6715326495144419672198) (lf 8855301945472603127860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14161584323) (lf 1130488177992351752) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 127556905664586) (lf 66527500755045) (lf 66527500755045)) (lf 3506559)) (node (node (lf 10805829787) (lf 8265096208204882935862) (lf 10805829787) (lf 10805829787)) (node (lf 182524098199620) (lf 1130534358689366042) (lf 182524098199620) (lf 182524098199620)) (lf 1666396739890462770) (lf 1116998270033264704))) (node (node (node (lf 4630585349) (lf 1080947480969412632) (lf 4630585349) (lf 4630585349)) (node (lf 58827026571307) (lf 8486457142587358347328) (lf 58827026571307) (lf 58827026571307)) (node (lf 66526963769417) (lf 1130534363252768862) (lf 66526963769417) (lf 66526963769417)) (lf 3260687)) (node (node (lf 95668115947654) (lf 1035922479140896812) (lf 95668115947654) (lf 95668115947654)) (node (lf 11437512784544503578662) (lf 1026932873683042380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181492323) (lf 122055857782806) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 88520954929289) (lf 954862084163272756) (lf 88520954929289) (lf 88520954929289)) (node (lf 117111747289283) (lf 1130534357481406472) (lf 117111747289283) (lf 117111747289283)) (lf 136905372803301) (lf 94567328710700)) (node (node (lf 87046201075363972919787536) (lf 918839882200645690) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5302214727) (lf 1130511269615927332) (lf 5302214727) (lf 5302214727)) (lf 9224480056518695862450) (lf 119856096591962))) (node (node (node (lf 13221798021) (lf 1116976278525526040) (lf 13221798021) (lf 13221798021)) (node (lf 15906218149) (lf 1026926276613275712) (lf 15906218149) (lf 15906218149)) (node (lf 1558297154224275530) (lf 118756383326216) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244315)) (node (node (lf 14161240211) (lf 1080958476085968940) (lf 14161240211) (lf 14161240211)) (node (lf 532539) (lf 116556689129556) (lf 532539) (lf 532539)) (node (lf 130307766132933) (lf 104464745218086) (lf 130307766132933) (lf 130307766132933)) (lf 3424613)) (node (node (lf 10404224882845061103626) (lf 1116991671688314932) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 98531217785703672605851654) (lf 1130496974890811412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856929895) (lf 98965107064884)) (node (node (lf 11208532131) (lf 7114129466) (lf 11208532131) (lf 11208532131)) (node (lf 1745107) (lf 1130507971483648042) (lf 1745107) (lf 1745107)) (lf 16577781943) (lf 7084324427007554584600))) (node (node (node (lf 9740205143287027277830) (lf 810742499382820908) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226795) (lf 1080980466318344264) (lf 12819226795) (lf 12819226795)) (node (lf 1843421) (lf 7453232280287582666764) (lf 1843421) (lf 1843421)) (lf 3424567)) (node (node (lf 14295670933) (lf 981883680853540916) (lf 14295670933) (lf 14295670933)) (node (lf 106115691372703) (lf 1080989262411546724) (lf 106115691372703) (lf 106115691372703)) (node (lf 131407277777095) (lf 8781505956480817807402) (lf 131407277777095) (lf 131407277777095)) (lf 3359091)) (node (node (lf 87971266199692) (lf 8043645207327418089526) (lf 87971266199692) (lf 87971266199692)) (node (lf 12101532535098123534404) (lf 1130512368188047382) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 16040902830) (lf 119856096297018)) (node (node (lf 12148121765) (lf 119855223881786) (lf 12148121765) (lf 12148121765)) (node (lf 1531272257522401300) (lf 16846143582) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007261) (lf 8486313005409049673752))))) (node (node (node (node (node (lf 548869) (lf 819738698957897752) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 125352782102586) (lf 99517413499013) (lf 99517413499013)) (node (lf 9003002018649834406084) (lf 1130511271360757822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1720444884563640382)) (node (node (lf 352267) (lf 819749698637578284) (lf 352267) (lf 352267)) (node (lf 1433773) (lf 1080983764853276744) (lf 1433773) (lf 1433773)) (node (lf 53332690034767) (lf 82473304375316) (lf 53332690034767) (lf 53332690034767)) (lf 3178821)) (node (node (lf 84022336846697872777953286) (lf 1080962874132086836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015575691422) (lf 126452293779558) (lf 105015575691422) (lf 105015575691422)) (node (lf 135805726941383) (lf 130854635290686) (lf 135805726941383) (lf 135805726941383)) (lf 3424633)) (node (node (lf 1302559) (lf 9150449851752004452406) (lf 1302559) (lf 1302559)) (node (lf 58829979607107) (lf 1130491477735243802) (lf 58829979607107) (lf 58829979607107)) (lf 16175194349) (lf 9329000506))) (node (node (node (lf 1204363) (lf 864774696171208728) (lf 1204363) (lf 1204363)) (node (lf 1368229) (lf 1080969471201968192) (lf 1368229) (lf 1368229)) (node (lf 1108007568621060246) (lf 1103503967784779846) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3293449)) (node (node (lf 385041) (lf 8265006130714777223212) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 131948912394312) (lf 12282388627) (lf 12282388627)) (node (lf 15101321437) (lf 8560181044298291658772) (lf 15101321437) (lf 15101321437)) (lf 3342667)) (node (node (lf 18143619768329) (lf 1026919677798449204) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 1130496974085505032) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642341) (lf 8560172060188781084734) (lf 66528037642341) (lf 66528037642341)) (lf 981868290979348504)) (node (node (lf 12819095707) (lf 1008906380545622070) (lf 12819095707) (lf 12819095707)) (node (lf 13758980237) (lf 1130507970812559392) (lf 13758980237) (lf 13758980237)) (lf 2007219) (lf 131950724382792))) (node (node (node (lf 4630683653) (lf 8265096191712208519192) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 8265123235300205346880) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12691900403601361141784) (lf 7969660047360073564168) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227925)) (node (node (lf 1543675923) (lf 8265096202707324796972) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 9150593983432754987092) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15504007331) (lf 118757591285786) (lf 15504007331) (lf 15504007331)) (lf 3244383)) (node (node (lf 119307280490633) (lf 1008905279691817012) (lf 119307280490633) (lf 119307280490633)) (node (lf 125907840311429) (lf 1130496974353940492) (lf 125907840311429) (lf 125907840311429)) (lf 61030076604459) (lf 1035922481355735084)) (node (node (lf 123705863954585) (lf 1035933474257109050) (lf 123705863954585) (lf 123705863954585)) (node (lf 7449862223) (lf 16443031590) (lf 7449862223) (lf 7449862223)) (lf 2023543) (lf 123154363039840))) (node (node (node (lf 581639) (lf 7084360466799689891884) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 105561572851776) (lf 3154468903) (lf 3154468903)) (node (lf 122610245001371) (lf 8191237149027105013768) (lf 122610245001371) (lf 122610245001371)) (lf 3244321)) (node (node (lf 10182981044251920580612) (lf 7084369478396991160372) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 434221) (lf 8855473103149164445786) (lf 434221) (lf 434221)) (node (lf 9003074083391570215076) (lf 122056931524646) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309929)) (node (node (lf 14698143899) (lf 954863182198292534) (lf 14698143899) (lf 14698143899)) (node (lf 126457193447558) (lf 1130514567077117972) (lf 126457193447558) (lf 126457193447558)) (lf 69826572574767) (lf 100064618414134)) (node (node (lf 12013854883) (lf 112157300195386) (lf 12013854883) (lf 12013854883)) (node (lf 1728707) (lf 1130525563669954602) (lf 1728707) (lf 1728707)) (lf 206716307161176) (lf 8412490000317058220056)))) (node (node (node (node (lf 548883) (lf 819738703521300504) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 126452293746746) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9003002018649834291348) (lf 1130525565012131902) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227907)) (node (node (lf 1400971) (lf 954857684640153644) (lf 1400971) (lf 1400971)) (node (lf 1974447) (lf 1080987063388209224) (lf 1974447) (lf 1974447)) (node (lf 105785658228184424664121374) (lf 91269397528596) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162439)) (node (node (lf 10256632915856606773254) (lf 7527136372163099492404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953567392) (lf 131949851967594) (lf 12953567392) (lf 12953567392)) (node (lf 9076870068535266394278) (lf 127556503011396) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3187075)) (node (node (lf 6375612447) (lf 981884780365283382) (lf 6375612447) (lf 6375612447)) (node (lf 120410282221763) (lf 16845586458) (lf 120410282221763) (lf 120410282221763)) (lf 16175177961) (lf 105562176553024))) (node (node (node (lf 1597587) (lf 8412580072309605793816) (lf 1597587) (lf 1597587)) (node (lf 1908903) (lf 8043699256020504772672) (lf 1908903) (lf 1908903)) (node (lf 1777753) (lf 1130522267282505802) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 647199) (lf 8855301941074556616748) (lf 647199) (lf 647199)) (node (lf 1387137825643986964) (lf 131949851967560) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305049) (lf 87970996813846) (lf 15101305049) (lf 15101305049)) (lf 3391829)) (node (node (lf 48930482233365) (lf 1116991671688036404) (lf 48930482233365) (lf 48930482233365)) (node (lf 46734412161093) (lf 1103489669972656136) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 8191246189211708604484) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1116976279532273688)) (node (node (lf 14966841503) (lf 8855473083357955145782) (lf 14966841503) (lf 14966841503)) (node (lf 14832738501) (lf 1130522264463933472) (lf 14832738501) (lf 14832738501)) (lf 2023603) (lf 1035944471588290644))) (node (node (node (lf 11074084997) (lf 8855392002071987912728) (lf 11074084997) (lf 11074084997)) (node (lf 95668988559498) (lf 981890280339488832) (lf 95668988559498) (lf 95668988559498)) (node (lf 16711950553) (lf 7969714090555602108424) (lf 16711950553) (lf 16711950553)) (lf 3227927)) (node (node (lf 5570224147) (lf 8486529189186280128556) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974220062870) (lf 1026937271729553492) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 57731139018789) (lf 108862389141536) (lf 57731139018789) (lf 57731139018789)) (lf 3375457)) (node (node (lf 972865490711134356) (lf 9150611980239078457396) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026932878448541828) (lf 1130512367516958732) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175177957) (lf 864790093830291508)) (node (node (lf 15101075617) (lf 105561572507706) (lf 15101075617) (lf 15101075617)) (node (lf 1966284) (lf 1130512369261789222) (lf 1966284) (lf 1966284)) (lf 8523800679) (lf 126452897923174))) (node (node (node (lf 1630343) (lf 8043591158634331406380) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 1080976068271767624) (lf 7449468967) (lf 7449468967)) (node (lf 9224362949183415074970) (lf 8191327221019652587528) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227943)) (node (node (lf 14295408787) (lf 819754095341912116) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 1080983765792981082) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029942616103) (lf 8781623047872106397734) (lf 61029942616103) (lf 61029942616103)) (lf 3285391)) (node (node (lf 10805797005) (lf 1035927976698921014) (lf 10805797005) (lf 10805797005)) (node (lf 57730333745223) (lf 1130494776001740822) (lf 57730333745223) (lf 57730333745223)) (lf 110620845065368920025317422) (lf 100064014286859)) (node (node (lf 10773132750418740527108) (lf 1026937269984591930) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1744981) (lf 16443277380) (lf 1744981) (lf 1744981)) (lf 136905708437720) (lf 7084360455804573614104)))) (node (node (node (node (lf 1138821) (lf 954846689523875864) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 136347898544186) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564253847) (lf 1130514570298343492) (lf 14564253847) (lf 14564253847)) (lf 3449251)) (node (node (lf 9887797105876965343236) (lf 1035922479140782124) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1974465) (lf 125351439925320) (lf 1974465) (lf 1974465)) (node (lf 15101321375) (lf 118757188632596) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 10671546515) (lf 8412580087702768582708) (lf 10671546515) (lf 10671546515)) (node (lf 5033746499) (lf 1130480481410842632) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 127556637229126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 4228112407) (lf 1080963973643829302) (lf 4228112407) (lf 4228112407)) (node (lf 119860392116362) (lf 1130514567479771162) (lf 119860392116362) (lf 119860392116362)) (lf 974931) (lf 1026926277485690944))) (node (node (node (lf 872488965) (lf 1008889885857742872) (lf 872488965) (lf 872488965)) (node (lf 1908873) (lf 918839885556187200) (lf 1908873) (lf 1908873)) (node (lf 66526426865737) (lf 1130531064315183192) (lf 66526426865737) (lf 66526426865737)) (lf 3162383)) (node (node (lf 1302663) (lf 981879282807144492) (lf 1302663) (lf 1302663)) (node (lf 134152566636692) (lf 1008918473831350348) (lf 134152566636692) (lf 134152566636692)) (node (lf 1859683) (lf 107762206408726) (lf 1859683) (lf 1859683)) (lf 3227993)) (node (node (lf 88520954929301) (lf 918833288486420532) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926090784102505085681668) (lf 1103503963624030216) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 136905372803303) (lf 819749699509993516)) (node (node (lf 10625612834976808763408) (lf 1080963974583681078) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15906480269) (lf 16443015204) (lf 15906480269) (lf 15906480269)) (lf 1859795) (lf 1035947770391609434))) (node (node (node (lf 13221601413) (lf 9150611964845915668504) (lf 13221601413) (lf 13221601413)) (node (lf 11611234469) (lf 8486529200181396406336) (lf 11611234469) (lf 11611234469)) (node (lf 1117015867454554264) (lf 107761266884616) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3490073)) (node (node (lf 14161191059) (lf 1035922479409578028) (lf 14161191059) (lf 14161191059)) (node (lf 3959775259) (lf 1035944470984310868) (lf 3959775259) (lf 3959775259)) (node (lf 1603338648727093284) (lf 91270471270436) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3514795)) (node (node (lf 1269787) (lf 9150620987438333214772) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1130485979774369812) (lf 1630279) (lf 1630279)) (lf 15906676909) (lf 981883684142137396)) (node (node (lf 2617548835) (lf 123151745351738) (lf 2617548835) (lf 2617548835)) (node (lf 6107603027) (lf 1130531060959739942) (lf 6107603027) (lf 6107603027)) (lf 2040055) (lf 136348771008632))) (node (node (node (lf 79791760533807327459983364) (lf 810742498040643628) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1564847) (lf 1026937269984591944) (lf 1564847) (lf 1564847)) (node (lf 1810651) (lf 82472767504396) (lf 1810651) (lf 1810651)) (lf 3244331)) (node (node (lf 99516071190661) (lf 98960878813236) (lf 99516071190661) (lf 99516071190661)) (node (lf 96114251527134608856825886) (lf 8855473108646722584676) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 108203214782563847118798918) (lf 127554758180906) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441009)) (node (node (lf 14832378005) (lf 100064014319670) (lf 14832378005) (lf 14832378005)) (node (lf 48933166948361) (lf 1130507970141470742) (lf 48933166948361) (lf 48933166948361)) (lf 131957436235950) (lf 112159514787898)) (node (node (lf 15369281699) (lf 116556688949306) (lf 15369281699) (lf 15369281699)) (node (lf 1531272257522515988) (lf 16845979722) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2056429) (lf 8043591147639215128600)))) (node (node (node (node (lf 1138823) (lf 83569997725720) (lf 1138823) (lf 1138823)) (node (lf 15503515811) (lf 1008911876090298432) (lf 15503515811) (lf 15503515811)) (node (lf 16577716375) (lf 1103509465208782916) (lf 16577716375) (lf 16577716375)) (lf 3178761)) (node (node (lf 13758472325) (lf 94566456180780) (lf 13758472325) (lf 13758472325)) (node (lf 12282405043) (lf 126450951569480) (lf 12282405043) (lf 12282405043)) (node (lf 53332690018337) (lf 8191237155624174780436) (lf 53332690018337) (lf 53332690018337)) (lf 3162443)) (node (node (lf 1253401) (lf 9150449850652492824628) (lf 1253401) (lf 1253401)) (node (lf 15235326147) (lf 1103469878763061256) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 122060286967896) (lf 57731273498697) (lf 57731273498697)) (lf 83571943604235)) (node (node (lf 10805829783) (lf 9150539923744552026166) (lf 10805829783) (lf 10805829783)) (node (lf 182524098150412) (lf 1130494776672829472) (lf 182524098150412) (lf 182524098150412)) (lf 2023669) (lf 116557292929096))) (node (node (node (lf 1409392645) (lf 1116976278525247512) (lf 1409392645) (lf 1409392645)) (node (lf 58826892337187) (lf 954868681233039424) (lf 58826892337187) (lf 58826892337187)) (node (lf 53332287234073) (lf 1130534363923857512) (lf 53332287234073) (lf 53332287234073)) (lf 3293455)) (node (node (lf 1140957193) (lf 94565114118188) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 1035940071595622476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 127553416003606) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 119307817394327) (lf 8855392017465150701620) (lf 119307817394327) (lf 119307817394327)) (node (lf 125907840311491) (lf 1130485979237498892) (lf 125907840311491) (lf 125907840311491)) (lf 16175145189) (lf 954857688331354156)) (node (node (lf 10625756967207516176400) (lf 954868679756480570) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 6375989323) (lf 1130512369127571492) (lf 6375989323) (lf 6375989323)) (lf 2040053) (lf 1026943869403299936))) (node (node (node (lf 1105927) (lf 9150666008041444212760) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 1035933474525855808) (lf 15906218125) (lf 15906218125)) (node (lf 1558297154224275482) (lf 122054918258696) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293467)) (node (node (lf 7748434236364146507923) (lf 94566456573996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 483381) (lf 9150666041026793046100) (lf 483381) (lf 483381)) (node (lf 128108474179749) (lf 107763280150566) (lf 128108474179749) (lf 128108474179749)) (lf 3506533)) (node (node (lf 10404368998033136959498) (lf 98964503085108) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736542807803314182) (lf 16442884116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 69826572574827) (lf 98965375500340)) (node (node (lf 11476967587) (lf 131948912115770) (lf 11476967587) (lf 11476967587)) (node (lf 14698586323) (lf 1130511270018580522) (lf 14698586323) (lf 14698586323)) (lf 2023607) (lf 774702703623634968))) (node (node (node (lf 10268778629) (lf 819749694074175532) (lf 10268778629) (lf 10268778629)) (node (lf 16040452267) (lf 1117009263874179144) (lf 16040452267) (lf 16040452267)) (node (lf 14832804045) (lf 104463000387596) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 117110136283269) (lf 1008905279020417076) (lf 117110136283269) (lf 117110136283269)) (node (lf 864796144030826654) (lf 125352782151780) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805324288199) (lf 7969903260431649685546) (lf 135805324288199) (lf 135805324288199)) (lf 3391859)) (node (node (lf 120957017735316) (lf 8412580088802280210486) (lf 120957017735316) (lf 120957017735316)) (node (lf 12101532535098123517960) (lf 1130514567211335702) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1974385) (lf 123154631229498)) (node (node (lf 15369347237) (lf 1035953265466703930) (lf 15369347237) (lf 15369347237)) (node (lf 121510599237829) (lf 16443572328) (lf 121510599237829) (lf 121510599237829)) (lf 1941725) (lf 810731502924365848))))) (node (node (node (node (node (lf 155655) (lf 7084369463003828371480) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 126450951569466) (lf 125906229502117) (lf 125906229502117)) (node (lf 9003002018649834406036) (lf 1130512370872401982) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1720444884563509310)) (node (node (lf 614411) (lf 864785690750566444) (lf 614411) (lf 614411)) (node (lf 12953444525) (lf 1117012562409111624) (lf 12953444525) (lf 12953444525)) (node (lf 69825498701915) (lf 7969669061156398088212) (lf 69825498701915) (lf 69825498701915)) (lf 3195205)) (node (node (lf 10256524826167014998022) (lf 1116991671687921716) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581121) (lf 9150666050922397696102) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 108864805060676) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 2214846491) (lf 864791192469504054) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 1130493676758532122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194345) (lf 131950724382778))) (node (node (node (lf 1335435) (lf 7527136356769936703512) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 1116998268757803072) (lf 11208532105) (lf 11208532105)) (node (lf 1108004269683425430) (lf 1130525565549002822) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3326217)) (node (node (lf 647185) (lf 8412580083304722071596) (lf 647185) (lf 647185)) (node (lf 1482805) (lf 136347495776328) (lf 1482805) (lf 1482805)) (node (lf 15101321433) (lf 8191327227616722354196) (lf 15101321433) (lf 15101321433)) (lf 3391821)) (node (node (lf 48930482233367) (lf 1035926877187407924) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235375299) (lf 16442785800) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227529) (lf 8781532989073698357310) (lf 62129454227529) (lf 62129454227529)) (lf 1008889888475185176)) (node (node (lf 14966579355) (lf 8855464076158700388406) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 1130511269347491872) (lf 112713566560397) (lf 112713566560397)) (lf 2056439) (lf 136348502523976))) (node (node (node (lf 4630814725) (lf 8412670144302153367576) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 8412697187890150195264) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101272277) (lf 82472499068936) (lf 15101272277) (lf 15101272277)) (lf 3326229)) (node (node (lf 1812111379) (lf 9150539918246993887276) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161190) (lf 1008922873220038740) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1035953273856082082) (lf 7969903251635556663322) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277151)) (node (node (lf 119307817394313) (lf 9150593965840568942644) (lf 119307817394313) (lf 119307817394313)) (node (lf 125908377182341) (lf 16442818572) (lf 125908377182341) (lf 125908377182341)) (lf 1630363545429098570) (lf 1080958477897957420)) (node (node (lf 123708011454623) (lf 105560230330426) (lf 123708011454623) (lf 123708011454623)) (node (lf 16175079629) (lf 16845684774) (lf 16175079629) (lf 16175079629)) (lf 8523817079) (lf 1080989264223535204))) (node (node (node (lf 1122439) (lf 810742495758942252) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 1080969472141819968) (lf 4228243499) (lf 4228243499)) (node (lf 9224371956933029675210) (lf 7969885227341442498568) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277089)) (node (node (lf 10268876947) (lf 819754093060210740) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 1035947769519194202) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 127554489745446) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391851)) (node (node (lf 14698111123) (lf 981884780365168694) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964805) (lf 1130534358286712852) (lf 48933166964805) (lf 48933166964805)) (lf 69826438324327) (lf 100064886849590)) (node (node (lf 15235080355) (lf 1080976068271767610) (lf 15235080355) (lf 15235080355)) (node (lf 1728659) (lf 1130534359763107882) (lf 1728659) (lf 1728659)) (lf 206716307046488) (lf 9150359763266782461976)))) (node (node (node (node (lf 548899) (lf 864774695634288664) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 131948912394298) (lf 1368103) (lf 1368103)) (node (lf 14967054535) (lf 1130531062570352702) (lf 14967054535) (lf 14967054535)) (lf 3252619)) (node (node (lf 1663115) (lf 981879282807029804) (lf 1663115) (lf 1663115)) (node (lf 1581229) (lf 1117015860944044104) (lf 1581229) (lf 1581229)) (node (lf 12913288357932668928030) (lf 104463537258516) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211591)) (node (node (lf 10268893331) (lf 7822284277342989189172) (lf 10268893331) (lf 10268893331)) (node (lf 1597507) (lf 136347898544234) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 111063962566726) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3219847)) (node (node (lf 2080595991) (lf 1008906378532159542) (lf 2080595991) (lf 2080595991)) (node (lf 981896882577490058) (lf 1130507970409906202) (lf 981896882577490058) (lf 981896882577490058)) (lf 1974509) (lf 105562444988480))) (node (node (node (lf 1597603) (lf 864774698452910104) (lf 1597603) (lf 1597603)) (node (lf 1351817) (lf 8412634137495366893632) (lf 1351817) (lf 1351817)) (node (lf 53332287332425) (lf 1130525565817438282) (lf 53332287332425) (lf 53332287332425)) (lf 3260685)) (node (node (lf 81605370723245044590002182) (lf 9150449846254446313516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 134152566751396) (lf 136347898544200) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101304993) (lf 7969714098252183502870) (lf 15101304993) (lf 15101304993)) (lf 3473749)) (node (node (lf 48929945329673) (lf 98964502806580) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530505183301) (lf 1130512367248523272) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789404901) (lf 8191327254005001420868) (lf 132506789404901) (lf 132506789404901)) (lf 1116976279800709144)) (node (node (lf 8191210140627843104918) (lf 1035927978309894198) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15906480325) (lf 1130525562998865952) (lf 15906480325) (lf 15906480325)) (lf 2056419) (lf 1117009264881107028))) (node (node (node (lf 13221568645) (lf 9150539907251877609496) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 8412724209487914467392) (lf 1417261) (lf 1417261)) (node (lf 15101272217) (lf 91268592222216) (lf 15101272217) (lf 15101272217)) (lf 3277079)) (node (node (lf 10134659219) (lf 1026915280154820652) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1035944469642133588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603338648727339076) (lf 118757993938976) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3408225)) (node (node (lf 972861642219094152) (lf 1026919679543509044) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276495052932) (lf 1130514566540247052) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175177933) (lf 98965106786356)) (node (node (lf 123708011454617) (lf 112155286896698) (lf 123708011454617) (lf 123708011454617)) (node (lf 16107962572) (lf 1130514568285077542) (lf 16107962572) (lf 16107962572)) (lf 8523800631) (lf 126452293746699))) (node (node (node (lf 1122313) (lf 8264952087519248678956) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 1117004865827602504) (lf 7449600047) (lf 7449600047)) (node (lf 15101305051) (lf 8560262102494514708488) (lf 15101305051) (lf 15101305051)) (lf 3260711)) (node (node (lf 117110136283283) (lf 8855256909476329340980) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356211759) (lf 9150612004428334268512) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731273252903) (lf 104465013653546) (lf 57731273252903) (lf 57731273252903)) (lf 3309935)) (node (node (lf 10403094669) (lf 100062672142390) (lf 10403094669) (lf 10403094669)) (node (lf 48933166964745) (lf 1130496975025029142) (lf 48933166964745) (lf 48933166964745)) (lf 110621361578709332299202606) (lf 105562444922938)) (node (node (lf 10773348923200854310916) (lf 116555346772026) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933972369429) (lf 16443293766) (lf 48933972369429) (lf 48933972369429)) (lf 1121531563521933528) (lf 810731500642664472)))) (node (node (node (node (lf 1204357) (lf 981868287690752024) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 918839882200711232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14967005383) (lf 1103500669115629636) (lf 14967005383) (lf 14967005383)) (lf 3482023)) (node (node (lf 81000834017446539126980612) (lf 94565114003500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131954281660588) (lf 1080989262411497544) (lf 131954281660588) (lf 131954281660588)) (node (lf 14967070879) (lf 127553281785876) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 12282159251) (lf 8486367063997741006900) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 1130484879457419272) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 130855172161606) (lf 1908841) (lf 1908841)) (lf 3408255)) (node (node (lf 6375596055) (lf 1116992771199664182) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 1130525562596212762) (lf 1679437) (lf 1679437)) (lf 811091) (lf 1035933476472012864))) (node (node (node (lf 1409359877) (lf 1026904284635660312) (lf 1409359877) (lf 1409359877)) (node (lf 127554490237064) (lf 8265096213702441074752) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933972287513) (lf 1130534362850115672) (lf 48933972287513) (lf 48933972287513)) (lf 3211535)) (node (node (lf 1433735) (lf 1008900880974020652) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 9150593979034708475980) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 108861718052886) (lf 6913040483) (lf 6913040483)) (lf 3277145)) (node (node (lf 84122774184073) (lf 8265096207105371308084) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 1130525561388253192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175145191) (lf 94567328596012)) (node (node (lf 10625756950164884619280) (lf 1116992771602710582) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 130305886822541) (lf 16845668388) (lf 130305886822541) (lf 130305886822541)) (lf 1859763) (lf 119856096428122))) (node (node (node (lf 11074183301) (lf 1026904286380720152) (lf 11074183301) (lf 11074183301)) (node (lf 11611234445) (lf 1026926275271098432) (lf 11611234445) (lf 11611234445)) (node (lf 1794139) (lf 108860778528776) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 10403111059) (lf 8855473077860397006892) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1080980466318524500) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474425541) (lf 127554355527716) (lf 128108474425541) (lf 128108474425541)) (lf 3375461)) (node (node (lf 50031738740763) (lf 1035926878798266420) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630151028807) (lf 1130491477332590612) (lf 56630151028807) (lf 56630151028807)) (lf 15906480301) (lf 1008905281906409524)) (node (node (lf 2885984291) (lf 125351037042746) (lf 2885984291) (lf 2885984291)) (node (lf 5704933443) (lf 1130534359494672422) (lf 5704933443) (lf 5704933443)) (lf 16712130743) (lf 6641602569237720039448))) (node (node (node (lf 9740205138888510980100) (lf 8855247897879028072492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1958063) (lf 1035944469373550664) (lf 1958063) (lf 1958063)) (node (lf 15101305045) (lf 87970325725196) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 12147925125) (lf 918833285130829876) (lf 12147925125) (lf 12147925125)) (node (lf 96114251527134608588390430) (lf 9150621013826612281444) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 108203214782563847118798886) (lf 7231979454286396899370) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457393)) (node (node (lf 14832377997) (lf 864791188845625398) (lf 14832377997) (lf 14832377997)) (node (lf 57729259970569) (lf 1130511268676403222) (lf 57729259970569) (lf 57729259970569)) (lf 16108085422) (lf 116557561364538)) (node (node (lf 99517413499043) (lf 1035947767908483130) (lf 99517413499043) (lf 99517413499043)) (node (lf 12544182333624451366932) (lf 16443441240) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2056413) (lf 8264952076524132401176)))) (node (node (node (node (lf 1204359) (lf 1080947480969297944) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1026926274868215872) (lf 15503581351) (lf 15503581351)) (node (lf 16577519767) (lf 1130534361507938372) (lf 16577519767) (lf 16577519767)) (lf 3211529)) (node (node (lf 13758734477) (lf 864785691287486508) (lf 13758734477) (lf 13758734477)) (node (lf 12148170915) (lf 1080990361923141704) (lf 12148170915) (lf 12148170915)) (node (lf 193520556818520) (lf 8560172037099036901396) (lf 193520556818520) (lf 193520556818520)) (lf 3195211)) (node (node (lf 18143619768341) (lf 864790092957876276) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624729795) (lf 1130491476527284232) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 127557845188696) (lf 66528037642343) (lf 66528037642343)) (lf 83572212318232)) (node (node (lf 12819112095) (lf 981884781439172662) (lf 12819112095) (lf 12819112095)) (node (lf 13758980293) (lf 1130496975696117792) (lf 13758980293) (lf 13758980293)) (lf 2056437) (lf 116557561364552))) (node (node (node (lf 2483134469) (lf 83571340017688) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 8855392024062220468288) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769369) (lf 76974940848136) (lf 66526963769369) (lf 66526963769369)) (lf 3326223)) (node (node (lf 2214731789) (lf 1080958476085690412) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 1080976068272013388) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789635) (lf 8191246163922941165590) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 119307280507017) (lf 9150539922645040398388) (lf 119307280507017) (lf 119307280507017)) (node (lf 125908377182403) (lf 1130488178260787212) (lf 125908377182403) (lf 125908377182403)) (lf 16712016101) (lf 981879286095626284)) (node (node (lf 10805829785) (lf 981890277923356730) (lf 10805829785) (lf 10805829785)) (node (lf 7449731147) (lf 1130514568150859812) (lf 7449731147) (lf 7449731147)) (lf 2007269) (lf 1035951068658057312))) (node (node (node (lf 73735) (lf 1116976278928293912) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 8855473088855513284672) (lf 130303739076749) (lf 130303739076749)) (node (lf 1558295504352788506) (lf 127552476479496) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326235)) (node (node (lf 1220629) (lf 9150666019036560490540) (lf 1220629) (lf 1220629)) (node (lf 483373) (lf 1080980467258097748) (lf 483373) (lf 483373)) (node (lf 9003074085041039229124) (lf 108862791794726) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3359079)) (node (node (lf 10404369013426501148682) (lf 9150666023434607001652) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12027736546106405347334) (lf 1130507970007253012) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 62129856929871) (lf 1116991672963498036)) (node (node (lf 12013838499) (lf 136347495497786) (lf 12013838499) (lf 12013838499)) (node (lf 14295916739) (lf 1130512369530224682) (lf 14295916739) (lf 14295916739)) (lf 2039929) (lf 7822194189957278826520))) (node (node (node (lf 83572078723204) (lf 7084369473998944649260) (lf 83572078723204) (lf 83572078723204)) (node (lf 12819226791) (lf 116556688949320) (lf 12819226791) (lf 12819226791)) (node (lf 1810645) (lf 108861046964236) (lf 1810645) (lf 1810645)) (lf 3244351)) (node (node (lf 7822230218758660702340) (lf 1026919677798334516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105565935550638) (lf 9150666049822886068324) (lf 105565935550638) (lf 105565935550638)) (node (lf 128108608413863) (lf 107764890763326) (lf 128108608413863) (lf 128108608413863)) (lf 3252619)) (node (node (lf 120957017735308) (lf 8486367065097252634678) (lf 120957017735308) (lf 120957017735308)) (node (lf 1663051) (lf 1130522263792844822) (lf 1663051) (lf 1663051)) (lf 202317723713640) (lf 125353654517818)) (node (node (lf 12148056197) (lf 125351439925306) (lf 12148056197) (lf 12148056197)) (node (lf 121510599237781) (lf 16846225512) (lf 121510599237781) (lf 121510599237781)) (lf 137455329968348) (lf 8855247886883911794712))))))
set_option maxRecDepth 524288 in
private def p25822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60a5d6cbad16d604c458c4bad8252049c58f4b7f96fe2eb40928b329733162c2bb4b0d87aa10e46ce4afd9af2128252fc5c70bc51af638886bc8e0b1c1c38248dd9b5a2e32356c7110d59236e1838e5f1cb62842467c0631b5e084c7058b8a910719b410945759caa16cc2d3888304ea233c5c68dad1ca2069418182cb051e0a5411088db0aea392446a48cf910609d42cf85b30b5e169c2fa88dd05220a3c58682ff060606940d48a5f0595220e72b859f0b6616bc2d385f51cba2e3c4418291051e397c46782ed161a0b1c52fc225045a08845cc84e1160a146457e48cf9cae39745c78883051e397c14282910b66169c4678221058d233e2ba8a5f1735220e72e8b8f1cae167c2d985af0b4e17d446e82ed05e622ac441829511b60b1c112822d04422e6427088d50a32233a72fce5f05d20bcc5324e5f93660bb44c04e5d9b5a395c2d985a70592397414788dd1cbe220a72ec5b30b4e0b2472b8e5d1302299472fc2f317d539762d985a70592395c5f582ed05d226ca72bc5b30b4e284444b828f050a271c72e8b8d1b5a0b2472b4e5d860606945c64e558b66169c16f8a111caa09d45c68dad1ca2069418182cb052a08845078a070aea392272ac2df1caa2e3272dc2f112dd395650885b30b4e36b4164896f1cb639544e34e5b8f061e14186828b1cb3066c05d4e5792de39561788bea9ca730241df8c109c9b022c7264e5184ea393e0d283049c9b092c124802b0172367a6a2c51b1a8936b60d18dac9c9700d401b8b4902de2d7a724c56318051c4e38a87131b29190e321870f0c3d391e5c585451729356e6ad8b1a9c8b17cc6aa4e438af615dc29b85109c630f041de8e309c8303446e64e2f9c5e2da40c38b6a9c7f129c2134e3d824a01ca71dc5f317c235cc5ef4e398be60e4c5a68397006a025271bc121020938d633286218dfe1882719c5f3077e0f0c718cbcf1ae62f32307c0610c1d2d362f9808f1ae60e4c1d28b4c94bf297452f856314c9183e05786390c1e19340864e2f8312063c5c24e2d9ad21092715c5b30b4e067c16583049c532f3c2788c209c4f1c3c3154e259b7e2d0a711c5f317122e542788d731725388669b86d69c3f0b544fc4e1d8e1e19ca6f8cdf10cd9386e2fb817e9c33061c05780950cd718d438686288c2701a42fb861300fe04ec09b817c8c2717dc024804b030118261df83c31841001633586710c12184c30e86950009385e0d480690175385631c80ae800b001403b4e13815e0d6c31c8e118dfe1a42707c4990841383633886c90d29382e0e9824c9c13076410a4e0789e238126dfc0890be636fa702c31506c1380e015824c9c0312c42124141809605026ffc545062a11641c54dad811636b26fec4f106bd37ee6b98c269bf319340824df780e600040824df5811e02ea6f9cdf3015d299e37f864c94bf299c531856714bd37ce3268df18dfe18e2002c00506b537be2a28b7c9bdb020c0428b8a9bd71c343244dd780c2375a6f4c061007203040928de780e636ae0578dab0c392eee5dd8b2106d62ef26f2c4e906c1378e18382b705fd37166e2866a9bc31c3c32c4ddf8e1a1a326eec19f04ea0c2c1814ddb8cc206da6e9c0c900c2374a37bc5b30b4e01a403582cb0ded3766304861d00e5375e0648dd5815e374e31c8dd18c1e373e32681069b9b06946cf4dcb819e046a6e4c64f0dda19ba6e3c10500e619246e2c70d0c39370e3318dc18e1e190a6d9c08d1b6536fe1d283929b7b023c1ca4dbb8ca2076410986130ce136e66b9842a9b6f1c5c373c7110dcd36d633880af0c2618f26d6c5f31b5936ce13d82489b63022c6d64daf83b2084a6d6c0d702d136ae38686349b5317cc1e083bd1b4f30ac6b98c328def02d405b83048c2f185c37b46158e0a185437a857e9b4b171c3028d390bc1368e243849e9b4308041574d9f8be635f604581689a7b355c21343018b8e34f217fc30101720bfa2f6c43b0a5635f20f3c5c1089217b20f2c1e503ce16ea6cec3f50c331ac42f286190e15366e6c3861b8c361c4a6ccc1130595365e2e485230bc136562e386068cef1c4433b4d938b86364a30dc61b0e0217926c9c29d0561364645382db1125363e2eb8d7e9b1b16f42a085ea8d9b1c4c30d86cd093d17a62de85e89b17171c2f24d8983be00c26c3c5cf0c0d19e638a86789b0b127c35687110d9d360e2e083db089611fc07984069b0310b424f4d7f8b7a17b232ac6190ca91aee38a86ba8bd314d42f446f18c0615fc38987150de135f62f08d7b893e35e638287070da135de00b802d069535d618f838e9ae7023c18f8394855f170c1574d7180da17641b2414180ce050403f4d6f8d260786376864e83bf077c0f085ba884717642118d6d80da0d926b5c5d30bdd35a6033814700fd359e0a184549acb155c2ff45f18b7a17c26b1c4ab07a10e3e047838e9ac3169c2124429885216ac2114d5f895e17fa6aec4a50bfd356e5988459166d35662e1820109cd353e04783191a9d355e036831706c935560d084ab0931354e03383649aa3019c03f4d4f873e0e3a6a6c5cb087e17926a5c5571a9316c42d18d47890217fa6a2c5e309a2350e38186d98e221b626a0c5b90b5608841654d3f8b8e144428a85170ab234f62f18d3b8c0a34e63808d378e2a1c4a69ac5cb0bc915861ef83e10061157e2af8561015d) (q (ReplayFast.packedGroup 6 0xc1c054807b178d2d6630e870d0c92041a03dc009056e0bfc15c8b8f01920494060818500be01ec0db8b3d9ba2199203dc5f7036200240bf82b705fe0ae45c780c9020206bc092818500be126c08386490e1a187403d8b591816103c603836b16792d6624d8375167b0f2c1d88c0480f70494060805f00f51a360ad82eb9ba2196a11dc03900e5085e01a809283b72f9c12a8bc0815302a42fb81b1001205fc02f8125030a076c73086490e1a187432786ed0cde049406081850172017c2af807304ca09b400182171cde13a42bd8be683b704940608009030a02e42af82651cde2e2a054c5f7036200240bf8125018204040c2805f1712020c0648e610c9e193437686ff0c76196c0ad815d015236fc5e740a9810606142d985a708b22f4c0d682cf1792236c1758383015d002605c80b10be6069c0cd80090152076c11d8e6b17a62e745ac8bbf17863934126824f005e0e545e78087167a39bc3768b430c5e024a11dc1a71b5a02e47348da917761a3411d4bbb8be6169c2d88085010e36e45f0423b9cd2076c054819b034e06946d6818500be08ec5ed8b9f018204946e380af0c722eec37f80011bf1371e73480b90b4e16c41378dc917cd2eee054819b1cd22e7c09280c11b8d08ee054819b047604945d1423b9776076c05481a5030a017c11d80011c9604141338df2977702f45dd4dd980be379a11dc1a7034a36b40c280b900be169c2d8823b1776371c057826704d230446e4c57b0a0e10aa6e3c05f1bb12eee0aa8575033602e40608b411b7e2eec5d5423b82aa15d40c2805f017a371c11d8de69b8f02f40ed80a9030a017c049862d0dfe19340854da9834e2fea0edc1a703b62fea5abc0b907760efc6138c3b0c57141c2bd42ef8a8a30ba0edc0a90012066c0d28185017202c402f85f303b639ac5e48b9d024a2d5c5ac8bbf17863934126824f005e0e545e7808705de1c3c31580931cde2d0a177c6370cc602bc17781b4977f00245ac8b570152066c5ce8125034a2f24735818500be02141338de696b300d401b8b4302de2d625dcc05f00760ddc03a4b578be638c20edc0b903b61a361e28b991b51076e054819b034a017c0ed868d0e1a18745dc803916ae2efc5d24b57977200e40ed868d0e1a187473480a90336017c5ab8b9f177f030471e4bbd84de2f9a5abc1db0d221bfc31c819b030a02145ab4bbb8a8a39fa5dcc1db0d221bfc31c8e69033606940c28bd9044a02145dc8b5780be099c5d180c1015d076e15b80b9016a02c402f85f316ae371c5dd81db04462fd411484e91ae60e545ff8bf1061e0dc41ad4bbb8162017c03785f3177e35cc1ca8bbd061e0c645dd83589b8f017c0d282b716ae37247348dc717b1372605c80b5016217cc6048d73072a301c017830f1bca088a6e3c0850152066c0c282671bd22e8a5abce6902aa15d45ab8b5f8a8a2f625abc2b700be2d5c5af84e91c0a300c2838bf096bf02e405a82230af6076c5e04b57810e39a4054819b034a061405c8b5f0af6021c734805f09d238142838c0717522d5c5ef4b5f98222ec45f38b5784ce37a24dac36b06b502a66d68b728013066c0d381a51b5a061405c805f015200245b58b75170203041358b5f1cf202bc31c86ff0cda02e40588daf0426382c5b74625817202c46d782131c162e7a2afc05f0c4a1b2433882130016000c6e340098152066c0d38185017202c402f8e7d04d6157c0048baf024a189436486711b5e084c7058be48c4b017c31286511bed157e73e826b0152066c0c280b900be030405e8b4102de39bc5ab8b9f024203146d78dc90209002673e826b0152061405c805f0abe1bb431d866f0426086400484e9015e15ec442c3c51b51157e73e826b015236b40d285b30b4e083c16781550aea066c0c280b900be2cf4740876d110a0a442bb89b51762156c2af8df1043122164ba8e4d110a08fc5cf4e81833602e43008e7f97322ec273ec0a9034a066c0c2805f1c962e94060812500e618743868649021539ee2f989a105da259a5aacbab1ae62ea259ec64f030a017c092810a815302a46d681a717022d7c0d28b7504d6066c5b580c102aa15d40c280b90162017c2f98e79015e18d4386862916aa2cf401a809501260e5c12783931c9a2df45b7854517322e0a6eccdd90c692d566d681a717022d7c0d28b7504d6066c5b580c1030a017c05c8e79015e18d4386861d02de2d5401b812b00e539e6042808116de39bc59e4b5f8be60ef41e08b7d1ae62dea054c19b034a02e402f82b91c962e94060812500e6187430f870d0e1e18d4324862b16be02a41328bdb1c9a39bc127809316912d7e0d2819b174a04940c2805f1cf22d7c06281069cf306940cd8ba50182069c60681850162017c0b78b49010202bc1de83c11c72302273bc0c9031e021416b82b902b63984533865a9ceb236c4e34e739ce62e6a12ac1dd04a939ce16b8be68d131bfc3444e7184e22f0a34bc6830d2d39be0448257049119ae33580ae9cdb18dc0574e6b818202f45ce816d168539a604681e284ab023412a824a96ff2eb45bf4e6785ae056a732c05f017a024c03a8e638c4218b2730c0c90209397e13a83029cbb0b8472dc2db1205395e138824c9cab0b74724c2e1138d19f6388867c8c63017c0608189036a0414533866484f31b2431841e383c609e41264d798092) (ReplayFast.packedGroup 6 0x2eee09281b51bc639825bbcdf1016217cc5c0845916fa0e545dd831916ed37c61848b59101a002403d8e691bda061402f8101035225ec5ed8c1104d202bc31b870f0d3e37a46ff8c089bd3002403d8e691bda2d640c2805f061220346088bdb04d202bc05885f3072a2eec18c8c049bcb2d2c5b94dd38c0212426e8c19d1b9306845e04dc7901a002405885f3177a0e545dd8319172136ce200813908a92d2e02f8125020d0c26004807b1cd237b45ac818500be20345d380af0c761bb436386390dfe193431a870d0cc217cc5a58bbd1b660c245f34db3901a2d2c5de82d700f636cc6dcc3711b6b08b45ff4db3801201ec7348ded16b2061402f880d174e02bc31b870f0cb218d4386861d00ee00040ad4da98192056a5dec07b1cd200245dbc5751c8e2e6a4b4c54507150c265f08309173e2cf44b48be4967b002403d8e691716061402f81ab16de04947308b3d05d206d2184c18503420c245f24ba784ce2ef25a5cb59101a002403d8e691bda0614058805f0be60e4c1cf8dbf072e2d2c5f38bdd04de2eec0574b4b96b2002403d8e691bda061402f8267015e2edc5dd8b91169600d45e58e19033a2e9a5e5c48317830d545dfc5a70b6210aa5ddc6350e1a187402f8bba976f002403d8e691bda2d640c2805f04ce02bc31a870d0c3a2edc0d08c1b177700ec1b58076976f002470d4b59901a0f0c60149b5824a2cf2402c545048a002c0ad438584ce0b5c006800f02c20e1412243c5877e17cc40283c5078606844da4b559ae630ba318c1250c6118263048c2b077630ca4bdcc0d03562dd233fc635015d085e6df8c0880f7203403d81a9042e1896312826d04de2f22312cbd704d6304210bc217180508666df8b52842f19fc03d81a9043200242f9821717a630345cb862517ca0b5c4bd83bf078626d66fd8c2e92f718945f281d900122e5c04181850162017c2f980af0c6e18e438786ff0ce61a441228545185e35cc1ca8c27061e0c6427889b5183518960048b970106061405c80b50162017c2f9824d005e074c1ca8c2f077e122427484f106ca309a10bc3c50cfe00240c280b100be17cc10b8575171218946f68b8b1c8e02bc2a28d73072a18e47118b93061e0c6437f8b910d2226d2312c009030a02e405a80b100be0934737802f03a62cfc040848909d213c41b28b928613180422c8490842f0f1433f818500be020c05786390dfe1a4418486250c761bb436386350e1a18a403d81a9017202c45aa860112f611645f082491cde093c10b8b4e96ab020c05c80b117b60924737824f042e2d224bdc185092125a63008459119f0b4c4fd4625817202c402f85f306fe0e54017830f063209345ee8bc3090a38ea184c3c50cfe061402f8083015e18ec37686810c721bfc33686350e1a18a403d819d035202c42f9830907260e541cb83191b7e233c3128e38919f020c5e58b4300760252312c05f09e23822242c4f113690c260c285f30c4a0c242428c088613180416b830905e918962f986251749220e2a289f88cff01ec0ce81a90432002405c85f3018202f45c28ba5175e2ec45a08e6f1b7e2e7c312cbab05ae151422c89f8891336d410a407b80f62dca242c45905ef151470f421980f606ac5b9407b8b66169c080807b178e086424282e7059e0ae417b80c904d60b9c0808009030a017c33f81af17f612240ea8624900b17cc1df83c316a919fe15c880505ef09ac0048185017202c43b688cf0cda1bfc33f82f70c022e6c406c0b91731122624482d717b209545db44898be612244b34485890a2faa37ec54517b5121605c810100f638ac5d1421980f6040400480b9043212145c78e2b170919760d081ad1749121610c8307090a2faa328c7110dfa166a312c279042512165e3807b020202e471582ff056e1894132826d173e2ec46d982910aed09e633886c90ca2043210ccbc700f6040400485b30b4e0b9c16788db090a1db440282b904d6061405c805f04f225d432e86c90ce2086427485670af630ea32ec0c9010619740ad4279810609ac05c80b100be0b5c5f2824d049239bc0e9824f16a2084c05e8035012609e43384805857209ac0d086258192061402f810d0c9e1bb433786248edb2e5c0d08b84890b236c15c8e7b04d60b9c08080090b4e16c424181af090a1db417684871c0225a23b6c76d09060404004818500be17cc2d385b1084a10ac6b98b95077a2014057860f0c72002c37f8882900b17cc6b98009017202f459f8e6f0962391c1e8858b1735121617381010012120c0d78e7b030a020c064848905da06fc0e1880d134a12143078071133112260648083030a25d424484870c1e25a40e2880500e2258a2afc5f31cf60ba417889fa815317cc4bd8a4d05e626fa03dc07b01522f1c0d68125018200240c2805f171a2fec064855f176e2d6411d455f80122e34041812501820614058805f04aa2f640da8dd304ca199c05786ed077a0f043178e3917e908ee02f823a815301ec09280090152157c5df8b8e8abf06140548bbb024a0304135855e977f032431840a980f602a45ddcbc917762d0c0048b89024a061405c805f167a0b5c7378bc2977700245c4808300f604940608185017202c402f81b5167a199c16b86ed178618bc124824f042d2cf606480830d1902a600481250182061402f82b9171e032459e81b480f7))) (q (q (ReplayFast.packedGroup 6 0x85a242c2eb091a12442cf8219011e17cc1ca8319061e098c44281930106017c05786390dfe1a4413a82eb1806017c5ac8bc9090a301210cc08f0be60e5418c830f04c6169c6b985af0a2a22140c9808300be0b5c31580af017a2d3410c8601141a13c4712462b8b4e16bc28a862b0c022834508855b051a284a315c6390dfe1a44442805f1856307c1b583588b3f12340acc5f3011e00240ac449197b209c45ec848d0be6023c248456f849a008405d4491849a00bc1ca448d88b22fd2244cc330b5e169c28a8e29141909f62f9827c85d709dc5cc427d811e05661ca8023017501ee046827d017501c62bd84e90911002605c800902b202f40388b3f1b7e2e645de407182b202f405c85f305d6067c0d0856f169a167c5cc849100e230346178c3b05ae220a038c4910b3e056405e856f169a0bac0cf85f30c5627e44fd80710c022f02038c62b030a002403d8e691bda167c175819d033e124405c81591732123432d86ff0c9a2e0c064805f0be6041c03889d28c570bac0d0819d0b4e16c421282eb033e02e40ac856f1732124416b8c11017a2d3460485451692167c2f984b115060f2c1e883b10b2230141bb8c0e892302e403d8159173239a45f382eb033e2f6c0d08be50c0206745b780c90b3e029c0c2805f0be612443628a890dfe01c46e7459f85d606840ce85a70b6210942b782eb034202e403d8159017a2e640d7819f16b22d342cf8c2f0c022d3c734865d05ae12c44f083cb07a20ec42c88c1506ee30c22cfc56f05d6068405c807b173206bc734865d033e2d6416b819d0b6211642a28d6102b2068405e8b510962276c1e583d10762164460d8377187115be6e882ea861336fc5a84217981a2d2422c821685d705640608ba282b301ec00480b90be60c240ac8b931ae618ac5de41598612002403d8e691bda061405c805f02b20bac0ce819f034209145ab80af0c6e1c3c32c815d0c7e37da246cb83182203240b0c2d702c10bae0ac8309001201ec7348ded030a02e402f85f3091a06b40d58245101a0bac6b9859f0c7e19643878637015e1a0472982d713f627e42b7856b176118fe0ae815f01920b5c5ba459f817201ec18481ad048a00247348ded030a017c17a859f015d123603d8e69091a2034601826917b11236406807b06122d5c0ac80091cd237b40c2805f015e12340d48c03001201ec7348ded030a017c05786370e1e1a7c0ac85f30c7e25ec6b989b5001a03244b48b7c936b2e8c004807b1cd237b40c2805f015e18e437f864d1bc925ee1848bf08c7f01ec7348bd8891b18dc387869f0cb237b40c285f302be0574006848d05ae301c6088d7312d23022246c63b0dda1b1c31b870f0d3e2f6c71d8be517ce0e1c3008397091a126c1e542ef8c020bba31ec63f015d0566184800900f639a46f681850172017c2f98159033a067c0d08b59048a19745ab82d7015e18dc387865917e235cc6d483c5970211645be41af987611645bb4159861201ec0c280b90be606bc0d681ab048a056431e82eb1ae618ac72982d70d0215bc1e2468197060efc5be456f80be26d2175c1ab035a0c24004807b1cd237b40c2805f17522dec2b780c9024a0baa31ece6917be18ac17a4245848a099c1348c070c563042122ce6917b62f7c3158ba682b306bc0d581ad0612002403d8e691bda061405c805f0be602bc31b870f0cb219cc2b78d730c56167c0ac815b001603241228def170505660d7859f0c721bfc32681ad090606140ac82d712f62e922cfc6390dfe193431a870d0cc206b403d8e6917b62cf45cf456f96f62f7c60380c91ccd0f161e28bb085eb38ec1df8be684832e9c6f941af8612002403d8e691bda061402f865d16ae09040d7880d180609a405786350c721c3437f86610c9a0bd45c08bbb175d0bd603d8e69061219740048241101a300c1348b571bda06142f984590ade35cc5d582f516f915be184800900f639a46f6818517522dec17ac1251bad090603d830916ae39a432e80091bda061402f85f303522d6416b8267015e18dc38786590ce620340ad800100160904122824f05ea309c61d8d7305dd0bd6004807b1cd237b40c2805f015e18f436486ef0c761bb434086350e1a187418480b90b3e16bc2fa845916ee180417a8307052e08941168db50afa01dc270856f0a3a28125abc0b90be62e644428c2716ae2d525bbc5f31b4d2d662f98c07181a35cc22c8c088cbb38ec22c8be48613002403d8e691bda061402f880d16b20c245cd8b8b1b8e09a405743098612203403d8e690be637246f1865d13f22ddc0d68bdb182237a45e0c54518112dde6f88bc08cbb37246f18df10612061402f8b77035a19744da8b7496ef37246f88b59101a002403d8e691bda061402f8c0316ee02bc1348bdd1bef03245b74b7796ee37266f88dc89bc737c41848b59101a002403d8e691bda061402f8de31bf202bc6fb8bc09bf337c4004807b1cd237b40c286370e1e19640ae80c916e5378e6f8830916b22034004807b1cd237b40c2805f02b2378c0578bdd1bef06b46f9cbdb04d230425eec07b1cd20614058805f0be6300c1348b9f16de2f9422c8b4b17c2193c1ca86ed061e0c64349835906d62f726f1c309030a18e437f864d16ee120c0d6865d12f72d2c4bd4b778c721bfc32686350e1a19846f88009030a017c0d78ba316ee) (ReplayFast.packedGroup 6 0x17c0af82eb0c4a02bc31c86ff0d22193410b86310cda057c0c8808300be002403882eb0c4a02bc31c86ff0d22193410b86310c6a1c3433085f30932126c03785b30b4e0c246aa84a7136a106c1678b6b16fe157c0dd49b59752308c3dcc131036d085e2f980090932017c59e84a7136a085a177c2930491057e03880090be60bac0af8bd317ae18044fd87b90f7602ec16b8e7082bf0644041805f05d61894057863b0dda1b1c03885f302be35cc5a68bab05ae27e417789fa975701b4004880d032201c46e9415f80e200242f985af0b4e1454467815f09e21ecc4fb8ae705ae2d3e300880d901a2f920afc6370e1e19640c880710106057a5a6c1910106017c05786370e1e1964038815f83b60b5c0af4b438d1e2d06387869e8727023c1c948cf8be6309c615860113f61ee416b880d17bd18fe30088ce86bf2f0c2428b42842f0d541ac835f061e0c545ac8e291865078e5a4848517b501c6004821700e2078c06080bd0c7e2d0413a80891699078e0f18217001205542fb8e45169e28325d3c6610375078e0f18217001205542fb8e4504ea1bdc5d2c0bb169f02240bf41e3974a15640f180710be6301c5a78d731ca52e961758c0296ef19243868dda969f18940f1821700e2020c02f8c070836103c5ba8c0b0192063c0948dd48c7f17cc6aa8ba483c70d542f9821700121264038808300be169c2d881e3043209cc722863f180618245a88269173a02bc5bb8b4f18112e760aa81871c5e2e94160830496ef0c5402f86390dfe1a446dc835896a339a42f984990b4e16c45ed8b4f894e0c14160842683c70d5403882170106002402f868d18060f0c5a886310d221bfc31c80af030e078c7228bab174a09d413e41e386aa1a3460183c3010600245a8805f042e18c434886ff0c7202bc0ab818702aa17dc2f9837f169e078c509463187860d542f980090932017c318830f062a2d647148a8306bd2d662f98dbc96a3098c134826d0c4a2f0c0468b4d8dee02ea318c3c30be6002424c805f06b20d841b784f10c6101c610b80090be616cc2d382e700e2030405e8a1305ae2d040448b51141a2d346aa8bab17522e74036841b0ce60b3c5b58bb116af0ae45a9c54512dd2d4610b8071018202f45a0808914260b5c0048a0d1b7e2d3a506c06b14192d062f98d5516812d3e1aa85f30b5e169c34685151aaa2eac5d88b9d0a8a1232509c5f31aaa2e7c2428b40900b2f9c2428b528d1b16bc2d38a1283c7024411d407183c601c21c2c36f06d630621c1c15502fd078e04785f3042e0e4c0aa85f7074a08ea038c1e305ae064410b808300be01c41c283831842106c2078b7d185a0324094868c8f07193437f865b02b50e0e10b81e300e20e1400482d7077e0e0c3c18785100a283613980ba900b1e143c1800905ce16cc2d386730c1228345eb841b05720b3c4b7467384ee02ea1c2c35505d61822038c1e304ce064410b808300be02bc31b86390e1e1bfc32c86730c9a0e1403888051842106c5be80c9081e041c0948c2c80e30e140f182670106064402f80af0c721bfc3268217167a18fc0384b3d80be30ac506840f0192041c0948c3680e3085c0f182670106064402f80af0c721bfc32682d70cda07641848a0d04ee01c2506cc2b08362e0a184c19101060c22038c2e7001216cc2d38071185601b420d80bb059e2e0c15c876280e3017c038438583c6099c041819100be02bc31c86ff0d2218dc38786730cb20b5c10b80090be60e144028499150628341ac4a8386de129c6164a0d8cb2020c006815a900b0b5c1338191010620121c2ca0d04e60e145cc8c32870b078c13380830322017c05786390dfe1a4431b870f0ce6196410b838512f528361aa85af0b4e28346198a1384ee390a506c1e304ce020c0c8805f015e18e437f86910c6e1c3c3398659042e00242f9838512f6126413b8359094e26d61b78c3692f7002402f85f309320d641b0836f09d215ec2538c3683c7085c0f185f302aa17dc17acdbf047735540bf41e380120bac0f1823b0786182417a88db80da20360468271017508ee0f1826f0322085c041805f015e18e437f86910c9a08ec7348be10b3e18ae5ef841b16de0324207810702522f8a2cfce69062a002402f85f309320d641b7859e8477078c10b862b047519b602f8bcd08362db4064840f020e04a45e8436589d20d92318c4a717a118ae04680090adf09c42b7423b84de020c0c8805f015e18e437f869117c22f0c11d8bdf083618aa11dc05f1c0d078e10b82eb05ce17cc2d985a717ce30cc04681e317ae08ec304838308360b3c5c18d5511b6032415c8631176108ee5f3808d03c62f5c17386250322020c02f80af0c721bfc348823b1856106c1848b82847700242f9831504760dbc61b84a7093108ee02f835883b718e437f866d0c6a1c3430e8be7011a078c5eb82e70c4a002402f81db04e2075411d824d04260474010802b056e0ae408d8b828c7f0a045cc462b86122dba2cfc4a717c50c2606482b90c1d0566184808303220562184c0bd061105662f98d730b3e30ec61383c304d2017c05786390dfe1a440ac8c3b184e0f0c02f8dfd17a5167e2f98d73184e0dac6a78c1a892313ac503448d89e2281a242c2711cdd085e5fd848d02b2085a10cc27304f905661398158842f124424682eb0b3e086424280bd04ea)) (q (ReplayFast.packedGroup 6 0xb5c1c2415782ae06ee046856e82b319ac04b41578b5e169c0dd8159176e06440c782f518122f245ed8c0316ea106c2a28515180e08642788157140d056610d8b8f032a05640f18b68843706440c782f516ea078e20d868c837737b40f182eb176e0d945f585b30b4e0b3c0dd82d7078a2f3c5be8c3300c6076406482b912ea25bc2b3827904350f162d985a7059e12345e382b916e505861e2859f02c2300a1e2c459078a0ae45e9448d85ae1d844b7830901921e0c086439585722dec5c1830909190e160048b2316322d5c59d436585d62edc0f181bb00122c945ed8bc316de018c06482b9021a193c376866f045e084e5d981d504250bde2f98be50cba09fe30089a084fb16bc2d38bdf0a2a0bdc169896c83c72f641758bb70c26078a120c28d0175078e00485f30b5e169c5918b2b16622cec16b854513f2356c20d8515091a2cba0ddc1bb04ce09945e441bb84822f6a038c45917f50026038827d001206ec13f81e286bf0b2c7284071837601c400485b30b4e09d418288dd05950c261af8b8284fb01c45c642458952109a0ddc0710aea00242f982eb048a2e3c601808b02d200b40dd8545072a30220ddc245037609c45ed424585d600241228e6904e6078c13e424580e200242f982450612023c6b98395172600b40b44309848a0bac31280710aea002402f85f3070a022c6d6816903c6007c01680c301a209c4184855f0a8a2f3c6108b7d16ca076415c81210212193c376866f06ca086a2afcdad17c22dbc0ca855e8613017c5c18be717ae065415c8dbb0611157e2f9808b001205a406880c31b5a01c42ba805f010e0efc2a28bc316b62dbc09082b9020a193c376863b015e030405e8b9f02da2d121c2c07100122e4c46d8384848b0bac31280710012017c2f9824506fe023c1ca802f005a0c3c6cf8b9b1712388c1e183610d2a1b243388e5700e2017c7048b8a848b17cc004824509320d5417586250b4e16c42af8dad1c7d157e1aa860900e2017c5cd8b89172a0e14278831504aa0d845c3869503aa1b243388214848b169c17585af06aa145431280710012017c2f98159048a0dfc0478395005a0c3c18c8d9f17222e6c5cb8e2306d60f0c300835b0f9e1a4437f8639015e02f46df8b3e848b169c17583550b6209142d385af06aa1454038800917362e245cb83850c0213c404682710f9a02ea0f1c5f303c50e160388bb684fb01c42ba8009173609f4723430980be2e0c5b3830917ad0d7e2a28b6e86130ae471b42f797ce13c45e142459b5a10aa120c26b1785078e0458169003e02ea0edcddf0c3906ee03880090be62e3c5ed808b1c0605a20acc19503322e046d68b9680e301c40ac80c1037501c60ed807102b202f417585f303c62d246018dbf05ed08665e48c030be616bc2d38515180e13c457141e38be6002403881db05ae1dec3bc80bb050a0a2c44782e3137d076e004807102b202f417580c11426078c10c806b1cd209cc0ed8be48433056405e835f0182284c1758805001201c42f985b30b4e0864467806d101a18043dd80bb05160b1c05442198be616bc2d3835509e214543d98b4f15cd02a62af80a8842f1944370415f8be62bb4574856715c9056603880090be6057c035827302b22e6460180bb0f7615ac3db415982be09cc004815903222e746ee8e4505e905660af827300d6055400485f702b237745d2415982b2057c1398e6900d601c4041800900be2e6412280af0c721bfc32682170c5608640ed4217980609f410b80ba843317cc31841db8be62f9c5ed86010f7602ea0b0c5f305ae18044fd415982be09cc041800906aa05641738305056e0b041758c0302c203245e58bfb16a209a4307416182b2057c0048273060a0b0473480710106017c5b7827d04d22df40578385168218da0acc15f04e639a403880830012017c2f982eb048202bc31b86390e1e1bfc34f86910c6a076c0b08159093208641848a83062a0e144bd41db8106017c0af8e6904e60bac12080af00d601c400485f30c62076a31acbdb180609f41c28c0883b701c42f9863f03b5085e10b8c088c5709cc734806b00e200242f9859f0c5618c616b877b017518ae02f862a8b3f17cc6138be5187635cc16b8883185d058631c86ff0d2218dc387869f0cb2057c73480710106002402f815904320d64184800d02c10566038808318762f940ac8c2f070b0c544b442f785ee3022184c6390dfe1a44734859f17c10bd60c881931819057e0af827500121bdc03885f305ea09f417580bb179e300c04687b70a8a2f0a17ac15f00e20bac601827500121bdc2f982f517e235cc5fa80bb011a2d7c3db42f582be09d400486f700e217cc2d785a706aa1a34601851509e21ed405d41bb9bba2e8a0afc15f00e200242f982eb180606ec603806d1ae6302410b80bb04e20bdc5ed42178be6023437e87b68377300c5e485f30b5e169c1aa84f10a2a1ecc3da8ae313ee2b9c05d855d04e22b945ed8289047e23220afc071001217cc2d985a70322057c0dd849905d6126c10b82f51ae6106c20782cf0d02157c1848e33057226842b5899e861301bc2f98b3d186e35543248bad17621c345d342f58be605542fb82f50c11085e2f98009093201c40aa83550786182413e8d4f094e09c41c28e7313a506ee2f982eb110a30ec1e183bf16aa233a0afc1910106) (ReplayFast.packedGroup 6 0xee237ec093058606da37dc3e308de124c23346f9895a17fa37bc035012914162c583d08a03140428285ba8ddf131c2dd46ed88fe17fa191c275052d0c8619183210b751bae1ed84048d17097434546e58556038a371c29d055d1b8603a86df9cc6025236dc1ab02351b562c785fe8da702f401a80728d97153c2ff46c985ae06440ad46c78aa20982335c275035a02ea13fc1ad04fd07be0eb82430cd607ba360c31106b11aee0db80950587389c33142bf85860afc2dd46b98c7618b235bc6a907a11ad671a81b68d6337ac34146ab820e0784008421b84361aa62c685fe8cdf19bc30e46a7805e0d32352c5bd0bfd1a7e31c8dda8d3b03ac0f980308d370fc4072469188fa17fa346c04d1aa11a2e1da80a08d0f06a4067811a8d07063c06481068d0300f4049467f8d76116a33dc62100e519c618b834c8cdf37ac32b466d8762028226ec4dd076f0c5c1a7431d94ce041a18dc31d063616ea12fc05304be0edc050466b8c7e19d2334c0ff08fe05fa10dc3d104360f32166c5dd058d0b1616285ad0599199e706835a8cc3012c6a8400580ca0012211c423084919760408e6481530624054465980da02ea32bc189169501de02f807680e7017c039407980be01e203ac05f00e9056e041815a812f020404b409981020262121c08504850576041815c86bb01941ae435b80ca0d6a049c08101250e26043838886b301941ac436180ca0d82086c0610219041e030810682130184084410b80c2042a082c06102090e1e0438386812b020404a438b810e0e2a327c7070cf5193638386da8c931c4435344e78dfe139a322c6ff0d6918fe37f86688c771bfc32246398e1a19fa31bc70d0d3918d636a86d28c631b54360462b8daa1ac2312c6d50d55184e37c86ea8c231be4371460f8df21aa2306c6f90d35157e38a855e8c171c5436f46098d061b2a2f7c6830d7117ae341868a8bd31b24377459f8d921b922cdc6ed0d8d15d637686b68adf1bb433344e58e1e13922b5c70f0d0d157e37d859a8023184400844e78c1a0042272c60b0021138e13d824c84f3061c13c41e78baa079a270c5bd1ad5028604480a089bf16fc27042b38b860aca1c8c08f0721088e0358222849b02341264247811a091a124c08d0491092e046824a880f170420344698be611a2235c5f308d511b62f9846c88cf17cc233411b80d2046a254c5bf09bd12462df84e6891b16fc27144898b7e1392206c5c1081910262e08408880b1704202440b8b82102a158c5c305610ad62e182b4890b16f42f543c58b7a17ba038c37f00e10e562e985e8870b013c6b4436580122cda1afc00916650c260048b3085ef002459742f580122c5a177c00916550bae0048b3884ff0a0c05d427d8aa617fa09ac19d00d204d46e542798106031c0ad425587620f3210dc3b51abd0866034819d0276046a109c0491aa105a625883d082bf12641f1846c80e300fc2d985a700e236b41af4071807e09d40b482ff0be616bc2d3815f00e22bac0f18295046a15dc574850d0426300a038c15f0aea00fc13a816900e1057e5c6803f02d209d40f182ff0be616bc2d38219052a08d42bb815e843300fc13a8071860a06b4038416982d2078a109c56315c505a62d385b30c260b2a0b0c6830d49057e2868c0302be15740b041598e1a195a054c0c5023e041201fc009007e08ac594403f815200fc04585f3033605a400b8dad0b4e16c40f18d551c59018e0168017069d00fe5f580a91b5a16cc2d382cf011617dc01f821900c639342428271049a0a440158d9f034e060c6a8814509660f42031c0a91b5a16cc2d382cf007e0bac1178625043604745fa8dad00c605542ba8309032a05645e3810b0c9e1bb43378daf0425086e6a88219809617dc6bc415985722f1a031c06100c62db201fc1550aea36b404580090be62c8c5988b1f1632018c135808703160ae41758b3b077e15145928e4d04aa1214138824d049e2c8458a802b017e00fc0ac8d9f0702069c4d08601166d02a6054822b03c50856017835083c7002459441af809e35420b0c55b15cd055e031821480ff019c03f40af8c7602ba03fc44f00fd02a600485a70b62055c05880b9030a02a45c78b9516362e24043806304d60bac5db8b9b04aa1214124824d077e2e1c59f824f003200fc0b08159017e1db45c28483033a38b20b0c39705220f32054cbeb17ea055c2fb816103420bbc0ab8161034216cc2d380a9059e0bac05a81e31c36012403f811d061a2f6416b81af0a8a39d20d7cbd71706018c73b41618b66169c05482cf05d608641aa8157017202c42d78161049a00bc0d782350a1a354a0d7c0090be62c8c58c8b3b1ab62cdc15c827e82c3086c16b8161035d086e5f38bc316de0ae417b41af8be625bc4b38545035d08665f585a702ae1a342d78515017202c42d98219179e30cc71482790d1a30cc2fb819d035630bc300848905ae0bbc5f0421982ae1a342d385f70b6602a4167827d03420bd417785a70b5e14540f18219046a086c5e68bc317aa0b5c2a2849085eb169c2d78515001217dc59d8bd7170630ac11a82b9187a13bc4b68e7305df12140bf427d977e02a62d381570b6606740d582c7061a01c40544279859e2df415c896d135626bc16b82ed0aba2f844bf82ef1359086e15c839505ae2dba10cc27d05ae2d4a0f1c009164a)))) (q (q (ReplayFast.packedGroup 6 0x2eee29e834c96eb2dd42f34b8b8a5e17645c54b438b8e180a3cbc0230026153c2a6834c870f2d0c1c347458f2e0b8c3a24bb7862a0e1a5d9c4710bfd1c3605a80670be612641b246b9812a1ae4072426d8a9e0e42007c26d0b123182001c00f00061c325d8c4b7099d2ebe23988dc974701a40338ba2975b0b743b844db8046004c26d834e975717545d34ba980da019c63884f118cd2e9e036806907b6109a5d2cba500d2019c093cc5b024e311a5d1cba3174e31040348067023e311a5d3c06917462e960338c4a97472e8c092812b19092e8e644812119592e7e0928cd0973b0f442a783ca97370f445ccc3cb09021aa25cbc5d50641181e3668606890b17542424b958bae1212348c54f0d212e4e1d685fe8e532e2c3944b9188ea17fa5c7c06d00d2019c65b8c57024a33325c6c555040e27de4fb82ae86430c842424b8b80da01ac5c4c4bd0a210c862a083d082af17741904005800a055a5c3c31106ce0d625c2c1d5170709b40ab46a381fe11fc20245e9818e0572231c4631af915b61c4856d0bd21a8a5c0c4651ae904360ca810c96ff05fc38380d11af92df6193839096f70f1c1a64b758e061b642674b7387b616662ee85ba855b16641564b6f86622db625c84ce8c270cbc29484ce88b7121c22d85970b2a151c6db860288b7121c309845a96d7171c2f04b69885e149c5b3c33113412d962fe817f02fa014405046258a3a12dc267839b0c4a1b724fcc4df0952016c4fc47cf8bba1082374c4b90dd2151a3c9c2a101de0aca22dc48708b51df62ad84bb0a8d1dee06f82b48e83313c66e836b19bd1bd666c8ce10a8a33a2326c64d0de9128614784a08e6702240468555040e098238fc1fb0569128639987410f121d8c05980b1060a12843ab877c89431e2c18681b103921c7c6a6843f0e1618d42508483090e1dea3a0c73f0e811dee235877a8e671e4c39f87330ea11e4e39987510e83079c2ea84850e820f2a1fac0df07e91e162ea8d8c88d7023c045847508d51d0624087408eef174c242476b8b0e0f423a0c08f011200a400a8741069e0ee42c683d08e8314ec1e8473f889a26d2399c2df0e651cf631583f28e6b15342ff47338e6a1ccc39e85cb0eae1d0421885e50e061c2c35686350f9e1cfa399c47f0112022c0c080fb05ba1cca39fc089011605fc0bd847501be1d4c39f47578112022c3ab476988ee111c4b3430185e60c023afc4b909a11d5e23d81cd02fd1d562db82b28ea70f541fa475185be1d22334c089004a0054045866902f51d2e2fe817e8e2b07ec13042d58c560fd209ec08f01160f8c236401d8e960094058811b027a1d7c3b4875f004a02c408d813d1b061d2c059801d0112022c17e81c90e2a1dac0bd817f01e211d416e87530ea21d5c3aa84310eba023c046808b070233f416a8cc68ed31da40e4830c8ed31ddc6c1808d01161dac3b48cef05aa330a3b5c089011611ec0e5817e8ed31dac218879105d21da23b5c79305d21daa3bbc08d0116331467982d71a051d7e01280b1023604f43a5875f039226d43bac2db0f351d7e01280b1023604f4044808b02f603c44da82dd0ebd1d2e01280b1023604f43a589b50f111d2e01280b102361d2c09a80df1b061ddc3b180890116172c0bf847508f61dec3be83d5086236723a5c0250162046c09e8d830eee0224045817b0392072c3b7877d0112022c0c0848108ea1dd43bd878505620b843a54785811e16b46bf87890f0a10c41c08d18827b02240458139027a05ea5afc5d508a235fa5adc05501412d5e08983db1a7a10121c5c3bb062a0d845a1838a96ab021c1de863896a7095c0504b518b9a18125a7c19f01752d360d080ba969716441e64b498a52149454f4b458a3e148c28d8a968e271c4c3804b3f8a4a135459ecd430bc52cce0348b32967711ec223877987b61de2269c4b909a52ce630b8708966f23b417089808fd30b843f44b3380da10a2598c459070d141e2838222965f12ac1e547398e720b843994b2b8cf618b2049ce6301251a6e022869a84f7023413d80ba96530dd41f884428c870dd41f880750c860392382c0611ba9056e0c7831d0cb6056a368c4c30bb616ea1adc3c309d60d6a35fc49f0d9e1b44356870507f60fd41b485950bc1184e318871b0d7e184c2ae85470b26180a592c44706952c8e12e80a0964308fc2ae8cfa963f0bcc6cd4b1b8902027c0c14b199a6e180a58bc2e112112c5648482e511392bb617288908c1712dc26844f789ee182c36b4aeb88f612ca574c1fb055d2b9e07882b095cb11dc2024ae387c611a2541c55d0c09284e18f8d6c8dd3133c32686e886a717cc2ff43498692006c1a949fb80aa0e9c4fcc319069527de2db8488936b17546bf49ad88e20f7420349a18d5a1b64267859707e5267e2df85fe92ff044c4bdc5dd08550b262ee82c892eb0f6c204496984020ad24b3c3db080d23762e185fe91b7073418648cf8bba044c225842491931304018427d8b7e09f2442c1b30945220e07c840a901b130425f8030900b10c41fa80df03061f3e0d884a28f9b0f7423347bb851202ea3dbc1c301751ed607d82b28f6703cc2034783874617fa3bcc0fb080d1db61ea845e8ec309ec727471589022e92388c47308d9085e10b84f6858706d416180928e1f389c347470d86b601de0ed80768e0f11ec0c146ff8aae) (q (ReplayFast.packedGroup 6 0x2522bcc06700da315c1e080b70d2e0d8427484f10af23182396c5ff0d6b0ed43de83cc8af3161c2bc44f387b201ac0338c4e87b301b403583d919be0f64004827d00da13cc35a84ad17de17fa35ac3d900120e1c0368bbf17de2e6a2c6c1250d6a01ca279c72d00760f641c3827d02a202dc036806900ba00845df8cb70b1a13cc3e28197079a343c5c78ccd0aae021c1de80c1048e33c41328de68f8b12c45ce472d80da0e1c1ec8d068e4712f425443d9870e09f4034836b07b21c8c3e28cb48e470dac1c3800900da2fb45e043d986e20dac0a8838704fa01b43e58bbf07b218262c883d087b30f042278197085a126c22684470e5a1c8c2f387030d5a0fdc1ec83d5020e122c30486528f9701a465a47c5824a1f0e2588cca8f7f18f4304848a89eb158c27a476b80da01a42da85a90855136e2b182f116a10e1e38683870f2e019c201c1e30bfd0e1e13e802300260ff41d6834a86cb0dbc1b38c5484fb05442418b3284ab01b403382f70bfd054612a838704fa0d940a8836b06de100c26d80090f863422201c403094a34ba26dc70d182d054613e806d02a234421ffc3a5071d05461c3825504fa0d9426d84ab001201b4034806706ea2f0c683815107fe1efc1e383410ed51f0e2ff8797875e1e5c1e647c18bba2d5a289c3af0bfd136e004806d1a6230941ba83791a5a34cc28984da8e631c4c52f43ff8046004c1ff44038046004c201872b88f20d2a1b2c255070e09f41b2806d00d601a403384ab18ae313c62d8151174a0db439f87310e5a171c52f84350e021c8c69b8ba70c0613c439547bf879a004c0118bba8f7b004c05087ab8aa217fa3b5cba71756150a386c023002617042df834e86cb01b40338c6d18d20d9c63283650a27008c00983ad08060d2a1b2c06700da31a4636836718ca0db46398365166a136e35485ff075e0f3213ec38700ce09f42538c5c861301ac033802316b201c6038830884fb0e1c26d827c89e716341d183cc89b70dac03684a71a2509f61c384a704f90ffe1a7834b0aa62f5213ec4ad088e342c004802300260d3c13e834a870f09542898b970f862ef41c3842d09b61efc29185c90bc21c0c356870d06d60ffc216844b09e51c3628984db0f7e2e5c3e1852300ce317c28984db0f7e2ef40358067189e13c43b58c6089e70fec3d544db870e09542898bd109b62e5c27946bf98be0da462a44f38f86019c35f8c5e89b701b4011801317a22efc20083d117160d3a1c3cbbd0a260e1c386837106de13cc03584db19d61dac3e28ced0ace1f02386c3870a262e5c3e180670f7a2e9c3df85230e1a31ba3dec387177a144c03580670a2e1c3462884db09e72e9c3df44db972e1f0c27984f10bc21c0458c87c4870f2ef42898b970f8601ac03387ab086a136c628838718c60da41988c6f0f7a1f2c1e843878a262e5c3e187ab086a019c26d8c6d177a008c009834f06960e5c035806718a20f441cf8c6b070e1f2e3b5852f17521efa1c3c06b00ce3144637838709de1efa26dc513172e1f0c3d58435177a0dac1b887ab09b6179a386c513172e1f0c12a844101e61c9a26dc7030d5a0fea12ac06700da136c6218ca30a261c343e584a719420dd412a8c9885eb1aa41e6425580ce01b425584a516c60bd412a47cb8a26136c386851700ce01b46218b970f860f441e5853d0a6e1ef43df87cb085a0dd421a8c990f560eb44b347cb972e1f0c2e485e10e1218341bd832b06621eac3d7c47d0f5b0f6c205470d80ce01b46218ca3194a0de465084a7172e1f0c35fc3d10a4614a435f44db80ce0bd4386836b06e20dbc5b084db1952327c65584a71799136e386836b09b62d8403382f51795136e386836b06de136a12ac7070d520952394c533069d136e5b0806705ea008c00987690e52329c64e8b2509b6351a394c76916c2019c17a80230026129c64d84db1a8e0d2a386c06718811afe3df8b8b0f79144e033849b0e1a310424d870d00da019c62b8b970f5e2e5c386806b00ce313c35f83d118be1dac2898c608d7f019c38683d118b601ac6278b970046004c1b484ef18aa10041a78b8b0f961afc3d645c58e5a17946cb85e70b8a1cac28b85290e512f6625e84de97af16d42d4842697ab007c00980ff17a7170c6a3451389e214dc28947af887610bc21e87af01e61cb25e8c53707a12e9e2ec8ba6979b0f2c5ce8b928a272f343e54387862a0eec05a84e90932115c1c383608a1f144c2d4850e979f11f44b34bcd9af6179a5b0c023002617042df834f16c12f2e1e58b9d1a8d1d161d086a88e1b1c34036874519262d741e883cb06d60dc46488c9717930eb435447458e8a2f240a183fe97931c340368bc917ee34441b583cb173a2e4c6844bc980da1c3405a836f06ea344c68383cb073e0eb40b5815e97872f0c1bc836f1a292f0e68883711a3d0ffe3868b9700da0ffa5e0cb9b177d1d165cb80690e8a047421e8b8f06d62f0422a8401196a04946654bc1997204946674745972e01b403480670e8a0544396843b1a220dc41e885911a3d1d163868b9700da1d141ffc4550b8210041ff86b7177f2efc1bb836b1a292efe68383711a191d162258bbd07a20dc41b5806b00ce008c0098bbf069e2e2c29e823719ce07f42c582951a4613c43a24bbf87a216446864bbd8e1a2e741e5806d17de351a595cb2b0129) (ReplayFast.packedGroup 6 0x300e0168dbc97f706941814b9385ba2e4a5fac02d003603fa5f8c2db11f52dfe1ea809f086220142f34b7996f20b745bf4be785c22f9616e89be97c70f940184be185c228e25efc0e116192f762e782f10c0906fe0df80ba900b1204381870b0d5a18d440241e98bb210820eec1e903ba137a5edc44f08412f5629585e097a3158c28f8da491db0bc44764bcb928a121c5e1c5ed12512f0638185e2977f1c0c2f347238a621c8a5dec6f30afd2b5e2e685630c052b3e5678ad69777174c2854acf8ac62b3a54fc55d0ace2a7a5d5c55d0ace2b425d4c55d0ace254a5d3c3e70b752e962158421021e11525cec3e7022e25ea5cdc33113421c0a5cbc05b069d186630c83fa97270b844e54b8b88620fea5c1ce5b12312dfe17089bc96f323e416d890e96e7156c56a4aa58e26179235fc6bf15492d8e29984de96c315746d24b57868a08261048488969f158c5a84b498a7a137a5a2c42f08622a6259ac7030bc11e76007879c8603157418048f18b8e172c478474f801e1d3a595c42f086224b258fc90b05b623d22b6c3bf0ad92c6623d8b7e95ef173c58f46fd817e1bf234ec1ff0d390b0e28c82c280bb02fc02e44f58b9a13d2312c32f0c491ee606087b88f83112c3e046b9818e1ae222dc55d08b52a8e2e08b729543146c5a44a9d84ea2d3a0adc0c902b5197601a865c86cb069c1b2472b807a1caa305c5190c15141e140850695270bc46c34463834e118a4fec0f11b251f2e0678017005a0d3c5e7834c8f8b3714039435d8b720b2a002c31106b9000e00180048f8706b424c47ab85ba0b6c3f647978a4a147c4fe44d38666134a3a2c477080d1c7629385210a562bda386c6bf1546156c55446bf8ac6157454e46b58a32149c2928aa08c372a645a28a92812700d4049446381b6118a2e2c13f042515e61ee846889ef16ec18d84f3898a00c21b5c4fb1ad9024e05e809300e50d96232849885ef11ec3d542c3896e182c2b184f684ab13c45c142118902060a0ecc47d081504161ea83f28153169c2ff40858c36180a02ec03d0d75008e05f82c2804302040438c7a801f003c033802100460174090812318b5017601181d900d2019c623836f1971008e00780df00422e8c03381e303b201a402e8c4716e20dac0118cb480bb003c010812100ba019c593800f01be00845d181e303b22cd435f405d80ce0084007812103c6037c5d18b2700471f142588b9307950086033802100d6313c0ec802306ca1afc62a8c5b062201743298085094e15e462e408580ce076430486be80bb019c01081d900460d9462d808509620f2c0ec80670046008435f836518b6021425883d1164e078c0548c3f0e8a0172054c3b3043502160338021001e01a462380c518960624083405d83b2019c0108c5907760e5c007802318aa0c441b28c5b00d2311c0358c4f164e078c02e80a918961f146a3402380ce008459381e300460eb404280b78daa0f42054c03d010203140c4872b017e18b43148a6709ce18e41088104810b008c1cb800f00ce00840f18b27010a30fc01e8069188e03140548c4b03121cac18e862c815312c435a4023801e037c011801307961da41a540858f2e0ec41e584f30bfd00860ec806d06e2008405e80c1010a2efc5e18c8319a60ec404bc4b10795021601080c1017a07641b5836f0b220f341e8808507621f0c684408598ee12c46404021801e00dc03981d906e2003c01b80b700da01ac034805d0042187c7138255177e2f0c6738cbd015212c406283cb072e0e7c1d88d1b19060c5404b8085049e091c67a425584aa02a4386806703c60bdc25883cb17920f4217bc06703c62c62054c61d1bd6187c007803703b20dbc06f806b00d2019c02e81490e3a17146678cb919c61f2c0548189018a34641dd831505ed1c9e0c4866f818a041a17bc2f709c91716033800f01be01a40a4870d0c3e389c0ec803706de1e5c59583cb0e4e0e5c1d88b570cde120c5cb8d7b0b892d5e656872b18e92cae03381e30df119be007861d1bd603143378cd1164b065c083466f801e031433742f7842218e212ac61d1bd607641b5836f001e01a46848cb5018a1824258865719950766036806705ee076412a8bef164a2cac5df8b3589622e6a595cb2503b2003c034806d196e048412a803709620f2c1cb83b118fe02f45954b339c4e0252592c1d900da2fbc12a806705ee2f0c58cc6b517351f2e01180130f7b0e7c6a787ad935a0d2a396c47f0f591ad62558b3284ab01b412a8ccc8cf70fb4072458d831203042c6425584aa0624034806d031a32fc5bc800f00ce0bdc06f867b1aba129435a81828cf701a40368b7900ce0bdc5e5425583b2003c33d83cb173a1cb43de848104a91ef606f85fb03051cb61e88b9d079601b41d883b304aa304c1bb8591185119ee0ec800f0256030401b872d0cf61992396c49b03b2003c09580c1036d0766036806718ad021604281d909c91cae05f80948d9711fc4b346b9807a039231ec63b0cb513ce011801308ee1caa1ecc4790d950e1e01e80bf0d7109f625485b5081505463d78454801f003c1e883d9070e01b40338c570b221afa007c00f07b209f403384b11895003e27983d9070e09f40a8806d00ce06340f18b2718ae31541e086bf062212b42bc800f0e5a30fa007c63300ce017404080bf008218f400783cd072e))) (q (q (ReplayFast.packedGroup 6 0x375607881d09b0b059c6c24dd384e209222ccc3e30b3125fe60a83908f9f25fc3e74dd185b622726e2c1a301ae046a657c1a51af91c866228720974b0c240bf818301162e940688e4100b200fc645c319006127ae64589d5086a27aa645c4311b89321e17282dd1121313616f82dd10f5312624083ca988b31246458c45024a321a624cc4d189204ac6574c4d823e04846264dcf85e627426e6c5450485370e6b68426974b00bc0158dcd16b32d6401f499b864a0e3a4c7c99b0876263a50acdc311c126de50a82e9136d1dae2d485b5174a1daa6e5c29d0b31372605c8d6d1c1d1dae3b5803088d311d41f58167072211b20b2c16508d1263e4c5898f0862265a4e6c2df05c627324c2c5db1b3e16ea4b9c9731309348617689628adb348468f8cf31a22346418a84eb0a8a15b26e3c3171b59371621d89d09b872c3c11f8a149b77137c2db82ae9b73137c2db84bf09820acc6dbc0eb006136be45b8431116515ee2bd81a702ce12626d6c29f054200c2547c33f151d367e1518d9e8cdb01543364da99182232c21788c682b70b5c0ad446787c6119a6cfc2a5006133be6778833087e29ca677c439086220d2676c5c719dd15ee0af80b90af502162e38084951f03ec6cf498593960bcc4c24853951e214c6768ac49b4f0b1c6d382ca923f273416e891e9b4f06a41814d9f8f260acc14f803095e703ec15a4ac788fe158401880ed080d2a465798a5395222b1a162c1130589268e07882b492ff25fc22a499d93462672520cb2b144e29042178a5296572cac21a843114392bce5578ae1085e2bca548c43508622a424b9c2f105da25ca4bdc11912f5034e06980d50b7536760cf83028dff120437f446788ea119a663c9b9137e26ec66389bc9b3707440bd491385da2d3a485c91312162444486890f1b2f121c6634d8587d611a24abc5e314be255a6bfc1fd04c135e623d85fe9097110449047dd909610d421c87dc909722cc22087de9073212c21a84391071212e53c8441109535560128d549ad7176428646db884e1b6c21046138972184a2a5c525117d08e611c837f0a9535166a2895e8a8f12e42a34d618a3a2c1a685cc9f0bc132466488d0a9ab734ec1574c738aba31ca537c33314dd355600a80ff19050fd635683f494df0cc45374d458a4e24b2279c5d90b76131626184f2843b131410e43d386560f4a128c55d04a12a962e38aa49a7b10b44b34d3b83e607fc0184d338bba3662269c333182e134a698c2e111d534be2948a1c84a314941284d2d8c6e18a2128c5810de61b64373875f04a2152233fc67f0bcd1b5e2f0867f9a861d7a108c67f0dad027604e82109a3711244b34d158a2e1dda632c48118c9344e07d82b09a1f07ac1594c9185c23242685cd0b12353436170894e8a9312e42a44d0b85ca22b25dec52716d22ef262cc2e5117130966128c58984f11241ca4c23984e0b846114c27984e245262ccc59121530961708c2499fb037c1fd4cf591420b944864cf189321092677cd3b0bc933b621e8a7c8efb0dfc3be4923886e248a675c2010919334e2ae8c6e99a337043474ccd85c622da665c0f704160aca663c32d085e330e6c28104997f01540c04cbd8aba2f7210ec21d0a211abe25e848c8c1f153460943f387aa0e04217832d07e60e6c30786ae996f0cb40824cb581420602655c55d0afd32a600c802f0695329e29e82030921310619e8488951f2a3c4294c37886210d421c8834986730dc6194c1b983631044874ca585ca2302547c433086e2a3a563cac7087629fa4d1c9a3085e265a595cca5146d255e2e48956928f2cac4968947085e24fa595cca7165610ec4904ca7924610d449b4ca5887628624cdc99b086a263a429c853107a10bc4274ca199421d3a651c00f0e413286170878c993f171c2e585c9135d327626081f50911326e21d87ee99330b8c4304c978a22142c649c21f0aed31b623f8c6c8ed702d424c876a992321dc171891a924f14ac4934c8992b214ac4944c85816207443344c83811602240c04c7f83a205fa63dcdbd077131de0728dc3036d1cd62df873498eb0c641c848df85ca237a22dc38108b531ce30a8b6a98e3176c11084bd0a6614321e9c3d3080931be30a8a5e98db0f6c224840498d7158c28f857e88bf055422f4c698a721dda270c53909c1319e08d842a98cb153c3524c3398662472631c5db098a16ea62cc2e5113d09f6079827c8dd710b43754c579a86178262ac4c103ea137a628c54d097a14bc2544c4780b6015c2054c158a9a305231fc5670c7e36dc5a84c439af62daa59ecb3d16d93106171886a987f18fc6db86028e7b1cf436e4a6b86660cc45354c3785c230da301c5670b9a180a61ec2e511a530e619989a0986f0b944574c3385c621e2618cc3105c20b944584c3190f60b8c48f4c2f878e0e4a60bcc170db930b625b85c91a89232624884df068a2322615c5db059530a622885f0984f0b944534c2585c6219a611c2e310e130862ee81130849307e2948b6e8baf175c6c6463f8976159c2a341ed8c7e07b260dc2e105ca228a60cc5291215305e31583fa864f0c9c2634c15864e0c6429e84a8982712f429784de91db23b44ae4c11863e0e42607ce55170530362ec851498131494294892a980f301c58f488388fa0d0c4414c0785c20b744dc47a7801e1e9a3c6c00f0f19) (ReplayFast.packedGroup 6 0x2df60898b7c866f0cdc2c14b7d896606ac034828b003a02ea31cc2830aed049e0938131024a32e21abc06506ae18e25b1c03500e92d3e00b8b4e96b721dc5abc2dd11312d3e016834c8c6717ac3194b4d897a2d8a10ac05b042a08325a4ca691b3e34ca59cc51709092b1e6d6803101d20ac2534c4c306c614424dfc0fb1b2511b62da8b7d08d925fe2f984750d491f8e2dc85ad08491ece3d987e308621f7a465c8c7119610cc3f347b3887e10e446246c3891605746f086c28c9b15fc32684ce8ed7154c1e4474f85ce083c163472784021b8a390cb4f1c42182a389c5f3175d1c4617089468dff1b6435684d505560fe2023c313008e0042370c037018e03040ae89f900e91a060cb866e8ccf0f045c3465f87760c541ac4643818e061c0ae458186ea0e64370457d893a06343dc457b806e190a2bcc4a7079515b62388578883f107c16741d599762e7c62e4163878607540b1446b88fe1eca20fc2e7154910763a7800f17590f9e30b8580866f2ce42f1431d80d601a42db85a905950b0e2e682c28593047c393415b8baa056a15cc09f0dfd0a1e2ab8b5684fb02fc340425588de375a0e8c4751b09059e091831c82c713c4333825482c30f1c1c8404d809a36220afc2870175056e22683c4827b01641a541178a9a2d22087c277169903763898b6a81b3121c6c340b9817215da001c54d0a7a000c1008dba816b022c0448c7e80070a4400183c700060d14240854d0a7a315414a80b5068225fc25485b5081603b40618ca10061030e044808f077102d606e8003052a0d1422a80c3003e019c03480b501fe07443ce87a7001e30dc39040c381ba000c14a834509020e5c2a6853d18aa132406c8c51095212fc1258d6d0186043a08ac08b011e11b2061c455027a2f5c01880cf022e035c06182ff133a342468f8cf31a22331464a8d0306220da436480450229043e2a6800309020364628853d01ba0d140874115866e17ac32f410f98aa12a425f8c7b011200c46b685a90b6a11546e48bd7022a02ea06cc0dd08aa000c14a83450a9a14f462a833d02be036425e84d9021e35b408b8bd6821f0a341118c5a81b3037406c80030902153429e8c55068a0a5419e815f07d6059c1cf846c821b045c16540d9852a26742a6853d18aa092c0b184df00060d1414a80dd067a057c22a85bf021a0f9c2ec810f01b209f2087c3e71b7a109467887c3034200fc34680d3188a33146798cb902b6340a086c54d0a7a3154125816300060d1414a80dd067a057c0618455072e16fc1f3810d019e045c06c810f05fe00fc68c8cc519e6340c2dd86c9083a107c32f8d1d1a2205841de8459176d04361f380c3021a17746e1410d8a9a14f462a824b0afa0bfc6628cf31972340c13386c90cb6299c08682b919c6088c60a8d6d050215b20b1c295133a153429e8c550496000c1a2829501ba0cf40af8481072e15f40b1427d97f216ea0b1c0db01ae058c22a8cf10b4e17742ec82ff1bb633cc681826704fa35b42bd856c84fb35b4214415f8062378c04580890162366a06ec003090214f42a680dd068209f206ec2951942000c1a284810a9a14f462a80dd095216d42d785b7097e1c4416480310116023c058815f08d51c462a6853d01ba12a425f85b70b6a31540018345090231ec044803101ce26fc2a6853d09520d140b184bf18a235b424c876a8593039c0b389be821f120408740dd80060a5424085bf01ba02c404780b3060600fc36a40dd80060d142a6853d18aa0cf401880e7090203741f581670e22043e4fd818081bb000c1a2854d0a7a315419e803101ce0a542df83e7021e30545348d9f0592037413a8bfa94d3120417f803f0bfd0d162a68345194d000e148800292ff12fc19f84a89217124426f84bf069507d66a881e31af1000e2a68003182608bc0f1890b08fe267a001c54d0a7a0a54146800303ea2d6c485847f079616fc4bf8d79174a080e6ee803e83eb124425482251b4d000e2a685bf14d208bc0f18d7914d207d41018295121611fc29e854d1942000c25485b5097e102c07680f3190a00c2001ca69052a3284112822f03ea080c6e9890b0a7a0cfc6408003085a321456340039942028423f8cb501da10046b687cf000532d60508cb5030632760cd81d09903360c4854a69851a242c29e854d0922137c1a38b5b0b6a13041118a6918b7354411b4a6988fe03cc2038183070a08da4fccde10c3d242e2a689f9194e14f414a84a9097e16bc64e85bf1af22674650890b08ea29a2619c1cd0e0d27e61e5853d0a9a16fc61984d9045e08944fc80711af130ce1e5853d0a9a16fc26f85af1af109960d683028007347c6888cf31902316c68c8ce307760dc427780bd04ca000a485cc311866242c1718d949bd3176c288499d928e0b84520498f931e2672547c347151d379e23f8c8301e632120eec1dd0499369e2db85a91b4d37960cd8d7c9bc7016407f4a69827a11a401849b7936e29a2663c3e5065126fe08780dc8127024c629490b92160b744e089bf090e331a144c261051209326edca1306ca10a2645c18302fe03ac6454ab1887e2ac2431c2db10c5375e2498ae29b2b362c3808d371bae0bb416e8d9510de121c4364dd785c2218a5d3c5d9174d322e045803098ff02c463f47cf811e322a3b5c5b50b5213043e7842b003a1daa60acc151b79)) (q (ReplayFast.packedGroup 6 0xba450247a58f4a25f417989c28f4b0bc4176896a8f47333c625812919591e6e4b989b68f2b0b6c446478f8f66232a3c5c1190bba10920b2c47502c91e0617082e505ba221a3bfc7ab101e0b843f5477786220d6a1a8c05b06a11dd63a6826087670ecc1e5477387e20d9c4194763899a29d23a8c2f11a411d0e2ea87768e77288416d89d88e2b1c5439d87510e6f177c00147158e6e1d4438a85290e760a543c747378e860b6c17187368eb303ec3c5474385221cea38ac7150eb21d0c17087948e871c543ac873b05260b943a147158efe1cec38a82df0e851d1e0598775046d1cee3c0873b10b61d8c3a3473b90b61d44295873b05be1dca39dc7510a561cea3c5c47f19051e1e0788c828f031e043a885290a561f1a3c0c7510f4a14943d143418aa60d0238ac089011a154438a47398112023438a434188fa0d0406146c78e9a1ce4044808d0d8d1d3600a80270f011ce639c82e505c61d323b1c2df0f0d1d463b187508f030a4410647638ec600a468a8d6c8eef11241e2477583f60a5a3b7c5571a8d0bf605980b105f91d8e3b1884f0ea11d8e3ba80b30162009c11184a105fa1ddc3b787810f161d8c5d7477789420b6c59c879a8eeb145c3bb87518f121d4414787748ea31d443c441218242323a3b1c2ed05e21d8a42dc555011202346bf4855802a3542427c5171729212e1ed8447084d21262a988c88953154c254483d83f6268a3e2c5510d491e7e62b8b6c89eb14a462244e9839203cc58d43478aaa267a104c555068e08221f7c33316d9044628a85428213031408440e1822216fc27484f507e20fbc3cf80e10f8a10d441b84f5022213a41f883ef0f3e03843e28435107e13d408884e907e20fbc3cf80e10f8a171c37f8bc0906301e40edc1db0cbd1f163cf88310b7a0a543e248318b7a217c2df88550f3e217437f86f30afe157442d47df874a0f323e2c2e110611e7e68885c30c2310d421c87ee89eb13a42de85c10b8613d43f9884b127d13d627a84e90b7a1704308884f087620ca308c5bd09ea170421e843f14f913d627a85c109d216f45628845088233ba27ac4e90222037c2e084f50c2221242e082e50fbe1e7c61982e110511e7e2e088330b7e211c04f884106920cbc60e853707991846088861089eb13a4088842d0b7e16f42e08611108e213c4198851096e297c38184f50db221345d683c7108118460978bfd046a2c9a2d1c1cd096513d63808d370e1218442ce85a309ea2b5c1aa8483084113a6274879f085a037c1e885fb039e2df40a644e982222ff411a84e889ff389c395405d831a0172274cb270f3e267408e8111150a16fc2de85c117fa2fb42a1834909d22fbc1b780790c3a0e7c4a644e989d220f427d84ff00aa016c6008bc5168e2ed45c280bd0f892a1659385c10b860fc41ba892105c228624cec5bf0b8200dc01e8045165a2c4c1d8834892bf126c1e7494d9bbe197c5f94195832a19ba3cfc94d085a17ec65c894d0926037c2fd84ab092a10b43cf814c929b17042de85c311bf0a544ce479f9b6205f2318cacb168a2bba10fc435043d07165458b4514e904460e281110b8616f42e0894705ba27aa10fc43b1585071610f81c506e6237a0e2c631043e10b467885fb0b82237c1f8879f038a12cc24a8240838b07141204631822217043188cef022218c4679821f085a037c2e0894d07e220cc096812f12be1c1c1098b1c92bf33c414687b6929b087c46fc5bf0b820f1c1a48bec8c6316fc2e084351a3d044610f842d19e216fc2de85c119e604441b6837906e618c442983c706922cb410988df1a06090246fc0df0e0d18c6679842d01be18c403e8bef17da20f62df85c1076d18c66788d01048106fe20d814c822333cc06f85bd0b82170c53e892d01c220f42168cf102220a340df4111885a33c42ce85a3084a0444120421f81be346410f863111be0f420dfc1bf0176069c5fc48df8b7a170c49681cb0e0e0f341d283b105723292318c21f0c62346406f85bf0b7a170c21788df129a2bbc0e58707079a0e941d882b91879237e06f85bd0b86149c4af8af103961c1c1e683a507620ae446f46318b7e16f42e08adc843f16fc2e0821f1a3a14a42958ac8843f346421680df0b7e170c1f784350862087c545892503961c1c1e683a507620ae462c421f99e2145c06f85fb0b4214945508a8d0f4a072c2598bf9155a120c24a849302aa02ec542845d043e18c46b5871b0ab22d0a68cc5bf1a32361421a84391076149441b4d858b7e170468e8d1f888214a44234d1d8b7e170453a852514f534662df85bd0b82346468e8add95962b742938a7c9a3b03846884d198b7e16f442a885d0a4e20f2688c5bd0b86200421b892c9a0716742d181a1033a1092680c59d0b46044421281a1029533ce06f85fb190533c62ce85a300d201b42134cc58ae202ea65cc1cb096532d62ad857e8ddb17043764ca793422cd2353c0190d4d32860fe855509bd32561f1899a990b0f6c2ee8113084d2ece2e085f3176532062438b4298ef03140c48c7698ff0124050405380a6028262ecb59063200fa467c3db119d08461ea84b90666133c1c08210988b307c21a8c56982b1da423b8447182701642024bfb88fe102a378c5190ac617343784bf98bf605f25d7cd0109de336a10ec5d9043a29a40184bad865e133a5cfc5410be1) (ReplayFast.packedGroup 6 0xc760e7830c80d70c7403545e98906168a1ebcb1d05650d7607d87b50b722fea0dec0fb0f6a16e420341b9807a008a035c30900d601a41ae85e8826706f405181b88207040c65d818d0265075624d877100d2019c1eb81cd03a90f5e1e083d68d8b1dc4034806703922bf2245c1eb0ef50fde28f887487af1d4c24586c51c221b041ac83d707ed2cb622b815c963b16e42054b098aaa1bb2583c1fb0f6921d62e4855b10e92c0e051807495fb03c40a4478d81f62fec2dc82b08ee31e3400782db0ee111762a888dc8477016465f4229813e120422b848308ba055411d4111845204422a2cd2b1a52151467c4aef81163962446c2dd11192b5e4ac8da895630d3c1a58a698aa62f624cdc2dd14111186230899a93f311dc20643eb80ca0f0c709433987e2011419c43e98be616ec1f583e90061257632189f9129104860908c5284bf097c0c1495b9a6a34e45ee4959886a10c445b495187c610924a4c037018204ac039494596062c224a1c5b907be0f8469d87b4926f16b42db850c9247027c2ab8c7a896f07f44cf443d8a3a12dc5d6442f885e10f44918936885f1fbc3fb842f0fe510f621e8433124124ee3a889e0925310c43a94495892a1e2a48cca1b0a52291a3dfcd6d17ad137602d84dc8107020c22c83bd0f7d23b605983028ffb0f6c57247cd981235123e3c439156109ae52c82db1401099e135826719b11eae52c82e112951e963d287aa8d2317043484521830e1482322c1870c891dde01d8aee8ebb1d646f3471387762eda285c5570e2512962ec850a876712941d9475b849e1f1a391c0bd16c51c6e2258c848d9f1764534469982461a0231ec4710f9918e61ed8c148c0f068c6d845ed8b4e16bc2b985110be635cc31c803e809b019c0264167818a059a144c551051117a62e18dca8b3317cc2cc45cd8546318a298c5e90c7a1ae2290c0bf036d131634b862700e509ee0d2827a878b0da43bb435d8b560d72076c0f901da1312176cd0f09a906ce1998431194d05962f98b90801300245c1415f8aa21bb2004c0090c0e24a2004cb070012256c0d983c512b22574176894307c605943ad875d02bd0bb62e382ed17950d4e1798bd0801314842de871b09020f144ac82ed128a24a40f3893b00120cac36789490aa617fc39185f312a215cc4ae89430b9a158c2438531187500261e289590b7a12041a9869906fa00242f6435385da25143568b69020a25244a1855306a51c6e17683c5079114861e289590a4224a2367c32b066231b449d460785da251421d843d0d9e256a2f6cd65160d06ce241895d0b8e06ca2ebc54f176506ce17689450bda06cc3fe8c2912b61c6c176894512ba35ec6c541b38a6206cc1e2c293160d06ce1768945123217b4298895d0366256c2ea85d7078a23b42168606836706cc21f8afd1b1517b629885ed0a82256a2f6c9290a2e0bb44a2895d0876310a298c5ed0a62252238dc43b125114c6298895b12b20bb45e189448a6325644ae85310a7e254456b871b0c6a17c41768d81128914c62ea8531163a103c1e24b1d897a14c45c48bbb0de30a042bb46cf96be1ff22f6c9590de225441768945125217b44ad84e1085a112424f893b16d21b3a378c6f112b90bb61768b2c962319ac46d4b0b88a611aa176c2ed12b9240e2ab86ec90eb18542f142ed9616322458884830eb61d74398890305da246416f8875092a057a588c95d16162564598895b163a10b45888b6b16731c2430b858296232c2c5888b31889a2c72290c52118d22542596c73f12b52c7672d89190b4711ec2d14b119912256a587c435196d2c2e48182db052a24620adc54102b52c1e43a82df12052c0e5818b070ace2c2a581c55d0ac62c0a584cb091622156c5874b1788e6154c1c6833d0771125e24b81648a33158c28c440588fa1012433c2dd10cd2c4e21380cf0db504966648cb1024a313a16bccd905ae336a44dc2dd1135194614d86508c67010419a863301292bfe6148810909316a428645278a4e149455746e1831206da2c2c5850bfd1ace096869a8c8b04ac370406d80da371a2a4c02b005e32a4424834e888715742a440a788861acc3228ddf0cca0d6405680a7036d2bc617482f314512bbe1ba857d1c6a232a56ec0c70af52b0e1de8b30954303545f14a8d901a081c4cf471d8bb208846cc82c5022616e433584248c37186c38e8a8d0a52148c57a4a8d8e3a2bfc264871d1ac1214e0a286608cef154442942ad8db219dc15684d0951736b415947558eaa12321a1c333099d07661a181d8950b1b8c02b8d928a17130c1b1850a936f07ec37149a993a60b6c50d47a3834e35f2326c5510aae0f3228cc519096e1932093c1270f45267e2aa848881531674054499d85be23f24b9c33b17f516a62db85a9058d25362aa81fd169924fe13b858b052d1ad61d280a100360e4230dc61b15421ad455547cf80aa1f3a23cc3cd08f235920b4c58702d1247e18b836a88f30f3423c83d086b70dc41ad4509831a2d5203cc1e10c4601e2281c5030a1216ea465c0c1026201d2464c2691b99166e03f83d0891f199c247859b0d2522be1898388910f04fc0d7485f873e31d242ec4651ae50916122842a90a7153c5b2484590a633bc61b84410876211242dc91f05b62c5a427c2dd1379203e45782db11351f1e3c082df05c623ca3d5c9a914b6))))) (q (q (q (ReplayFast.packedGroup 6 0x55418c832b05b2135417681d704862d3433a803303d90c2638f88b481b303ec06c8b3b0e3e22da156c101057a081411480fb0b96277443a831d085a2dac184870313a61b641ee8bfb06560ab218ec0fb08fe06f44ba81eb07ad0c265b5870b0c6a2cec6d189d4845303ec23f8a9713ae0bcc4b3842d19da157454a420582021d6407d847f057a172c4f08a9b155a0b7c4618205065608a459f42bd8202258c16f82dd08fe220447380fb1a7a1d9c23f80fb040a0cac4cc89910f3a2dac38186d9055b1354114c1eb0569040608084630202301c11482dd125e249449588e70f9a0bcc1568b6100110ab621685e9128d08a60808867180e275c4e889dd12c623d44f088750b9e0a6452f87030e020ab44e982bd085a08a44f542bd8dce2cc44d089cf06560ae41bf89db0aba151a156c6bd07aa157c37f84cb06560ccc156831d139d097e2ae83e6820304044ef82db05be289c14788c08453124c2d14101820221d412f82df051e152c45c410182020af416d82df07ea10b422f830904520bcc2f48845107a2b5c459430994820f84184445f885a28a40ea8a9087eb0b7c1fa845f0916262c53d82f316c229e2245c5c705be17cc2e18b310916142c45f876f14d9142e1798b6b0e06268416f85f30b862d84535876f1179122e2f987a70b19117e54b899105e62d8454a43f595362ab453f88c30eca142c53843e1839603c437d87df0e0d0af64f089dd19a6276a080c7510202186c43a85270ee20bcc15e845f14fa2aac54383d505be23041f0871f07ea1c5a22fc2f305360b7c2e785170bca33b438085591a6e19e449d82bb0a4a083c45f893715d10b4e4c5843910110af621681d5108a072407889a3045e054a0eac75703a908a6216898f0ece075658885a282031d441698aaf14fa2a64555899713be2a1c2e782f305be0a6c1ea88c107c21c5c38c86d90d5a1af40ea864f057a0404578822914de135424583f887c3173c5418aa683ab29f41ea8a990d5a1af44d087530656075418ec0df08bd0b4e3a883e10e061c0469b893b0ca20b9c1698731063a10e46e78a7e863b0b9c4dc82f313d60c7440847319316263c21c831d10110b4e35e89890e620bcc16f82d314fe2a24461876d134230e41bf832b057229c2398c6bd0d5a27444ee89e113a6268461c83d50ea60cac4e780df08be222412889da8ca30f8438086790ea219444c685cb13520a6c15e810115e2120c3988a7f087226e2578c42d0b4621143f18ae6937310b441f8a9101e2227a4d4c42d13d617a44f0498d885a26644c785e98bd21cc2328c75107c21c0469b893b0e0626242e586511319117e240845e8ca30b7c328828f11691946328828f1165194635683d50ea6194406f84b90e3e22f24c6c9dd13c22a0c4ed49898d7a1ab44c58963131a16344d082df07aa1d4c240832b1102037c22f493b95362a5c4eb89910b8e0bcc5418a948ea3097c3a847718f3a2642293ca9b0a4e2ab23a8c7710ea1227e23d81cb02fa181c0a64771883a20f418443e18bc6297c2e5899886130c241f0843916690f861f088248ea31074184871f01be2cd42f387030d5a1d4c4d4458d931626543b2898884bf21d43b8825e85d30ba43a88976807300e42c6475185d22bc44dc42e992760ba43a8899890cf219c44f4b8582be10721f0c2db10210f5e1958b3e840b102c1eb83e107be08140fb803097070a1405d49ad88fe26b420383e100d701ac0c04b6988fe26b4203840d07c20f7c1a68b6900aa01aa5bec4491b1d2da611d834c913f227c4444b35966a277a585c54318b52bf60d7823690eb21d44ef446395fa277a229c1a5033e0f341da874a80f711fc58580f308a6072c259846302f9003e007807a95df003c57743e9801e0fa24a1c00f128503b600780ec84f7003c13d4b11801e2c42120c00f04812a2e0078a8a951b003c5464549801e1522550c00f154113ce00784f28e3b003c38e4b49801e2d225b2c00f1be91f3e00787ce8ce7003c3394985801e2612406c00f10190876007821c96c7003c6624ac7801e2b1a087c00f021d2d7e0078db896ab003c6454b4d801e36b2547c00f151d2d1e0078d9e968b003c69d44f7801e13da54ec00f15391eee00787ba8f6f003c3db469d801e1a7213fc00f04fd19ae007866a8177003c05d4031801e00c22b0c00f0ac12d0e0f5875e966b0b6c51347658a4a1d9258dc0f116351cf62cb834283670ccc0d985930b2a1cf42674b3198722cd258ec9eb13bd2bf616e892c88bf027c15c818106fe117a433c2df10cd227e17288f490eb275c29289dc8f4f1dbc44047a18aae027c130477185b61dc23cec9950a4a265a3b8ca250a4a289a374c3810dd11d9661c8bbe8d8b0b74492465593ba0b7c45f441d883a0b7c16d889e883b222417189b886130c244e8425f84be275a202c9d105be22ca184c2db1431097e16d8a1e83ab29f45378a98824f003c6ad410386662862035cde5030501a619d840480cf003c07b8db6803f2f542958614801f003c39f801e801f1dc4184800f0b8211fc00f81cd0bfe107407d878d04be0ad200fc77100270a541e8400f8ee20a541e886c519461e9c3b881cd0d8a01a4033801f00262e8c09380df01fe10b4035800f171e1e743b285cb1a6a2c34381870b0f421ab432a8493020607523dac2070aaa36ea362c6c50839) (q (ReplayFast.packedGroup 6 0x276209ec5250a4d00ce019894d067d03be0fc8560806704f413580570bbe00cc077826b10cd0cfe2e7826b84d6253419f44058402268a19fc26b027a0bcc077c715091a25a46d0833f053e03ba179c52b041e143a135c20f0a5614a4179828f04d50bce10785290c09083e1488737052a18f209ec20f129a04f41798404827b0bcc20e8639041e080431c82f3041e145c3578bd90656154c6bb813d00ae268c15a8c3701be0fec315870b0c9e0b7c69a88808c9f27544b18d4d10210bce32782f30a5619d633a82db05c6226233ac8ad05be2722327c639041e193c10085170d5e2f642a98d77027b04f400d8319039a236c591874b0df632ba327c63905e6083c10085170ed62f6231fc20114d10bc61788a82827b2ac409e8055186518e643382f30a56143a179c737041d0aee47182e510f9014e2e18ae701e2268c2d98052841f18e410780570bbe1794019852b086a0a44564420f8c72083c2f28a9b0a560a44580420f80ae177c01985e50c9e18e402b852b0c7e269c0fd8d350e0219e402b89a70b8e145c500829b05e633b415d8559041e24dc1574651947210d450f464f8c72015c2ef85e5051e18fc019852b0f5518fe148863887c30f846c8460580ae177c080852b0c0918e631c80570bbe040431ec5291b22015c2ef81010a520f8617183e08c73015c2ef81010a5614a414a860591a20b7c50045e99846179602b85df0a5200ca2e7c0570b47177c080458d888210d4423457185ba0b94449456d9a6225f2285c2db1229140611382ca8953282429189dc892f0cf425441dd84c20a140ee4057892e140402b87270a16152e2a5851f124d1236100848c8acb0b7440844978aca14ac28f850100ae142c24b45658aca148c28082dd13b91596280899b0a02142c02b454b92a6148c495452790e60b7c480452585ca0b7444a450f8a1e146e43b82df1209143e1728b568a1731c413b8576839f073c260c30d0cd612ca246c7150a2e12343aa84bf098203ba280c5df0006015a265c4bf0f7d125e16e89d888e30b8451043d787ea0f5a237c91705ba271220fc8a905be27121f0c2df13850b3e16d8a0480af015c16782e105b623fc4db82e311250b3e16789c305ba24544db83e0880f0b6c171889480af015c294851b059e1cea18ec46f0bfd0c261ed842a85cf0f8c24b42cf852a0c220b0c5c10b7617dc203415180fa00c20a4c2e3112103be07e80ee810b11fc2da80ed080d01f6609840680af0c2414a831d00ae149c16d852480af0c2402b851704421b3c03e842d05c2052421f84390a160b3c31c8b7b0ff901f618480570a2e088436785db05c2132c2e3814900fa021449b850f083e058437d891917be1404167408585c201f418480570292132c6c587011a6e171c28b82210d9e176c38a85590c0a0214173848316b2054448c8bdf059e17041ed8639088e1ff45a384f30f961092167ca190a5228e20a8c1610df501f6265830900ae145c2ed82210bbe1c54285807d1ad624dc287841f08e2115420a82cf05ce2a9424389190c7a30441cf80ed02a111c62ed82210612145c03e89370a1e107c2384149905a14a4412407d8a160c2402b8d8b0e0234dc2ef8559010a320424189190a96115403e81488a970f8c2b887150f1602ea280c4470a01151e31c8447069a1ff220fc4830836107a280c2210a2e11c66b585b50e2a1e2c120414987b6170428b82210d9e1c542f9863d0a020e445ce8883043901f62d985c108e2161202bc2210bb61c5428b81131a662d241628295126e01f42b882371b3a015c0a4452798322452292c8f50a5223fa18ec2210bb60a7418e450b9a5e293a265ca290a52296a18ec2c7059606a472f43098bbe186c2ee83090a52177c38a851704421b3c18e887505ba1f32245c2e11449118e231847585c20b6c482446393920b7448d40ef81de00c222fc5db04ea09dc424442397c224e2184c423061228044db82df11a10c2621183091295108e211851f0e2a364c4db86e30d3a117c46682df0f2d117e28b845d84421b3a211c52b0bbe1b1443a43f585c20b6c47f43e791fe0b7c43843d787ae270a1f0c2df114d0f7652b8a8314b50f5e16e8914863b0a746c9831d019e0b2a18ecb450dc50c2616e8a0085db25dc17088e685b30f94279409b81360d3215ec11f18ed00ce0198295055b040459a4243865608a622387fc83db11fc3bc410182020a54019405383961c1c17b83d900a5040601981ed0201081607d875912861d120f6c41d180e2e142d98b06820304040f6820504860b6c20e8c071482287457b8483090e286c23a8ae307c6119c41e8228848700cc17f847b083a301c22e85f3185e00fa102c03305fe0ba40f68205163a27545528483090e274c23a83e315c6119c114841d107a301a114c4551b8a10a4211836314250816603847b083a276c2a888dd0b4e16bc2f9803f05de0dfc6b9863f13b208ac69f41ed93c20b6c51441bd813e12040bf41558a9e2f4a080c97705b6258a019c1010066277c16f82dd118224b406ec0fb0e3d00ce01980d990ce0a3c6034033820211fc15e85cb01f6081411482ad05be00cc21681bd12ea2da44d681eb0656027c59f88be806703ec019871f117d00ce179829b0eb203ec153852516d6369406e8b610e061c042b284830db219f469b80d906120f742b6863d17f6) (ReplayFast.packedGroup 6 0xb744b040dd859e037407780330b9617843808d37022e01b416d8a11141e136c50342cf81de0374531811700da29745328353138d045e06e800901ba3952077c0dd05221c7a06ec0dd0066045c16783dd00da03bc036850a81df172c2f087090c2e080407785cb0ac2181430c8cb515a9158610080ef0b96186456f856115a10f7617982cf022e037416d894d05c211d41fb8900859f00cc08b80dd059e01b41ee867507ee101a1eec0ef0402172c2f087090c2e1c0c35685550b9e0f744fb45cf947e32d451d42cf85e6045c06e894d08c60fdc237411781ba14f42a682cf1a6a1c0c35684f50402356408b832b0b6e33f415942cf81ba0a442e784f501de0b3a2e7c0dd0a9a14f427a820101de045c3c8860e89eb0a4417940dd89ea03741f0429b853623ca285c2db05c6101c2b0889c841f083c16d82e3111513d601984f51a6a1c2430b80dd0a1601b414885cf0c0a32d457c450b81ba13d4170850a89eb03741eb806d14aa00cc2e585e10e0234dc52d85670f4a2d42211c5cb07eb13d42d14239966207ee27a8a1681bb03742e580330bc21c0c36c8c1f0b45037606e826b07ea0374036803303f608e421182db13d9108e69a87030dce172c3cf86c305b619f211cca770ac229fa0fdc1fb0b9628e425c85e10e061b643738b6d065608e206ec3f50066172c06e85e10e061b643c6832b16da0f821fac2f300660fd421185cb0bc21c0c37386d9147212e45b6875f065607ac11cc2390e3328ac3098a1887eb1c6401983f50b96178438586350e061b9c36c8b6d0d860cac17082290b46184c3f8888512651c6638c85cb0066178438186e705221b0c19b8a588e3300cc2e585e10522168c38c890d05ba26ea38cc7090c2e1c0c36c861314b215fc2ae8a5a8e2f264c1fb89948c330ad45c680df06561862307c5b70c1d108e69a87030dce1b642e5830188460b8418089208daf0b8464c46c38dae12e43cf86af83d618fe1958238844709cc111460f99962d7a2c0c6e70db223ac3af8b6d0c2607ac195823911d103be10080ee899702f42c0445f897a132a0d9c27308bd009e21881b28033009c00c40ef8e621d640774469805a11a225fc5f71749125e25f84968b2b0f7c4b94581808216022a4c1930d85006600c85488af704bc56e448f8782123a023c087008d11ae097857a820304046d4441d8e662a32180c4b916da1d7c30984f5065607ac11c893085ab0b9443f42398f4208e415c41019b5e256421d88c480db177c03682d5085a20f420289fd15ce16e4235810104d50b56036803305aa1c7c20289fd13460f8419f81eb0b961b5a16ac83d00db177c036830105aa10b40f6878f04d60b8c16f843113810b56180806d00661c7c357826b083a1c9c3718d9307c207ac06f875f0dae1b742ca82d4883b01b419f85cb00da0c04019871f0d5e09ac20e8c4507c2080431f860f07911abe4df875d01f6250c19f8bfb0b960cac3cf83e104021cc2180c06d06022cec33c467f85c60b6c3ec46798fba0b8c1fdc3fb087210d441243fb9052110450c430180da00cc38f830103d6080433f83e0860301b459d826b00661b8c19f85cb0bc21c0c356830107c214cc25e8ceb07bb0cac3bd83fa86031b8c264867884d709ac167c2e30f2903f629986ae80db01b414883d080db26dc4a685df052201b407e82cf02020b6c01987190e2e25e41808a42859f177c1678101886a0402167c5df102a110408040fd80da0a444db894d059e03f44be8a590b9634d43808d3707b903f601989b70e72253407e47398e0617845b585cb130d0b3e0368291136e253401982db0bce1c0c3808d370e7227fc4b58a010b960b3a39cc9b7129a00cc07ec0fd0cf3177c39d40fd80661c6433c871680db26dc0fd894d0bb21da41ed879301fa111c58982ff0ffa0d8c1a68c5d0aae1ce4036473b96ce0402398c759151d1c7e38f88ab05be271a38fc2e305b6225a31fc5330c7d1c664f782db14791c5e4f882db147d19e638b8a430cf225e238bc2db13ea18144b242cf8f4a0f7454182ce849b093413046c58f420936142824c8d7b0cc419788408d3b10d422088508cfb0cc419789e2841f083c45044f39686268a036c5c300da13ca245c363091519e62e585e104bf097c38443dd8f4a0f72093cb4d024d195649e82dd13e1193e16f82e5120918f631e886b05be23e231ec2e5111918e617088ee8c0b15744ad4127958e00ac093420b81220e72077c0fb06ba2fec10580ee8b9f2bec57a8b010ac3159c4ad454b89260742285c50b11fd149e16e82e11389107e22c895c880f101c20f4525959a10e442b452395aa10e442c44a985be2702246cc4d16290aee15d82df05ba2182033c0f703fe07cc03341d185ce0f8c0e88c66891716e415086da81ef0abc15a80f71699019e0338b4d056111c64e68dd111610f9e2b883e6867f0cfc17182db10f90cfe4b082df10fd0bce3c0875b10c62192135c8a305be26f2107c2df137507e61998a348067177c28b803304d6083c30d87b50066083c17981f90a3e19520fcc8bb05be07e2179c033041e177c30d826b0a2e1ed410780330a56148c46b82df0951083e107848c84d700cc135833f05e6152c14784710a3e122a238c03308e112362ef80030b9d0cfe019852b0a460bcc4a982dd09510bce148826b85e6219a0fcc4a90a3e))) (q (q (ReplayFast.packedGroup 6 0xb640334121824232ca169c13504890b3e2f98d730bee169c2d884a71b7e10ac6e2817e856707b4422835e853711ec36a42999ae6300c36d42898df20f22143cba705b200c2129c7dd118e10dc3f3420b829a084a0f4c47f0415040e0f481028253338c0948cb08487090c27684ef1a2d090e66f84eb19d108fe02c834e84730e841e5420b875a0d22103ccd518f2094c66c41e98e1a07a2102c331182e2dba0f4ca9f1559049e11f88c682071afc55440ef8452217c37d402385ba002200fc0ef0046007c41e833e81df008c07782db05c2238a011c0230e3e007c41e810300463972081c023003e049c08182f1181d040e0118a650206298c2e5803303d2178c3848617129a31ac52e41e98046007c6c18a3d1462295c41e83330046172c01980090bc61c0c36c814b8e7a1bfa093c0230066040c531801f1b0628f452884310b962ce42f041038046172c00f80330bbe360c51e8103078e000c5188a57144610d459841038046007c6c18a3d0f32172c0198a51086217840818a31013e20141ea8a4905ce1eea081c5cb0046177c019801f1b0628f452884311662000c52b4023803e07a414d814b0046007c0938103006608142e582ec840b1cdc0f441fb811a022413041e9829607a421183e083d3007c6c1826b0297008c019801f0b96052c41e83d6820707a414c810283d307a400f81030b9600cc2f187030db213cc1f041278e6607ec07a80e9083a0cf409341fb840e155c15981fb0b6e31020fdc2070e660acc54585b7050d07a600f883d0205052e2f187030dce1b6408b4103820600cc2e585e308c6097c42d411789722cf4357875e82070bcc39b8033003e008c2e58d83078e040c2f18703022e293c5238b7f1471045e37385df14821b0a081c2e703f61eea011c01f0046045c081844f039611ec078870702fa31fc0a586070d6a1bea081c1170206172c0198c311922097c2f141038046045c00f844f0b9600cc0e5847b0966120c08185e30e0234dc5498c308207177c0018d830b9633d40818c22822f007c0f48405022e08142e580330bc61c0469b885b197a118a102c73703d3007c41e81170066008c00f833703d107ee2a8808d01121dd20f4c5cb0bc61c0469b87030dce1b6422781cb08f612cc2418a93060207a455d8c1f14e107a62e585e30e061b641f78d0c822f007c41e8023066e172c00f80330bbe045c00185e3089e00cc38186ad0dce07a40fd825f146a290c5268b0f145107ee51f8a2514662c3c52541e98df6124c1f181fb182207a20fdc6fb08c61df42374117866e172c08b8a2f03f628aa08bc023003e0cdc22785cb00660d240818a390ca2287c1968d0882072cf419781028047045c011801f1b060526135843105a60b6c0a44117803e20f4011801f1b06045c2ef8710822f008c00f8d831655008e011801f022e1014102411785e6008e00f883d0522008c2e5803305d9008e00f8239080a0bcc11c85cb003e04740198d830486081c07882b30b6e0a7c2f0899f0e061c24385832b0c1a185c31a82cf0d5a19241278033004604145168a45022e082c14442cf840e03c415985b30aaa16fc5c84023946e28ac50c849f09460df41ce818d006a008a121c5cb006617843808239003e0b3c12181b905aa0f542af84bb129a11ba16acbe5122106e62aa85bf02c9045e0dc8116859f360c1674239803e0b5411c820485ab0bcc11cc01f00660cdc08e85cb0bc21c2c31a87030d5a192436c824f05aa08e45278a1f145e06e6251849f065a0e740c681b917150cde6c1801e85e3072c58d4205806608141f042ed866e11d2174c4b9099e0f4c2af42d58e3228e2169c4a911490a6e20282f28533101400f42058b96178438186d909e5045e2c18a24803f045c00f8839022e0a64417801f085a081214cc117003e10e414c844114f10a6600f8441022e10b40f6800905c2045c511420583da397208bc205022e007c14c880b086a202214cc205022e007c403842d03da1fa2102c01f0882045c169801f085a045c22081ed05d9045e08b82050cf2007a102c205022e007c14c842d03da0b8c17087d68533045c10287db003e10b417281ed0fd9081608b801f085a110421f829b05b63334170820511e9045e2e5801f085a00cc2ef811703da0b542f187011a6e0a641a9800305d210d441d82f1107d0d4e14c82d50b9600cc2f187011a6e007c216811703da0a442d1843505d32144178884c85330b542e580330bc61c0469b85df003e10b408b81ed088210e414c800314f60bc453f42d5803e10b408b81ed07f5045e00f82d505d2045c1a986110fe50d4e17082d4822f172c01985e30e0234dc2ef835305c2045c3fc80030ffe0bc440141178066045a1a9c2e119361fda174c01f0882301a16ac29b0efd0b3e427890e8537007c22085df0b9600cc14c80030bc6172c3808d37144a0ba45418a288533007c22085a284870a6414d411784862cf206ec2ff17d5007e06e801f059e00cc2f387011a6e045c03689ab136226044d9891312dd045e06e8b37003f0b3c08b806d01ba00cc64f8d0b0e12185c16a871705b625b44b8855b003d0b564c18cab130d0b3e06e8291067d045e06e81170dae0b54472411781ba00cc08b8291059e253431c83f718e626ba167c03301ba045c2b685e70e0612e42d182e10b01045e06e80ef91ca) (ReplayFast.packedGroup 6 0xad64d2843b13310ace29484c90b450ac652f87090c2e32ac44c42af85ca0024669851a81e30cc407842ad86660fe2150c7090c2e31aa132c28b094202ea08acc870229080e01482ce80d30f7c03441ad8be635cc101803f0f8617dc0d6840f04ea099426087150b66106c2d383051b6a0b2a041c19301050a7e5b68bb116090a6e2fe825d02fe060c0688cae82971b640a54281887a10ec24f832f0c26121c1cd838b06f5052e199814a84d70ccc26a41018bbe251c172810082070ca421a8102848b000c1e6415582aa0022093c1270011088e00e82ba843f000c1e4420f803a0bca102c73707990556172815484030b7c47d41ff803a143a0f9c48d1956225a0e8c2dd111d055616e8896829321a416f88f6824f24f46698940822b267443741119956002207ac69d14fe10e441f40f1886a0412075c31b01d503a607480f5006103ae0ef86ee816b2adc5598433108502ce240892280cf0154126401d803a175439f8320803b00744db806680db1a9c18d84c680cf004c033801300da26dc00f407d80622a84067842480db01b4393807c80db004c036807d137e004c05980b5078e052403e80b3016a153c02b829d0bbe27f415782fb17a60acc1198c34816b01f44df807d00ae0a7400985c3016a07ac0f989fd1b26037c10f83e108e209ac0a484070e3e083c21c80eb0ace0ccc33f86e9105503ae2cc83270df5030e014834f018502d6371807c816701f44df801300da01f400980b3016a177414e85c31b260abc06f81eb03e603ac08882f10cea03c420341118b1a14942e38a81106e2c3453a40f18e421d3c16140eb8b320c9c37d8148816b27f403e40b3802601b403e829d055e07ac02b8013177e1b6433a83e10c16101a03ec013003d01c623b8ae500fa19c2033c0b3101d014e29e890a803b02d400e83c7002602d439f805304020ab400f879b16760bfc1a4832d19fd014e05a847b003a0abc2d9873515e616b46c680130b86007c3cd83d905ee16e417f8053022a0e4c1be833f055e16e42e185b30b5a363414f85b715e6004c00f8349055a29bc03386a900e1019e29b83d51a4a0d8c38a8066803b02d439f801d0ae6004c00f82ff066d01c6038822281670b7c17189ca803b004c00e8ae9055e0ac40ff80eb01e2044403380b3052d0446014836305cd03c600e82b101d60abc0ff81f31b422ba42ec80b50e7e11ec009823301e200a404480b316aa044427d801f024d044639f82d30b6a15dc08840f185fe0b5400f879b05dd00762ec80b50b72045407880b50bb216e408a8205053e1cfc00981d100ce007403887470a0e007c0aa41d1816a17642dc8115040a129437886ce822b11ec08a86fb0926019c18f8bdb03a1081605a80f1002602d439f8533055a145c59d847b048a019c64180df003e1f443d8872f0f9210dc1024245848a02d439f8533053e16dc2dc85d908f60d8c1808111056a0b4c1e686c5050237140bf86b50762331a122c5b90bb202d427d82450a96124c5ed4245848a03c6078844f113d091615085b90bb21b6c1228281894e10aa122c2a10172046a00ec29f0b7211ec0338015011200741228b5482ab1c54047808d05fe1f443cd8544824f023417f87d10e921e243ea87d30f362c8205ac12700ce004c62480b4824f0f44148801307a20a0400182ad02aa049c00f879b05fe129416c838d1a56147414d42819b1a0a042d68d1285032e7c6c6828105f5049e1e8801305fe170c1a98481024e0c641ce412787a20d4c240802f0522004c0aa824b003e0d7c29e8541055a14dc17f85c30f1a0b6409383d70662301435443d795b22b4c2b38ae0824f349c67d8331024d0d4e01783d10522004c0aa824b06be14f42a082ad0a6e0bfc2e18353063207a41cec03f0d510e36203871f0ace27344704353803e0bfc3c682d906a6349c67b8a15080e159c38f435f8026150400f879a824f2b6409389f286530e745d58ace850316b4573415580260bfc1408329007e0f2c24080b500ce05541af40b58f0e02d21afc3630ae50ca6047831f00cd0a0600982ff07960a0401f815500260bfc140803f079612045e98573075e0d7c57380f10b7216dc641832900cd0d7e00980b500ce130c663428187960a041af8c650b4e36321afc08f00ce0f2c1408291071a00b4240835f01e21ad4035435f80260f2c0478067003e0c643c6879b0502153c17f8455108a302c5e942818026023c033801f071a00b42bb857301720a041ee83d70a72174c1af43d780260bfc3cd83d717a50f766be848107561d2c6ea806a87af16cc2f682ef04660aba1eac78d06520cb403387151a490f4e13b8296843f0f84135871f09a6083a0e2c1c5043e18c21cecadf16e62b6a196c353065a2b2a1bec01f05b10d7e2618d73192d088e1118236865b0cb41988ab886a70cbc1988ab2867f231c16f89f2863b17cc18e43378f36251468243018b5a122a17dc78508a90bc6616852285db1a1c3e1842a85cf087464984a4859f0b9c05d429b94160b7c46c40718d1a354402582b48027004c038822f0dc501c60098071045e268a038c4a100ce006c6a8801380e2004c112c8db05f20bec1764071802607340ea844f053616cc1578225059e01c214dc01311b6170c6bc829b08a6004c46d827505db1d5c05d42b388aa0aca16cc8d305be280a16ac5c30a86)) (q (ReplayFast.packedGroup 6 0x359c0a281391992313c65880c100760f4401280750c3a37ac3418cc102e21b52012c3d1005602dc22a8145189e008466e8bc5178e0ddc5cc8ce6804300ac0128021079500960a281ae804300ac01280e719be02dc5e383af01a236cc65880211ace3322010cc4f002e0ec463c839f19c2046c1b883bb062a02f4010839700c60d8436981890c3a0d5c6f586370cae042c1c480cb019a174425d8569042d03462288bd31bc5018e62780bd006a005c262402b816e007467183d1173e237a012c0e719be02dc00b802b004a00b406a80cf01a235dc6588cc1031e1a0c53381e10cca018c67184270baa2114074894701a6313c0a08cc9076231e405f82e10369034e311801706de1c8c0944063819e32c40688cc1002e1a0c3258e27016e35dc1cb806301a611546b381451992313c06083b10dee31e2069cbc5178e11442ea866101a6135c26c823681cf02dc02c8317076e039c38a83d11ada14bc67340e7816e01641db8317178a2f1c09580e709b235c406940e781ce198405b8059076e040c26b8236820701641db83170696154c5e28bc701a6137c27e891f19d2104c2ea8ce30006040c4a2412b816e01641db83170696097c1e84129876231e205bc0b70795048e2c88236823f04dc0d7411d86de046e0ed8722816f2f1c08f406f8d6e339a00bcbc7023a01bc6648017189e02dc6718129025e323409a811b1b1e21141e5811f8d220f4208dc01d178e01bc66480b7002e313c0948ce3025e323409a85dd023a033c5e28d5f00e205ac12a84ab19ca330408f8c79006a02f45fa8de319ba0bc467082b5071d01c625784ab04520f6c1d78421079a1cd403840b780de33242588bc5178e046c0ba80b6823701bc66484b1178a2f1c5e6806f1992047405a401780de332408e81af002e214c05ac4b100ef01dc396845480ef12c41e882fb1b1a16ac5fd401780de332405a8ce3023a06bc66e81c300ee32344fc8123196221546a8868d002e006c00e8cd5023604ac6a987b7046a06ca095cce307e2337c1b382ab124102d608e812b023a06bc66e80df12ea04b424080b50472338205acce3023e31e408e83990f8e26d405a412d823a06bc06f8ce3024632c44ba811f030237146c78844823f047c1da806f199205dc092cbc5178e17fa08fc3cb00de33240b98c8d023a12c4671812f0426313a037c11d00de313c0928cb1023e04aa092c12519ce01bc11a8c4e824b04740928dc50346022c0378c4f00ae04b420a81af0822337c66e829f06d21b0434a868d0b3e335433984cd048614b2096c11d00de313c671812d02571984646412580de313c08e81250362084c0bd412580de313c03bc11d0cc101be0d8806f02620494671841500de06c40988ce303fa0a7c66f812b191a049406780c1023a007416c8cdd0e8200ec03b86c081ff007407f432f883632c2196ce110cbd0c965bb82c886430dd41bc836f19ba339c48f8cde83fb104409241dd881e33920e4c4650c0d02a611a81e280d715542df8481013e01ac3b78d4b039202a42d784bf03fa0c82035c06b013e15540fe853f03b901ae03581cb00060f42035c09f09020cb400e832f005a006c19e8b17057212c419286a300d50cbe19685550b7e357c6ee8b58865b0f4424080030f8a14ec2d78ca08653282c16e801d12a90c862df84890bea16ea182c79b02aa1e92180c1af029a015404481af076219b407380f30692203465042f38c5e0b9413e42f186260e645618d2d01290bbe1e582e785ee0f3216cc4011bc50b563fc88030a321ffa0b1c35505aa08d4115822f0486335c67381631a450b5663084eb09e2317c1168c4e859f031c162c4590a910b0e0198cd281db019404383bb1c29021626485e502aa176c042406780b6019a042c1550a6e021407682c507b62fec07c845d0a6e17044c285f505850b160aa82210a6e0b14042850d0a6e055411080851bd211fc2e084c90ce2013c175858481db00740764085803a0214076c29509921b1a042c5b508fe03b4205832b010a10b425a8b74858b153c29b82c397fe1bb215ac3a10f050ace0c18c9d030100e601c8b70855f196428a429f99be0f04672429b87ca1264215410d8bba043212dc25b1726241a12fc54d0a7a31541a284970061096e16d82dd12390436152810c847711fc07c823b17f5096612c887905be241a12cc2e5113508fe1108c2a83eb2ea400441c98b6616943b7412788f6236c0e681270536237412c8e4102fd030e110844f02260b146a0849511da1c7200ac015018502761a7823f0139055600f8101803a0402093c5c304b60c72080c2b3059e04042e0812709d2155c14983d1039a097c0fa412782020b3c09381c902aa153c3488d4911060ac20aac127039a0f42093c1010b820b3c0938155075e0ec425f8d7882ab0404114812782020b3c14f81271b06097c3488d510585049e0aa8126853f04041678d8304be0abc195829f0d220ac66a881e2853f0a7c6a18126855f0a5464f82cf0902040437581550bc1097e07c809c82ab055424682af04be2d6a14fcbb116da0a7c15788d4824f297c2f385e30b960ad2080c28f024e040414a850f02aa179c30a855d09190806100886c824f0a3c16a812705ca0b7444b82b11139049e26482d511e200241fa812685ab0f1c16742d38d4e2d3c3e742cf852a0f32161c53705d5) (ReplayFast.packedGroup 6 0x2f3c1e3839518a221140e28c2102aa29f45628375093a313c09d8cc8826f115c0008c8d002e106c2328cb11982063c29840e3863e35d407183cc82672f141d2812f9aea0c7c3ef80e3879609b418e407399c201cc1e58bc5178e0ad2039c49b19c600046468c4f006e005c03986230aea217c5948cdc8123076c03a407b849e02446e9820680a70004646803d002e014c0718ce70b2208d41e48c4f072e01ba029c091040e000409785910b1e0f1c11b8afd00f6013c0298348825f09c41278c33052d038e006809101c6081c138824f0491038e0068ce907a20a4414680e304d2092466c40e399aa0004646803d05220a341248cd901c613240f7885f0de9038e5e28bc703d21b52006c00d045e313a02dc3ad0a25003638a8001191a00f400b80bd00de1c8c32e83970c3a187c311824f1bbe37042b7800d1982031c35c80e307da0a9c10a81330ce6162c1e983cf030a0c1c0e381b519910036127805b0002323400b812f19d204cc3388cdf06b60c3c006867b06a104ce674851709b2217c670813319be35ac6ab4133862a0d6a097c0170b1609dc1e983cf15de0c1c24d8133199104b618c87ad1ae904ae3168a67007700046468017082a00ea08fc12b0002047a095c3a713f60b4c22480030fbd046e08d839f011e04a604b8cc8823f1b2c4fd411b873e3042085c0810002323400b80c5032e1c1433782630c962bbc713872b1991040e65880ff80023234062803d002e0b2432581e11b820bcc07140a1800232341d280d518f218b43178e27010202fc31d8a670ade03fc1e881031982028420a80e8820702fc0008c8d01fe005c35c83ed0d0632c409f82fa8143000464680a1082203a61648cb08143337c0328001191a005c672829f031a39b433782631962068c5b2408f99be2f145e380e90206313c2bc83cd079633940478c7900920bdc0504103818203cc311856f079603fe00b849b094e06dc0c68ce481e700044a48c8c81d306c400083cb095a05f2065c001191a031c00b8ce301961a6c62780e7819a337206ac001191a0e5c1d2872b18f1034e5b28001191a196c13c81bb04ea0b5a066c319009e1ef2065c001191a0324060857d0af6339466e841b1a9e337c22b836f0c8903260c38001191a031c65880c9189e03040b3857b0cb633740ae84571a9d03260d88001085a05346588c8d018e005c0d78cdd0d3602de3588640811f126c04780b7199212c40cd80c903322a7466d40c999c6023c3398a9d19d2336c300848f10be337205bc081078201940008c8d002e063405f869f036e098c3328b6514ce068c3378cb08107000464680c70782005c2a484571a9e3374028c6670083334434d403b8d0232c201ac0c708b20572010c03b1195000601a8cdd000231e40b98cc902de33040c3802108f6126c00b8bc5178e0104627803b018206dc3328621177201d467383750d52338c1e683b50df101060008c7902de33040288021178a2f1c6a881371962010417380a08083032424d8bc5178e0e941da8ce11aba339422c83bd0a9100d60008c7900422f145e383b105ce19b2000c0b71982020c6648001189e010466e8059004211ec5e28bc7006a338c20086f9075e032a01ac08b017a126c00b8035019a337c1b787230c4615bc0db857d0316033e672866b19b5033639f82450ce100d601a80bd178a2f1c1cb83af012a35743178ce50ade15f205bc0830122008423d838281070004627804119ba00840b58cc104aa072c05e805f0936005c2558d4f19ca3384041845904c61c943db40018082337408f8cb1002e008424d80b70282332437086631c4e19945338189035e03cc23d8bc7020e000404a839701970d2439a83cc816f02fc66481cb035d010602080bd017e313c0a08cc88083008405b8ce3019632c442980410936005c62784b119921b8433286630c42389c5dc809519ce0e5c5a540cb816e338c020802108f6126c00b8bc5178e10446728853189e12c4664818d036e199433186211c4e2ee404a8ce7072e0bd205bc32b004202dc65880cb019a033c62740cd998210b402080210936005c1ba806f09961c8c1cb8ce10c4615bc2908cc9095604d42ee8c9504aa35d421040cb816e32c4195802102d633240658cdf06ce0c440668397073233840678c4f0eee3394068c4650725033e1148024819b010400b806f0c66313c1f68024819705ac66480b719620104010849b002e032c1cb80950c5e15bc0db818d08363392065c16b1992022c02080210936005c06680950c5218bc31b856f036e02b40c6818b19ca336c5c0827b04fe338437a88ae816f008421681d50082032c349862f016e025466f8397019b0e646088ce08197008424d801703c215bc34186e1198205ac66440b786220d9c020849b002e199c1ac8ce5015a0f0c2558ce919921bf4127893e80df1c8c05e86de8097098c05d402b9bbe37ac1ac800d020d0096067804b026e03fa010c0b700560084664814305f60f42010c1b1004a00ac5e38853189e0304037802102f20f4433b86a4804301bc0108cdd0056214c627803b004a005c63c874b00c60254316862117721c8c673874107a214d41e58a1309020ee2037c02119ba00ac4298c4f0076005c5e28bc702e205bc63c8063012a18b43108bb900dd018e1cb83ca804b00ac0108cdd016e005c5e28bc708aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3a2005c007031a005c5e28bc7093a002c0db80bf001a31e2005cbc70cc6389c0058bc5001b0ec4177866c801706c4000842d191a001c0c6849d0016313c0d7814d18f205ec04581a3008208cc0068ce680830004646827d0ce6014a005c037119638d43dc4007836200146708001191a33940208ce3000e0eec1df8cdf19d2018c0058c4f006e232c30e8deb083603a2005c1b119ca01040028ce1000e0eec66f80010016337420d8001191a338c1f881b1000a338400b8cb1029a0314109807318f1018e67180010642313c0058cdd06e6339c1b5841b003605346a8400b837e06ba003c00719d20104671800b0642313c67281b10002018c66e81af029a106c66f807b86da01be11a8ce680c7001c674804119c6002c1908c4f19ca0d9c66f806f18f2106c081400b800e33a40318cdb031601046718ce5000a33840438001191a01ec62780370182232c041861f0c46099c713856f001e002c0d38c791982095c2bd866d19b901ee0038ce900c6336c0208ce319ca06c40028ce100023234047809500f6099c007822f034e06ac66a8cc1029a031c11a81af19ce337426683130d660ce42f58646812b33940328cdf00c20cba047cce5008206c400080bf18f2022433981ab041501ee0038ce900c6336c0c5800519c2021c00b869f09361412005c18b0002323400b827d036a093c183893e800f018c66d818b0082338c67281b1000a33840438001191a1564137800719ba002c63c803d017e01ec0418c4f035e053420d8cdf062a058c1f5408380be020a03dc001191a002c63c80bf00c6336c137818b0082338c672800519c2021c03d8c4f00be0dbc70a8cdf02ce0cba03dc00b18f2000464680bf000e33740318cdb04de062c0208ce319ca06c40028ce1010e013c6a8814d0836337c032836d1cda339c713823300f609f2041cdab1195002e0038cdd19ca2f145e3866d076219346ae83ca800f018c66d826f03160104671800519c2021c0008c8d002e0fc40108c4f0016001c0328cdf00e601bc63c407387320e1a005c00519c2021c0208ce300c6336c0c5826f0042313c0008c8d00160d9c66f806f18f202fc1cc84ff1cd901be0208ce5036200040df82128017001467080870082338c0318cdb031609bc0108c4f000232341f8832b19ca002c05f8c79009208d43458ce7045e0ecc66a8491081a1d8a005c00519c2021c0c5826f0042313c1898001191a0fc402280171c2a39b431d86891c3a0cd41cb839918f2012463f824f0d36002c5a988c919b1008602f8375018236ac0104063800233940d8866b011602240bd4041808233942078cdf094e0f440318cdd06d21644673406399ca129c1e583d10082103c66f83ad076231e403181af027e040a031cbc5178e313c1b886a919cd0106672840f19be00146708001191a104432f8083196100160028041012a0772020c07318f2018c6648001191a010466e8045000a005c04783970142313c3a0806e812b018c664818d00e631e40008c8d017e001400b8415007632c432583251c4e126c06a83ca80e7028c03940839ade0b22039c063199200145e2812f011d018e002806318f20e9404b4063808200140008063028e02d2031cc4f017a0004646804119ba01140028017096201cc3a0806300dd01ce0008c8d008233740228005012e103c1cb8ce50256025202ecb250ca61a5c360404182360016000800518f201cc0248083008233741d3812c8083020c18f804119820174672819300023234063800518f2338c00b869b0c8205640ae845707fd020e02e8ce519c6337c0008c8d00823304063800518f2005c028811f19b901ce02e8ce5008233040028c7919c60dfc5e28bc7189e01cc0608cc9074a04cc66f817701061b544af405d80ba001463c80a387560ea4092405d98ea33742308001191a010466080c7000a31e46718017178a2f1c34d864102b201746648177072611a4236845702ba028c0c7819108d632c466d8c4f057e086202ec001191a338c0208cc1018e005c34d863b01a606ac0644041800a31e40208ce5074a338c0b68cc9072212740008c8d002e0c3c18c831f19ba337c1f88367014d01061d280d0800b338c0008c8d007a001466480bf01c633940208cc108ca353c66e83f1039232c415e849b06c901060028cc901c633940008c8d19c6031c0c380c90356034c31d86b3019633743318d4f1bc22cb2002c37f0282338c0008c8d002e00140208cdd07e2017407e8cb1015a330405b86b8815b379418f8d7101b62174212404180020332002c00101ce337c67180811962000464680c5002e0d9c09b804119ca00145c38d6319ce0f0c2c38ce88103338c0008c8d002e04ec6a8804f19ba25d43b9400599be0c440008c8d07e2019401e8081002e031409b8ce5034201045c38005015a090c33786ab001e192c3298cd90ad617bc0eb8339185a111209bc6991ade199a07ec13b19c600046468017178a2f1c5098d510d1a106402780fd09c2102466e884507e220cc42386bd0746357a071c37f02820004646803d19c6005c5e280bf031a127435d81b7072e03343328cdd1c22199c0718cde80bb00046468ce3178e2f14071839f19ba0fc41d18397063e35c4509801707c604dc672895102720f4424d8d5f00ba33220a0cc4f017a01ca09ccce5000232346718cdd07e2) (ReplayFast.packedGroup 6 0xdc00b81970cde2ccc3254011801e313c0058007199200146708001191a2f145e38ce7002232c40068c79017a00641bc8ce3081e025c6728397077a065c01d810b0c9633046f080348033000464680c519ce1c540078c4f002e1c8c30e8deb020e06540cb80ce8023002c6ab8ce70e2a003c62780071992067420d8415008217c4008867319b633946748d6b0c0212f42d48aaf02aa2a6a008cce70e2a001c54e8cc8801f001c6648001001e12c40a3838500ed003e0058007199200045e28bc7001e355c02781af062e176409d86cb06960edc1d7845f0a66339c2868c550e2a0a1c3f181a116c6358a007c001191a338c66e83f1000a33841898045000e332400b8bc5178e003c09d81cb19620f2c1e880c5072e12042a780e50772191c10d85eb19ce0dcc19a400f800225d46468ce319ba0fc4005800519c2005c6a8885504261a34419801b18f203dc6b683990fe6138442082b905ca094a005c0071992000466f800b001e020409d81af0169003e5e28bc7189e003c3a0805b000e3324627800f19be0dbc671837119ce12c42c883c8801f00046468037000a338466f80171061002e0058001191a32c4062800519c2337c18a83bb00ca001c66480870032192c5a08e270e260e240078ce508b233040b68c79007a0264272824f03a608f41258cd8801f337c0028ce11962002c00c864b16821c4c22b8de10022001c66481a1001e33640008c8d018a010c66086c90056336c0e687c28087001c664808b021d00ae0038cc90342003c66c8001191a03143648cdb05060c0a008ccdf000a338418a83bb1962002c01583610032192c6e080110002323406280170486339c1198cd500861b9200cc00519c2337c658800b00560c541dd83610022000464680c500ca021c00b8109164a1a0c0ca82b719ca330466d808b04fe090c673823319aa010c00c83890d42139c0eb876119b10066045827f000a0062015c001191a03140028ce1062a0eec00b868f0d262d040f0838902122c943418195056e33946608cdb011609fc00cc7610de900466588cdf000a33840008c8d002e313c01b80110032197a008c011000232346278037001632c4062800519c2337c18a83bb00ca001c6648087002e0dbc1b88ce319ce05a4674802119ca065c59286ab0c96194c0e98b410d2e0e241b086f50ad21c1405e8c7904ae092a010c00719922f145e38b2f1792358a008c001191a313c658800519c2337c1dd801700423372005c001191a32c40028ce119be0eec00b800b19ba0e6463c8011189e00863a080450d820066349869703c2189c581866e8023000464680c5000a33841dd80071992005c024816d1ad23304671818f06ce1a6c015864080170e5c66f80071992002c63c8011189e0e145978428802300146708017002204746714011800e04a2005c397000e33245e28bc702ee015434586d51abe0f22003c02100163374003800519c20004646801118f20e64395862d1c4e299c028803b19bd004601080190016001c0c6800519c20004646801119be011c076805314ce01343a04011804200640028ce1001633741898001191a011400383bd031a021c20a803b1962078403080c5015e00440608c4f00960124146859a80a70064003818d000a3384023832d01d9014600c800519c2001c1de818d010e01940238e6c809b171407440478042002c66e800519c2001c1de8001191a005c05f80c118f2313c2e282351962339c062836900b90086671800b19ba00146708001191a0fc40038087077a063400c8021189e25d4023837300dd011e0038ce3093a120c0d88aeb14e500660528001191a002c66e8045000a338400b80191962011c627804d082a337c3a08090809b313c66e800703620004646801719c6054c24e83f106ea20d44fc8832808f00646588007090600140008c8d008e031c66084670c0d011e1178cd5015602940058cdd000e06340028ce1002e013466c826903ae33a402385050ade126c0db404d803232c4131800b19ba001c0028ce10002323400b808d009a33a41378cdb0352196466f805119c6171463c82350732339c395870f078901360028ce1000e0ef433985050346126c1628cc0803302ac131800519c2002c66e8313000232340228007031a021c00b80c505921aac00c8c4f01fe31e4025c1d3045e33540eb8cd904ae091a00cc1e10c4603ca005c00b1962000464682c914ce199400b8019014a1b8424d80ff18f20ec41e54019800e002c6588001191a03140028ce1077a06340d88087002e2f145e38705017e030463c8c4f046a01241d8866d06021a2c14882888017002c62780191982068c04580c10002323401b800519c2001c1de818d010e005c0258dd880830de41b88ce3082a337a00ccc4f000232340028ce1083e001a005c00519c2001c1de8001191a06bc09f8ce3093a002c1678cc0801706bc0278bc5178e022c06b800b19be0c5c6ab8d710062360c20c804d0e520062005c1af027e338c03d800b19c60104660808b00a6068c02f8887189d017e0028ce1000e0004646801700be00dc06080750c3a012c28440538002323400b8cb100a6313c01b80c100ea18746f582c880a7002c671804f035e040c63c83b1089601fc228821f069101060058ce3000e00146708001191a11643228643189e196c0d78a67027e)) (q (ReplayFast.packedGroup 6 0xae41e5402b8d1a078a014c02912060f6c00b85c100521b4400c8547079500a601083db0bee311c0158031005200b40f18233044e0872018c5af0bba2d6401d8031109500ee2f985af0bba2d643e1830900630b040f182330a2100ae1b18027005621540f1402b80422d642f980170bba00ac3e18031082a14040f1403187b600842fb8c470b5e005c2ee816103e201f2015c3db088e125413a80ba804f005c38d88cf004e06b438d83db0b82140c69940278e3617043e08d6d0bee055a010cd83051e009c00c801700421da41ed85c1005617d42fe85570da2102c1a68055056500ae0108769005611f414883c8805717040158213080500ae010802b004e1da42e085ff04c216bc73485051ad500ae054802b0bfa155c147802107b6102c00b80270b821b4400c834d00aa1da4159402b804e005c1ed85c10da2008400c81fb00560984018803781362fea018c017154613e42ee83db0b821ebc0ec810d09ed00ae0138017154613e41ed85c10b9a138c166402780322df401580311206008400c8b7d004d00c601083db17f6008400c8b7d002e00dc013c031004d00de2ee85c100da2a8a013c3db0bee0bac0d7840a8043006400b85dd07b6170401085f50aae1544551803703ca00ec263831b004d00ee11080378042155c2a8801907b6005c2fa85c1006e1b442a383c8806f00640108b7d0aa203e458540318522186a010c0f91aa2078c376401988fe0d1c2d78209129a17dc3e082b0802f16dc00b84b716fa360c01d80f905460a9414e80210cd200c4148828f050a080c2d983db08fe00ec07c82a3054a0a7401086690062006412e86ec80330a740bf801906c6186c12d846310b600dc637852703e900ee00b872c80570a442a1402784520f2200bc2a5002e02240158027054600c419d83ca8057009c15182a5002e0224018833b0b661704173401780420f6c00b8447092a03bc58c401780560a8c1528291053a0f241ed847d0aae005c1a0824d0e9a0f42015c02108020ff40c1402780420a8c02c805500ce17f40c140218b6617742e08021088e11dc03885fe804300842a885b312060f3a010c5b30dd9006615287a312f635f2005c3430b2e0ab2003c00900661d7a001c8210066208c00587090c2e000c40f8cab1039000e00380031031002e4118a5f1041001e00e88210016208c0038a5f0e061b6438085c70042204c0a5881508fe20740158019055200ec22382e8804320840058823000e0b943ec8a5f0e061b9c36c85c7022e2072005c5290015006e02b85e28033008441080070036207c655845b0de6205c36c80190372206425c84cf02960cac6368814803700844108007004e206400d854d15fe1d0c40a8d9712fe205a013c02110420b943ec855112fe205c2438381042230fc40a8c271035008602480210526011c37380430db2171c0198021022e1d7c0f584b9099e0cac3bf835d008a009c40a82db1051011640982db104d008602386d90066010c3af81eb02aa00843ec82dd0dc6001a021c049004200cc02587e50b7e15340b280430089012e0258205003a001c16e88188097007400382dd00d62062024c01d000e0b0c16e881e808f171c0198bc0808b1f6424d8c430f6610b416e81ed000d010e24387e105be205a005c5650015010602b8a5e807b179c4338b9b0c7900ee00e88fd0076007447e828f15d900ee17089c0806f158c28f8c6e806b0b74005402b8ebe0b7440e402185ca002a00cc00705ca1f62005c01d000f00640f3800b000e0f240108801089a00ac3fc80211002200c3f9800b0fe20ccc00387ff0a3200d2015c0190a7e1212005c0190fe6002c3fc87ef0056001c3ff8803177a1574004400b80d6002a003c0410042200401b80068033008440040078fe600243fb85bd1006001c3f780190fe200ec1f9854d02ca1fd2003c007007a1fe2003c00900861fd400381b90fad010e3fb842f090e010c3fc8c510ff61b3430140198fe6200c02287f7065600643fa84871985006602180190ff1010e0108801007a15043a1403d8042010c400403b8fe200f4020803b0ff501162168021173e2002021c4c90fe61fbc1988c690ff61e1416a40418042079c400403d804220042e980211b1a200201dc7f90fde1fcc199843d0dba18ac31a80370fee10bc312849f020a0dfc24184670fe900de010815b100100d627087fa80431dfc01082950ffd00be161800880571cfc3fb40218fde00842958a5f100500863848617004200242ae8802804314ac2bf401b8a76000a00cc4730be61cd200bc06902a100460358204801f00240198b3c801b118c327828f10ed002e3eb800785be1faa002c02f00360832000c00f189e001c664800d19ba00041bb837519ce338c2588608800300446728001191a003c62780370016005c0028079007500160068cdd000e33240008c8d002e338c4ba83f1106600141cb81cb0795001600b8001001a323466e8ce307e2003c0028ce1002233941898c4f006e001c66483350d0a17ac31b862715861c8c660816d18f100460068cdd001e313c0058001191a005c20d840f082e053c671840907e20dd4419400d80222d2c5e38bc5001600440038cc900020e5c1d7800d1962105436584dd0032357c1e84019801e048a006cbc7178a003463c8011003200846724019801e313c05e8001191a) (ReplayFast.packedGroup 5 0x142ce85a50595008600282210001001601580010b7e170401b803b000a08b45938bfd0e2a2834010836307a200d41e681c706ee02745f64021800a08b45fe803b164e2fbc1b88034800b00ac1328037005602c400280b1007600ac145803d0042126c0e38bfd04622ed4593830d1742385c01c40218b7a008201ec001006e168428b80b91ad500ee01580370b7a08d45fe803b0cc200841098c3280771c54002c00507a100de14a802b8b8613d401585bf0b7a00ec1918036807700ac01d82fd1706067c0d281bd079900ee01585bf0b7a00da015c02b023200042d2823e805716742d2802b04ea09cc163402b805600042fd85a50b82170c1108d331aaa0902015c001044200562fd85bf0b8217e40158015079900ae2d0859d0ce60aba000c5bf0b7a00042a180010b7e16f430d8bfc800b17ec22781ce8003001411a82910b7e170c14a80010bd22ff2000c03b052a16f4194829100022ff4276893f180100962e08025082a00aa002c59100760a4401a85bf0b82170c11b8bfd164e00141bb83711ada2e5c683403b845608b401a8b2717fa0ddc1b88bed1aae2fba01bc30517d100d601a8037003a2c7a01bc2a701b100d6147801310cd006e15080178036015c52f801d002e123200dc0370036172402b8a5f006a2984170803a806b00dc02b85e714be00d406180f48077015c00e8956806f00d402b85e7085a075201ac0570bce297c529402b80562fda018ca5b03f2290a016c20105ca0742015c0e116b9000e01a8002804f08940134029803a2de2013c01d004e0b9416f8908804f00a40138101049e26fc08a802b00821c2c31a87090c1a1c0c32486d905ca015c12782df02920a0447a402b804e040402087011a6e0b94014824f137e045401582df11f6320400482510ace2414042813c8057009c08082e5005226fc2eb800d04a20022014c01d0052093c02b81150c7a10c401e40298bbe040412782e3148200746188c1b184a171c2948b9b0bc1009e00e875a8043170422a884517ed006623f802707b600840c0809f1b0608ec6a8876903c60062013c029004e170423c402982be009e0f380211b06005c1ed8027088e1004014801f0f360372014c5f30b4e00a4176803f072606f405981c1026a0a6a014c5f31ae600b2013c5f30b4e2c4c14c803f0d0e06b4212402183ce008407d8017051e007c12d4021851e360c00b8dc50042005c00f847f1a36360c3b482ff0f362fac5848027013e0aca013c01705fe0f6c5fd824f069a00dc0278c7d0242024a010c7690b2a0f2a00cc15f0791005e01480270042006400b85dd07b617040158aa303be03ac1938229005b))) (q (q (ReplayFast.packedGroup 4 0x8c0f582dd000e09ac6c980df004207dc542829d00ae005c38186d903d6134425a86ad157e1ea400d8abd0bb6007c0028929024e2ad2011c6e30045009e00a80170e061b6460f8034802b007400080170e12185c02b8655002a005c384861700ae000400e865505ba27d465589ee8003009c00b87030d5a00d4000800501e200a2000c0010041009e1498020804b009c010802505ba00aa012c155002e1c0c37384b90042015c36c875f03d60092015c28f1c91009e00e8155002e1c0c36c800703d61b9c00480210972015c012c63f16d900860108295041d00860108025003a2d6a012c021004a00ac44b4025841e00840808057002e1c2430b857f004a1574013402b85ba0092013c2dd11390096107801d004221ec0048101002e1c2430b8057195500861078027020100062a8800102c9007e00083e8802b04444a040138026007401982230b960b742f182e50e12185c0f9401383fe1cdc00f801302020a3c1f34005802a001400e8bf1122100565f38005851e00740164003803a253a000c59d0b4a001401082c7006e008400085a10b3a000c5938025046a1442001c00500560c2c01b8113004200042d0859d0006105400a851080072e842de8bf70262000a00ac02b000a0be401b8119004200042d08415181a162400a40378042) (ReplayFast.packedGroup 3 0x1c39b88fe800f007400082db122a004416f8864800b002417288968003000400c80208003055400a80170e061ab436c80570002002c199834304d6037c2c982ab1b26003a000c0050002009400b87090c2e015c4f289e7195627a2002c0150002005c3808d370e061b9c0128005000e171c00d801f05b628cc54182d10885007e16d8a308037005c38180570666052c00e800e800f001400382db14c9001e002802500ae005c38186d909922db416d8030800b009400a8005002e1c0c36c8057000e1d7c1f781eb0dc60b7449a4007802e1c0c36c805700462b040f5826a800b00940008015002e1c0c36c8057004e)) (q (ReplayFast.packedGroup 2 0x96a001c25900030014008800305c20b7400089c3051e001600282b70026000a002c01d000a015c15d40058446005c00182dd003a001400487090c2e001c39b8cab0a1d002600e848c800f000c000857080070074003800300221232003c0070011000e00380010006002600e802f0019001e14a801d0002) (ReplayFast.packedGroup 1 0x1000a000c1e840018f0a0002002c9b50001000e2268001803a000c00e828f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25822 : (runProg 6 (evenMask 217) (s25822,get4 s25822 0) p25822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h88 h92 h93 h100 h103 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u88 (R u71 Z370 71) 88) 104)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s25822 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R Z5574 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2177,(R (R Z6566 u28 28) u92 92),Z2177,Z2177⟩,Z3231⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5210 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5681 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z6997 u28 28) u92 92),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3610⟩,⟨⟨Z493,(R Z5335 u93 93),Z493,Z493⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5861 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2651,(R (R Z7734 u28 28) u92 92),Z2651,Z2651⟩,Z3858⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5439 u117 117),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1879,Z6224,Z1879,Z1879⟩,(R (R (R Z2900 u24 24) u54 54) u64 64),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4824 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),(R Z5593 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u107 Z2236 107),Z6632,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3353⟩,⟨⟨(R Z296 u72 72),Z5236,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 Z1271 121),(R Z5700 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7154,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3665⟩,⟨⟨Z548,(R Z5353 u100 100),Z548,Z548⟩,⟨(R u65 Z1700 65),Z5976,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2672,(R (R Z7765 u28 28) u92 92),Z2672,Z2672⟩,(R Z4002 u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z5487 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 Z1952 104),(R (R Z6310 u28 28) u92 92),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2951 121),(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4849,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,Z5615,Z1044,Z1044⟩,⟨Z2262,(R (R Z6738 u28 28) u92 92),Z2262,Z2262⟩,Z3412⟩,⟨⟨(R u7 Z339 7),(R Z5256 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R (R Z5749 u117 117) u127 127),Z1384,Z1384⟩,⟨(R u121 Z2542 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨Z583,(R Z5381 u127 127),Z583,Z583⟩,⟨Z1755,Z6044,Z1755,Z1755⟩,(R u84 Z2710 84),Z4228⟩,⟨⟨(R u78 Z787 78),(R Z5514 u93 93),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u7 Z1995 7),Z6400,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5193,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5646 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2332,(R (R Z6847 u28 28) u92 92),Z2332,Z2332⟩,Z3469⟩,⟨⟨Z456,(R Z5312 u127 127),Z456,Z456⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5788 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2608,(R (R Z7591 u28 28) u92 92),Z2608,Z2608⟩,Z3786⟩,⟨⟨Z625,(R Z5418 u93 93),Z625,Z625⟩,⟨(R Z1791 u43 43),Z6138,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2829,(R Z4313 u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2119 121),Z6472,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3092 u58 58) u64 64),Z4776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4801 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5578 u93 93),Z909,Z909⟩,⟨Z2186,Z6580,Z2186,Z2186⟩,Z3318⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5223 u93 93) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1212 88),(R (R Z5686 u100 100) u127 127),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2415,(R (R Z7072 u28 28) u92 92),Z2415,Z2415⟩,Z3635⟩,⟨⟨(R Z517 u43 43),(R (R Z5339 u93 93) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u30 Z1609 30),(R Z5868 u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2659,(R (R Z7744 u28 28) u92 92),Z2659,Z2659⟩,Z3862⟩,⟨⟨(R u7 Z710 7),(R Z5443 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,Z6244,Z1894,Z1894⟩,(R u88 Z2911 88),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1000 84),(R (R Z5597 u100 100) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u107 Z2240 107),Z6646,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3372⟩,⟨⟨(R u7 Z309 7),Z5242,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u30 Z1293 30),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2487,Z7168,Z2487,Z2487⟩,Z3675⟩,⟨⟨Z555,(R (R Z5359 u100 100) u117 117),Z555,Z555⟩,⟨Z1706,(R (R Z5992 u28 28) u92 92),Z1706,Z1706⟩,⟨Z2680,Z7785,Z2680,Z2680⟩,Z4026⟩,⟨⟨(R u71 Z748 71),(R Z5498 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1959,Z6324,Z1959,Z1959⟩,(R u121 Z2955 121),(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5628 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u107 Z2271 107),Z6760,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3422⟩,⟨⟨(R u1 Z398 1),Z5287,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u92 92),Z5776,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2560,(R (R Z7413 u28 28) u92 92),Z2560,Z2560⟩,Z3756⟩,⟨⟨(R Z593 u92 92),(R Z5404 u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1759 u100 100),Z6068,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2741 u54 54) u61 61),Z4248⟩,⟨⟨(R u78 Z796 78),(R Z5518 u93 93),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6416,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,(R u57 Z3020 57),Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5197,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5652 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2344,Z6866,Z2344,Z2344⟩,Z3491⟩,⟨⟨Z469,Z5316,Z469,Z469⟩,⟨Z1554,(R Z5832 u117 117),Z1554,Z1554⟩,⟨Z2613,(R (R Z7596 u28 28) u92 92),Z2613,Z2613⟩,Z3805⟩,⟨⟨(R Z651 u93 93),(R Z5424 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1821,Z6172,Z1821,Z1821⟩,Z2838,Z4332⟩,⟨⟨(R u65 Z856 65),(R (R Z5541 u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2126 121),(R (R Z6534 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3118 u128 128),Z4784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4814 u93 93) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z928,(R (R (R Z5583 u93 93) u117 117) u127 127),Z928,Z928⟩,⟨(R u107 Z2222 107),Z6600,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3323⟩,⟨⟨Z247,(R Z5228 u93 93),Z247,Z247⟩,⟨(R u88 (R u84 Z1221 84) 88),(R (R Z5692 u100 100) u127 127),(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨(R Z2427 u43 43),(R (R Z7129 u28 28) u92 92),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3645⟩,⟨⟨(R u107 Z526 107),Z5344,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u1 Z1663 1),(R Z5872 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R (R Z7750 u28 28) u92 92),Z2663,Z2663⟩,Z3875⟩,⟨⟨(R u7 Z719 7),(R Z5448 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6264,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,(R u104 (R u88 Z2923 88) 104),Z4432⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4836,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z5604 u117 117),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z2254,Z6668,Z2254,Z2254⟩,Z3378⟩,⟨⟨(R u71 Z324 71),(R Z5246 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5710,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u104 Z2498 104),(R (R Z7217 u28 28) u92 92),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3713⟩,⟨⟨Z564,Z5363,Z564,Z564⟩,⟨Z1726,Z6008,Z1726,Z1726⟩,⟨Z2694,Z7827,Z2694,Z2694⟩,(R Z4046 u127 127)⟩,⟨⟨Z758,(R Z5503 u117 117),Z758,Z758⟩,⟨(R u104 Z1963 104),Z6348,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2959 121),Z4584⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4867 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1081 30),(R Z5634 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2278 107),Z6814,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3428⟩,⟨⟨(R u65 Z418 65),Z5300,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1449 30),Z5780,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7450 u28 28) u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3760⟩,⟨⟨(R Z597 u92 92),(R Z5408 u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1763,Z6092,Z1763,Z1763⟩,(R u126 Z2813 126),Z4272⟩,⟨⟨(R Z809 u72 72),(R (R Z5522 u93 93) u100 100),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z6436,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,(R u57 Z3033 57),(R Z4716 u117 117)⟩⟩,⟨⟨⟨Z159,Z5202,Z159,Z159⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5662 u100 100) u127 127),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u126 Z2380 126),Z6880,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩,⟨⟨(R u78 Z478 78),(R Z5326 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1560,Z5850,Z1560,Z1560⟩,⟨Z2632,(R (R Z7645 u28 28) u92 92),Z2632,Z2632⟩,Z3826⟩,⟨⟨(R u78 Z685 78),(R Z5428 u93 93),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1828,(R (R Z6194 u28 28) u92 92),Z1828,Z1828⟩,Z2858,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u84 Z891 84),(R Z5548 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2151,(R (R Z6544 u28 28) u92 92),Z2151,Z2151⟩,(R (R Z3123 u92 92) u128 128),Z4788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4820 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R Z5588 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z2230 107),Z6616,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3337⟩,⟨⟨(R Z272 u14 14),(R Z5232 u93 93),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5696 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2451 u103 103) u127 127),Z7145,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3653⟩,⟨⟨(R u107 Z538 107),(R Z5348 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1692 65),Z5964,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R (R Z7755 u28 28) u92 92),Z2667,Z2667⟩,Z3883⟩,⟨⟨(R u7 Z725 7),(R (R Z5453 u100 100) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1931,Z6288,Z1931,Z1931⟩,(R u57 Z2946 57),(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4845 u100 100) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5611,Z1023,Z1023⟩,⟨Z2258,Z6704,Z2258,Z2258⟩,Z3385⟩,⟨⟨(R u71 Z330 71),(R Z5252 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,Z5741,Z1358,Z1358⟩,⟨(R u57 Z2512 57),(R (R Z7253 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3732⟩,⟨⟨Z576,Z5376,Z576,Z576⟩,⟨Z1736,Z6024,Z1736,Z1736⟩,(R u84 Z2701 84),Z4204⟩,⟨⟨(R Z781 u14 14),(R (R Z5509 u93 93) u100 100),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1975,Z6368,Z1975,Z1975⟩,(R u121 Z2963 121),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4897 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1114 88),Z5640,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2310,(R (R Z6842 u28 28) u92 92),Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u65 Z427 65),Z5305,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1473 u61 61),(R Z5784 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2596,(R (R Z7568 u28 28) u92 92),Z2596,Z2596⟩,Z3776⟩,⟨⟨Z618,(R Z5412 u117 117),Z618,Z618⟩,⟨(R Z1787 u43 43),Z6120,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2825,Z4292⟩,⟨⟨(R u1 Z823 1),(R (R Z5527 u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2093 57),(R (R Z6456 u28 28) u92 92),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5206,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1167 71),(R (R Z5668 u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2388 126),(R (R Z6961 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3572⟩,⟨⟨(R u78 Z484 78),(R Z5330 u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1584,(R Z5856 u127 127),Z1584,Z1584⟩,⟨Z2643,Z7658,Z2643,Z2643⟩,Z3830⟩,⟨⟨(R u78 Z696 78),Z5433,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1838,Z6206,Z1838,Z1838⟩,(R (R Z2876 u103 103) u127 127),(R Z4390 u93 93)⟩,⟨⟨Z899,(R (R Z5562 u93 93) u117 117),Z899,Z899⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6556 u28 28) u92 92),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3204 126),Z4793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4798 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5575 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2180,(R (R Z6568 u28 28) u92 92),Z2180,Z2180⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5218 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5683 u100 100) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2401,(R (R Z6999 u28 28) u92 92),Z2401,Z2401⟩,Z3613⟩,⟨⟨Z499,(R (R Z5336 u93 93) u117 117),Z499,Z499⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5864 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2655,(R (R Z7737 u28 28) u92 92),Z2655,Z2655⟩,Z3859⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5440,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1885,Z6232,Z1885,Z1885⟩,(R (R (R (R Z2904 u24 24) u40 40) u54 54) u64 64),(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4825 u93 93) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R Z5594 u100 100) u117 117),Z969,Z969⟩,⟨(R u107 Z2237 107),Z6640,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3355⟩,⟨⟨(R u7 Z304 7),Z5237,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R (R Z5701 u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7155,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3668⟩,⟨⟨Z550,(R Z5356 u100 100),Z550,Z550⟩,⟨(R u65 Z1701 65),Z5980,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2674,(R (R Z7768 u28 28) u92 92),Z2674,Z2674⟩,Z4010⟩,⟨⟨(R u71 Z742 71),Z5492,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1953 104),(R (R Z6312 u28 28) u92 92),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z2952 121),(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4857,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R Z5616 u127 127),Z1046,Z1046⟩,⟨(R Z2264 u43 43),Z6741,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3413⟩,⟨⟨Z387,(R (R Z5257 u100 100) u127 127),Z387,Z387⟩,⟨Z1386,Z5768,Z1386,Z1386⟩,⟨(R u121 Z2547 121),(R (R Z7353 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3752⟩,⟨⟨Z585,(R Z5393 u117 117),Z585,Z585⟩,⟨Z1756,Z6052,Z1756,Z1756⟩,(R Z2713 u100 100),Z4232⟩,⟨⟨(R u78 Z788 78),(R Z5515 u93 93),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u7 Z1996 7),Z6404,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2998 121) 126),Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5194 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5647 u117 117),Z1129,Z1129⟩,⟨Z2334,Z6859,Z2334,Z2334⟩,Z3470⟩,⟨⟨(R Z461 u14 14),(R Z5313 u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5828 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2610,(R (R Z7593 u28 28) u92 92),Z2610,Z2610⟩,Z3789⟩,⟨⟨(R u78 Z626 78),(R (R Z5419 u93 93) u100 100),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u107 Z1805 107),Z6142,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2830,(R Z4316 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5532 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6480,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R Z5579 u93 93),Z910,Z910⟩,⟨Z2187,Z6588,Z2187,Z2187⟩,Z3319⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5224 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5687 u100 100),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2423 u43 43),Z7078,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3641⟩,⟨⟨(R Z518 u43 43),(R Z5340 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u88 Z1640 88),(R Z5869 u117 117),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2660,(R (R Z7745 u28 28) u92 92),Z2660,Z2660⟩,Z3863⟩,⟨⟨(R u7 Z713 7),(R Z5444 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1897,Z6248,Z1897,Z1897⟩,(R u104 (R u88 Z2914 88) 104),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5598,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u107 Z2241 107),Z6652,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3373⟩,⟨⟨(R u7 Z312 7),(R Z5243 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u30 Z1305 30),(R Z5705 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u104 Z2489 104),Z7170,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3677⟩,⟨⟨Z557,(R Z5360 u100 100),Z557,Z557⟩,⟨Z1712,Z5996,Z1712,Z1712⟩,⟨Z2683,Z7796,Z2683,Z2683⟩,Z4030⟩,⟨⟨(R u71 Z749 71),(R Z5499 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1960,Z6328,Z1960,Z1960⟩,(R u121 Z2956 121),Z4562⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4864 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5629,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 Z2272 107),(R (R Z6783 u28 28) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3424⟩,⟨⟨(R u1 Z401 1),Z5296,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1391 u92 92),Z5777,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2570,(R (R Z7445 u28 28) u92 92),Z2570,Z2570⟩,Z3757⟩,⟨⟨Z594,Z5405,Z594,Z594⟩,⟨(R Z1760 u100 100),Z6072,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2744 u54 54) u61 61),(R Z4260 u93 93)⟩,⟨⟨(R u78 Z797 78),(R Z5519 u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),Z6420,(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,(R u57 Z3022 57),Z4702⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5198,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5659 u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2345,Z6870,Z2345,Z2345⟩,Z3498⟩,⟨⟨(R u78 Z472 78),Z5321,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1555,(R (R Z5834 u117 117) u127 127),Z1555,Z1555⟩,⟨Z2619,Z7628,Z2619,Z2619⟩,Z3806⟩,⟨⟨(R u78 Z679 78),(R Z5425 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1822,Z6176,Z1822,Z1822⟩,Z2839,Z4344⟩,⟨⟨Z864,(R Z5544 u93 93),Z864,Z864⟩,⟨(R u121 Z2128 121),(R (R Z6536 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3119 u92 92) u128 128),(R Z4785 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4815 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R (R Z5585 u93 93) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z2223 107),Z6602,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3326⟩,⟨⟨(R Z268 u14 14),(R Z5229 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u88 Z1223 88),(R Z5693 u100 100),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u107 Z2428 107),(R (R Z7130 u28 28) u92 92),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3647⟩,⟨⟨(R u107 Z529 107),Z5345,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u1 Z1666 1),Z5954,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,(R (R Z7751 u28 28) u92 92),Z2664,Z2664⟩,Z3880⟩,⟨⟨(R u7 Z720 7),(R Z5449 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1921 u103 103) u117 117),Z6268,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,(R u57 Z2939 57),Z4444⟩⟩,⟨⟨⟨Z35,(R Z4839 u100 100),Z35,Z35⟩,⟨(R u84 Z1012 84),Z5605,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2255,Z6672,Z2255,Z2255⟩,Z3380⟩,⟨⟨(R u71 Z325 71),(R Z5248 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1339 u94 94),Z5715,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2503 u128 128),(R (R Z7248 u28 28) u92 92),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3725⟩,⟨⟨(R Z569 u28 28),Z5366,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1729,Z6016,Z1729,Z1729⟩,⟨(R u84 Z2696 84),Z7830,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4192⟩,⟨⟨Z777,(R (R Z5505 u117 117) u127 127),Z777,Z777⟩,⟨(R u104 Z1965 104),Z6356,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z2960 121),Z4630⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4887,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,Z5636,Z1082,Z1082⟩,⟨Z2281,(R (R Z6839 u28 28) u92 92),Z2281,Z2281⟩,Z3430⟩,⟨⟨(R u65 Z421 65),Z5301,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1450 30),Z5781,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7451 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3762⟩,⟨⟨(R Z598 u92 92),Z5409,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1764 u100 100),Z6100,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 Z2815 126),Z4276⟩,⟨⟨Z811,(R (R Z5524 u93 93) u100 100),Z811,Z811⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,(R u121 Z3046 121),Z4724⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5203,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5665 u100 100),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u126 Z2382 126),Z6881,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3519⟩,⟨⟨(R u78 Z479 78),(R Z5327 u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1566,(R Z5852 u127 127),Z1566,Z1566⟩,⟨Z2633,(R (R Z7648 u28 28) u92 92),Z2633,Z2633⟩,Z3827⟩,⟨⟨(R u78 Z689 78),(R Z5429 u93 93),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1832,(R (R Z6196 u28 28) u92 92),Z1832,Z1832⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u84 Z892 84),(R Z5549 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6546 u28 28) u92 92),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 (R u121 Z3156 121) 126),Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4821 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5590 u100 100),Z943,Z943⟩,⟨(R u107 Z2233 107),Z6620,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3341⟩,⟨⟨(R u78 Z290 78),(R Z5233 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u57 Z1248 57),(R (R Z5697 u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,Z7148,Z2454,Z2454⟩,Z3656⟩,⟨⟨Z540,Z5349,Z540,Z540⟩,⟨(R u65 Z1694 65),Z5968,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,(R (R Z7757 u28 28) u92 92),Z2668,Z2668⟩,Z3885⟩,⟨⟨(R u71 Z733 71),Z5466,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6292,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4464⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4846 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,Z5612,Z1027,Z1027⟩,⟨Z2259,Z6708,Z2259,Z2259⟩,Z3386⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z5253 u100 100),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R Z1363 u28 28),(R Z5742 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2518 57),(R (R Z7254 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨Z577,(R Z5378 u117 117),Z577,Z577⟩,⟨Z1743,Z6028,Z1743,Z1743⟩,Z2703,(R Z4208 u100 100)⟩,⟨⟨Z783,(R Z5510 u93 93),Z783,Z783⟩,⟨(R u7 Z1990 7),Z6372,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2964 121),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4899 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1115 88),(R Z5642 u127 127),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6844 u28 28) u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3445⟩,⟨⟨(R u65 Z431 65),(R Z5307 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5785 u117 117) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2598,(R (R Z7588 u28 28) u92 92),Z2598,Z2598⟩,Z3778⟩,⟨⟨(R Z620 u14 14),(R Z5413 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1788,Z6124,Z1788,Z1788⟩,Z2826,(R Z4298 u117 117)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6460,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z3059 121),Z4771⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5207 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1169 71),(R Z5669 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6965,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3575⟩,⟨⟨(R u78 Z485 78),(R Z5332 u93 93),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1585,(R Z5857 u117 117),Z1585,Z1585⟩,⟨Z2645,Z7659,Z2645,Z2645⟩,Z3833⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5435,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R Z1839 u40 40),Z6208,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z4392 u93 93)⟩,⟨⟨(R u84 Z901 84),(R (R Z5565 u93 93) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6560 u28 28) u92 92),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3205 126),Z4794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4799 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R (R Z5576 u93 93) u127 127),Z907,Z907⟩,⟨Z2183,Z6572,Z2183,Z2183⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5221 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 (R u84 Z1209 84) 88),(R Z5684 u100 100),(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨Z2403,(R (R Z7043 u28 28) u92 92),Z2403,Z2403⟩,Z3632⟩,⟨⟨Z514,(R Z5337 u93 93),Z514,Z514⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5865 u117 117) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2656,(R (R Z7740 u28 28) u92 92),Z2656,Z2656⟩,Z3860⟩,⟨⟨Z705,Z5441,Z705,Z705⟩,⟨Z1888,Z6236,Z1888,Z1888⟩,(R u88 Z2908 88),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4826 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5595 u100 100),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u107 Z2238 107),Z6642,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3357⟩,⟨⟨(R u7 Z305 7),Z5240,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R (R Z5702 u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2482 104),Z7156,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3670⟩,⟨⟨Z551,(R Z5357 u100 100),Z551,Z551⟩,⟨(R u65 Z1703 65),Z5984,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2677,Z7774,Z2677,Z2677⟩,Z4020⟩,⟨⟨(R u71 Z745 71),(R Z5493 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1954 104),Z6316,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2953 121),(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,Z5625,Z1049,Z1049⟩,⟨(R Z2266 u43 43),Z6744,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3415⟩,⟨⟨(R u1 Z389 1),Z5270,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u92 92),Z5772,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2548 121),(R (R Z7358 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3753⟩,⟨⟨Z587,(R Z5399 u117 117),Z587,Z587⟩,⟨Z1757,Z6056,Z1757,Z1757⟩,Z2735,Z4234⟩,⟨⟨Z791,(R Z5516 u93 93),Z791,Z791⟩,⟨(R u7 Z1997 7),(R (R Z6410 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018,(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5195,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2336,Z6860,Z2336,Z2336⟩,Z3471⟩,⟨⟨(R Z462 u14 14),Z5314,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5829,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2611,(R (R Z7594 u28 28) u92 92),Z2611,Z2611⟩,Z3799⟩,⟨⟨(R u78 Z629 78),(R Z5421 u93 93),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6148,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2834,(R Z4322 u100 100)⟩,⟨⟨(R u65 Z851 65),(R (R Z5538 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6484,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4812 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R (R Z5580 u93 93) u127 127),Z915,Z915⟩,⟨Z2188,Z6592,Z2188,Z2188⟩,Z3321⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5225 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5690 u100 100),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2425,(R (R Z7097 u28 28) u92 92),Z2425,Z2425⟩,Z3642⟩,⟨⟨(R Z519 u43 43),Z5341,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5870 u117 117) u127 127),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2661,(R (R Z7746 u28 28) u92 92),Z2661,Z2661⟩,Z3866⟩,⟨⟨(R u7 Z714 7),(R Z5446 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1902,(R (R Z6256 u28 28) u92 92),Z1902,Z1902⟩,(R u104 Z2916 104),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5600,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2242,Z6660,Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u7 Z315 7),Z5244,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5706 u100 100) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u104 Z2491 104),(R (R Z7192 u28 28) u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3708⟩,⟨⟨Z559,(R Z5361 u100 100),Z559,Z559⟩,⟨Z1723,Z5998,Z1723,Z1723⟩,⟨(R Z2690 u20 20),Z7800,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4042⟩,⟨⟨(R u71 Z751 71),Z5500,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1961 104),Z6336,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2957 121),Z4570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4865,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5631 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u107 Z2274 107),Z6789,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3425⟩,⟨⟨(R u1 Z402 1),Z5298,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1392 u92 92),(R Z5778 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2576,(R (R Z7446 u28 28) u92 92),Z2576,Z2576⟩,Z3758⟩,⟨⟨(R Z595 u92 92),Z5406,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1761 u100 100),Z6076,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 Z2809 126),Z4264⟩,⟨⟨(R u78 Z800 78),(R (R Z5520 u93 93) u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z6424,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,(R u57 Z3029 57),(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5200,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5660 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2346,Z6878,Z2346,Z2346⟩,Z3501⟩,⟨⟨(R u78 Z473 78),(R Z5323 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1557,(R Z5836 u127 127),Z1557,Z1557⟩,⟨Z2620,Z7629,Z2620,Z2620⟩,Z3823⟩,⟨⟨(R u78 Z680 78),(R Z5426 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1826,Z6184,Z1826,Z1826⟩,Z2848,(R Z4367 u127 127)⟩,⟨⟨(R Z885 u20 20),(R Z5545 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2136,(R (R Z6538 u28 28) u92 92),Z2136,Z2136⟩,(R (R Z3120 u92 92) u128 128),Z4786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4816 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R (R Z5586 u93 93) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z2224 107),Z6608,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3333⟩,⟨⟨(R Z269 u14 14),(R Z5230 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5694 u100 100) u117 117),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u107 Z2434 107),(R (R Z7133 u28 28) u92 92),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3649⟩,⟨⟨(R u107 Z532 107),Z5346,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u1 Z1672 1),Z5956,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R (R Z7752 u28 28) u92 92),Z2665,Z2665⟩,Z3881⟩,⟨⟨(R u7 Z722 7),(R Z5451 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6272,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,(R u57 Z2940 57),Z4448⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4842 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5607 u127 127),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2256,Z6696,Z2256,Z2256⟩,Z3382⟩,⟨⟨(R u71 Z327 71),(R Z5250 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5734 u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2507,(R (R Z7249 u28 28) u92 92),Z2507,Z2507⟩,Z3727⟩,⟨⟨Z573,(R Z5372 u127 127),Z573,Z573⟩,⟨Z1734,Z6018,Z1734,Z1734⟩,Z2697,Z4196⟩,⟨⟨(R Z779 u14 14),(R Z5507 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u104 Z1966 104),(R (R Z6362 u28 28) u92 92),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u121 Z2961 121),Z4632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4892,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1103 88),Z5638,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2294 u100 100),(R (R Z6840 u28 28) u92 92),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3437⟩,⟨⟨(R u65 Z422 65),(R Z5303 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1455 30),(R Z5782 u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7491 u28 28) u92 92),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3763⟩,⟨⟨Z599,Z5410,Z599,Z599⟩,⟨Z1765,Z6104,Z1765,Z1765⟩,(R u126 Z2816 126),Z4284⟩,⟨⟨(R u1 Z814 1),(R (R Z5525 u93 93) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2089 57),Z6444,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4732 u127 127)⟩⟩,⟨⟨⟨Z163,(R Z5204 u117 117),Z163,Z163⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5666 u100 100),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6907 u28 28) u92 92),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3521⟩,⟨⟨Z480,(R (R Z5328 u93 93) u100 100),Z480,Z480⟩,⟨Z1577,Z5854,Z1577,Z1577⟩,⟨Z2634,(R (R Z7650 u28 28) u92 92),Z2634,Z2634⟩,Z3828⟩,⟨⟨(R u78 Z691 78),(R (R Z5430 u93 93) u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1833,Z6200,Z1833,Z1833⟩,(R (R Z2873 u117 117) u127 127),(R Z4380 u93 93)⟩,⟨⟨(R u84 Z894 84),(R (R Z5550 u93 93) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6548 u28 28) u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3197 126),Z4791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4822 u93 93) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z947 84),(R Z5591 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z2234 107),Z6622,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3351⟩,⟨⟨(R u78 Z291 78),(R (R Z5234 u93 93) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1265 121),(R (R Z5698 u100 100) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2461,Z7149,Z2461,Z2461⟩,Z3661⟩,⟨⟨Z546,Z5350,Z546,Z546⟩,⟨(R u65 Z1695 65),Z5970,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,(R (R Z7763 u28 28) u92 92),Z2669,Z2669⟩,Z3895⟩,⟨⟨(R u71 Z736 71),Z5471,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6300,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u121 Z2949 121),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4847 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R Z5613 u117 117),Z1030,Z1030⟩,⟨Z2260,Z6712,Z2260,Z2260⟩,Z3388⟩,⟨⟨(R u7 Z335 7),(R (R Z5254 u100 100) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R Z5743 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),(R (R Z7255 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨Z579,Z5379,Z579,Z579⟩,⟨Z1744,Z6036,Z1744,Z1744⟩,(R u84 Z2705 84),Z4216⟩,⟨⟨(R Z784 u14 14),(R Z5511 u93 93),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u7 Z1992 7),Z6376,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126),Z4650⟩⟩,⟨⟨⟨Z88,Z4901,Z88,Z88⟩,⟨(R u88 Z1118 88),(R Z5643 u117 117),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6845 u28 28) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3447⟩,⟨⟨Z436,(R (R Z5309 u117 117) u127 127),Z436,Z436⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5786,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2602,(R (R Z7589 u28 28) u92 92),Z2602,Z2602⟩,Z3782⟩,⟨⟨(R Z621 u14 14),(R (R Z5414 u117 117) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1789 u43 43),(R (R Z6130 u28 28) u92 92),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2827,(R Z4300 u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z5529 u93 93) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2115 121),Z6464,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5208 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1171 71),(R Z5670 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2391 126),(R (R Z6992 u28 28) u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3591⟩,⟨⟨Z486,(R Z5333 u93 93),Z486,Z486⟩,⟨(R Z1600 u93 93),(R (R Z5859 u117 117) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2647,Z7674,Z2647,Z2647⟩,Z3835⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5437,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1844 u40 40),Z6212,(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z2878,(R Z4396 u93 93)⟩,⟨⟨(R u84 Z903 84),(R Z5572 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2173,(R (R Z6562 u28 28) u92 92),Z2173,Z2173⟩,(R u126 Z3207 126),(R Z4795 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4800,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,(R (R Z5577 u93 93) u117 117),Z908,Z908⟩,⟨Z2185,Z6576,Z2185,Z2185⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5222 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 Z1210 88),(R Z5685 u100 100),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2404,Z7049,Z2404,Z2404⟩,Z3633⟩,⟨⟨(R Z515 u43 43),(R Z5338 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1606,Z5866,Z1606,Z1606⟩,⟨Z2658,(R (R Z7741 u28 28) u92 92),Z2658,Z2658⟩,Z3861⟩,⟨⟨(R u7 Z707 7),(R Z5442 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,Z6240,Z1893,Z1893⟩,(R u104 Z2910 104),(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R Z5596 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 Z2239 107),Z6644,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3359⟩,⟨⟨(R u7 Z306 7),Z5241,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1288,(R (R Z5703 u100 100) u117 117),Z1288,Z1288⟩,⟨(R u104 Z2485 104),Z7167,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3672⟩,⟨⟨Z553,(R Z5358 u100 100),Z553,Z553⟩,⟨(R u65 Z1704 65),(R (R Z5990 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2678,Z7775,Z2678,Z2678⟩,Z4022⟩,⟨⟨(R u71 Z746 71),Z5496,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,Z6320,Z1957,Z1957⟩,(R u121 Z2954 121),(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),Z5626,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u107 Z2269 107),(R (R Z6754 u28 28) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3420⟩,⟨⟨(R u1 Z392 1),Z5275,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u92 92),(R Z5773 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2556 u117 117),Z7384,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3754⟩,⟨⟨Z590,Z5401,Z590,Z590⟩,⟨Z1758,(R (R Z6062 u28 28) u92 92),Z1758,Z1758⟩,(R (R Z2740 u54 54) u61 61),Z4244⟩,⟨⟨Z794,(R (R Z5517 u93 93) u117 117),Z794,Z794⟩,⟨(R u104 Z2070 104),(R (R Z6412 u28 28) u92 92),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u57 Z3019 57),Z4684⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5196 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5651 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2342,Z6865,Z2342,Z2342⟩,Z3472⟩,⟨⟨(R u78 Z467 78),(R Z5315 u100 100),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1553,(R Z5831 u127 127),Z1553,Z1553⟩,⟨Z2612,(R (R Z7595 u28 28) u92 92),Z2612,Z2612⟩,Z3803⟩,⟨⟨(R u78 Z632 78),(R Z5423 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1820,Z6168,Z1820,Z1820⟩,Z2836,(R Z4324 u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z5539 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6492,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4813 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5581 u93 93) u117 117),Z917,Z917⟩,⟨(R u107 Z2220 107),Z6596,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3322⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5227 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 (R u84 Z1219 84) 88),(R Z5691 u100 100),(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨(R Z2426 u43 43),(R (R Z7128 u28 28) u92 92),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3644⟩,⟨⟨(R u107 Z523 107),Z5342,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1659,(R (R Z5871 u117 117) u127 127),Z1659,Z1659⟩,⟨Z2662,(R (R Z7748 u28 28) u92 92),Z2662,Z2662⟩,Z3868⟩,⟨⟨(R u7 Z716 7),(R Z5447 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1919 u103 103),Z6260,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u104 (R u88 Z2920 88) 104),(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4834 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5602,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2253,Z6664,Z2253,Z2253⟩,Z3376⟩,⟨⟨(R u7 Z317 7),Z5245,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5707 u100 100) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u104 Z2495 104),Z7198,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3712⟩,⟨⟨Z561,(R (R Z5362 u100 100) u127 127),Z561,Z561⟩,⟨Z1724,Z6004,Z1724,Z1724⟩,⟨Z2693,Z7812,Z2693,Z2693⟩,Z4044⟩,⟨⟨Z754,(R Z5502 u127 127),Z754,Z754⟩,⟨(R u104 Z1962 104),Z6340,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 Z2958 121),Z4582⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5632,Z1076,Z1076⟩,⟨(R u107 Z2275 107),(R (R Z6808 u28 28) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3427⟩,⟨⟨(R u65 Z415 65),(R Z5299 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5779 u117 117),Z1393,Z1393⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7449 u28 28) u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3759⟩,⟨⟨(R Z596 u92 92),(R Z5407 u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1762 u100 100),Z6080,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2812 126),(R Z4266 u100 100)⟩,⟨⟨Z803,(R (R Z5521 u93 93) u100 100),Z803,Z803⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),Z6428,(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,(R u57 Z3031 57),(R Z4707 u127 127)⟩⟩,⟨⟨⟨Z141,Z5201,Z141,Z141⟩,⟨(R u7 Z1149 7),(R Z5661 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2377 126),Z6879,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3503⟩,⟨⟨Z476,Z5324,Z476,Z476⟩,⟨Z1558,Z5841,Z1558,Z1558⟩,⟨Z2623,(R (R Z7643 u28 28) u92 92),Z2623,Z2623⟩,Z3824⟩,⟨⟨(R u78 Z683 78),(R (R Z5427 u93 93) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1827,Z6188,Z1827,Z1827⟩,Z2850,(R Z4372 u93 93)⟩,⟨⟨(R Z887 u20 20),(R (R Z5547 u93 93) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2140,(R (R Z6542 u28 28) u92 92),Z2140,Z2140⟩,(R Z3121 u92 92),(R Z4787 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4818 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z5587 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u107 Z2226 107),Z6614,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3335⟩,⟨⟨Z270,(R (R Z5231 u93 93) u117 117),Z270,Z270⟩,⟨(R u88 (R Z1232 u72 72) 88),(R Z5695 u100 100),(R u88 (R Z1232 u72 72) 88),(R u88 (R Z1232 u72 72) 88)⟩,⟨(R u107 Z2440 107),(R (R Z7135 u28 28) u92 92),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3651⟩,⟨⟨(R u107 Z535 107),Z5347,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1689 65),Z5960,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R (R Z7753 u28 28) u92 92),Z2666,Z2666⟩,Z3882⟩,⟨⟨(R u7 Z723 7),(R Z5452 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,(R u57 Z2945 57),Z4450⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4843 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5610,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2257,Z6700,Z2257,Z2257⟩,Z3384⟩,⟨⟨(R u71 Z328 71),(R Z5251 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z5736,Z1341,Z1341⟩,⟨(R u57 Z2509 57),(R (R Z7250 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3729⟩,⟨⟨Z574,Z5375,Z574,Z574⟩,⟨Z1735,Z6020,Z1735,Z1735⟩,(R u84 Z2699 84),(R Z4200 u93 93)⟩,⟨⟨(R Z780 u14 14),(R Z5508 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1969,(R (R Z6364 u28 28) u92 92),Z1969,Z1969⟩,(R u121 Z2962 121),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4893 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1105 88),(R Z5639 u117 117),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2295,(R (R Z6841 u28 28) u92 92),Z2295,Z2295⟩,Z3441⟩,⟨⟨(R u65 Z424 65),Z5304,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5783 u117 117),Z1461,Z1461⟩,⟨Z2589,(R (R Z7529 u28 28) u92 92),Z2589,Z2589⟩,Z3775⟩,⟨⟨Z615,(R Z5411 u127 127),Z615,Z615⟩,⟨Z1771,Z6112,Z1771,Z1771⟩,(R u126 Z2818 126),Z4288⟩,⟨⟨(R u1 Z817 1),(R (R Z5526 u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2091 57),Z6448,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3048 121),Z4768⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5205,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5667 u100 100),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u126 Z2386 126),(R (R Z6936 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3564⟩,⟨⟨(R u78 Z483 78),(R Z5329 u93 93),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1578,Z5855,Z1578,Z1578⟩,⟨Z2635,Z7652,Z2635,Z2635⟩,Z3829⟩,⟨⟨(R u78 Z693 78),(R Z5431 u100 100),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1834,Z6204,Z1834,Z1834⟩,(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z4384 u93 93)⟩,⟨⟨Z895,(R Z5561 u93 93),Z895,Z895⟩,⟨(R Z2160 u58 58),(R (R Z6554 u28 28) u92 92),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3198 126),Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4823 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),(R Z5592 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u107 Z2235 107),Z6628,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3352⟩,⟨⟨(R u78 Z293 78),(R Z5235 u100 100),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u121 Z1270 121),(R Z5699 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7150,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3663⟩,⟨⟨Z547,(R Z5351 u127 127),Z547,Z547⟩,⟨(R u65 Z1698 65),Z5972,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,(R (R Z7764 u28 28) u92 92),Z2671,Z2671⟩,(R Z3996 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5484 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 Z1951 104),Z6304,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2950 121),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4848 u100 100) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z5614,Z1032,Z1032⟩,⟨Z2261,(R (R Z6721 u28 28) u92 92),Z2261,Z2261⟩,Z3390⟩,⟨⟨(R u7 Z336 7),(R Z5255 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,(R Z5747 u117 117),Z1379,Z1379⟩,⟨(R u121 Z2541 121),Z7275,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨Z581,Z5380,Z581,Z581⟩,⟨Z1746,Z6040,Z1746,Z1746⟩,(R u84 Z2707 84),Z4224⟩,⟨⟨(R u78 Z785 78),(R Z5513 u93 93),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u7 Z1993 7),Z6380,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2996 121) 126),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4903 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z5644,Z1121,Z1121⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6846 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3449⟩,⟨⟨Z440,Z5310,Z440,Z440⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5787 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2607,(R (R Z7590 u28 28) u92 92),Z2607,Z2607⟩,Z3784⟩,⟨⟨(R Z623 u14 14),Z5415,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1790 u43 43),Z6136,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2828,Z4308⟩,⟨⟨(R u65 Z845 65),(R (R Z5530 u93 93) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2117 121),Z6468,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071,Z4774⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5209,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u71 Z1172 71),(R (R Z5671 u100 100) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z6994 u28 28) u92 92),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3609⟩,⟨⟨Z490,(R Z5334 u93 93),Z490,Z490⟩,⟨(R (R Z1601 u93 93) u127 127),Z5860,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2649,(R (R Z7733 u28 28) u92 92),Z2649,Z2649⟩,Z3854⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5438,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1871,Z6220,Z1871,Z1871⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z4400 u93 93)⟩,⟨⟨(R u84 Z904 84),(R (R Z5573 u93 93) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2175,(R (R Z6564 u28 28) u92 92),Z2175,Z2175⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4796⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25822 ok25822)
